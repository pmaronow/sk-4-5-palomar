module
public import SKUpper.Marked.PotentialComparisonLimit
public import SKUpper.Definitions.Restarts
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace SKUpper.Subdivision

open QuantitativePaper

private theorem measurable_observedSegment {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m =>
      observedSegment R a b z.1 z.2) :=
  Measurable.of_eval fun _ => measurable_edgeField_fixed R _ _

def splitObservedSegment {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Fin m → ℝ)
    (z : VectorBrownianSample m × VectorBrownianSample m) (r : Level) : Fin m → ℝ :=
  if r ≤ b then observedSegment R a b x z.1 r
  else observedSegment R b c (edgeField R a x z.1 b) z.2 r

theorem measurable_splitObservedSegment {m : ℕ} (R : CascadeRow m)
    (a b c : Level) (x : Fin m → ℝ) :
    Measurable (splitObservedSegment R a b c x) := by
  apply Measurable.of_eval
  intro r
  by_cases hr : r ≤ b
  · simp only [splitObservedSegment, ite_eq_left hr]
    exact (measurable_edgeField_fixed R _ _).comp
      (measurable_const.prodMk measurable_fst)
  · simp only [splitObservedSegment, ite_eq_right hr]
    exact (measurable_edgeField_fixed R _ _).comp
      (((measurable_edgeField_fixed R a b).comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

private theorem map_compProd_eq_bind_sections {A B E : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (F : A × B → E) (hF : Measurable F) :
    (μ ⊗ₘ κ).map F = μ.bind (fun a => (κ a).map (fun b => F (a,b))) := by
  let K := (Kernel.id ×ₖ κ).map F
  have hK (a : A) : K a = (κ a).map (fun b => F (a,b)) := by
    dsimp only [K]
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hF measurable_prodMk_left]
    rfl
  simp_rw [← hK]
  ext s hs
  rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs),
    Measure.bind_apply hs K.aemeasurable]
  apply lintegral_congr
  intro a
  have hFa : Measurable (fun b => F (a,b)) := hF.comp measurable_prodMk_left
  rw [hK a, Measure.map_apply hFa hs]
  rfl

private theorem piMeasure_eq_of_finite_reads {I E : Type} [MeasurableSpace E]
    (P Q : Measure (I → E)) [IsFiniteMeasure P]
    (h : ∀ (n : ℕ) (marks : Fin n → I),
      P.map (fun path i => path (marks i)) = Q.map (fun path i => path (marks i))) :
    P = Q := by
  let project (J : Finset I) := P.map (J.restrict (π := fun _ => E))
  have (J : Finset I) : IsFiniteMeasure (project J) := inferInstanceAs (IsFiniteMeasure (P.map _))
  apply IsProjectiveLimit.unique (P := project) (fun _ => rfl)
  intro J
  let e := Fintype.equivFin J
  let mark (j : Fin (Fintype.card J)) := (e.symm j).val
  let obs := fun path : I → E => fun j => path (mark j)
  let reindex := fun path : Fin (Fintype.card J) → E => fun j : J => path (e j)
  have hobs : Measurable obs := Measurable.of_eval fun j => measurable_pi_apply (mark j)
  have hreindex : Measurable reindex := Measurable.of_eval fun j => measurable_pi_apply (e j)
  have hr : J.restrict = reindex ∘ obs := by
    funext path j
    simp [reindex, obs, mark]
  change Q.map J.restrict = P.map J.restrict
  rw [hr, ← Measure.map_map hreindex hobs, ← Measure.map_map hreindex hobs, h]

private theorem freshEdgeProbability {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (hab : a ≤ b) :
    IsProbabilityMeasure (freshEdge R g a b x) :=
  freshEdge_normalization_closed
    (freshEdgeNormalization_of_retainedPotentials Marked.retainedDyadicPotentialLocalUniform
      Marked.rowPotentialJointContinuity) hR g a b x hab

set_option maxHeartbeats 400000 in

theorem rowPathComposition_full_compProd (glue : RowPathCompositionStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (K : Kernel (VectorBrownianSample m) (VectorBrownianSample m)) [IsSFiniteKernel K]
    (hK : ∀ u, K u = freshEdge R g b c (edgeField R a x u b)) :
    (freshEdge R g a c x).map (observedSegment R a c x) =
      ((freshEdge R g a b x) ⊗ₘ K).map (splitObservedSegment R a b c x) := by
  let μ := freshEdge R g a b x
  let ν := freshEdge R g a c x
  have : IsProbabilityMeasure μ := freshEdgeProbability R hR g a b x hab
  have : IsProbabilityMeasure ν := freshEdgeProbability R hR g a c x (hab.trans hbc)
  let F := observedSegment R a c x
  let G := splitObservedSegment R a b c x
  have hF : Measurable F :=
    (measurable_observedSegment R a c).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := measurable_splitObservedSegment R a b c x
  have : IsProbabilityMeasure (ν.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  change (ν.map F) = (μ ⊗ₘ K).map G
  apply piMeasure_eq_of_finite_reads
  intro n mark
  let obs (p : Level → Fin m → ℝ) (i : Fin n) := p (mark i)
  have hobs : Measurable obs := Measurable.of_eval fun i => measurable_pi_apply (mark i)
  change (ν.map F).map obs = ((μ ⊗ₘ K).map G).map obs
  rw [Measure.map_map hobs hF, Measure.map_map hobs hG,
    map_compProd_eq_bind_sections μ K _ (hobs.comp hG)]
  simp_rw [hK]
  exact (glue m R hR g a b c x hab hbc).2 n mark

private theorem map_compProd_comap_first {A B C : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ] (f : A → B) (hf : Measurable f)
    (κ : Kernel B C) [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = (μ.map f) ⊗ₘ κ := by
  ext s hs
  have hmap : Measurable (Prod.map f (id : C → C)) := hf.prodMap measurable_id
  have hm : Measurable (fun b => κ b (Prod.mk b ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs),
    Measure.compProd_apply hs, lintegral_map hm hf]
  apply lintegral_congr
  intro a
  rw [Kernel.comap_apply]
  rfl

theorem splitObservedSegment_final {m : ℕ} (R : CascadeRow m)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (p : VectorBrownianSample m × VectorBrownianSample m) :
    splitObservedSegment R a b c x p c =
      edgeField R b (edgeField R a x p.1 b) p.2 c := by
  by_cases h : c ≤ b
  · have e : c = b := h.antisymm hbc
    subst c
    simp [splitObservedSegment, observedSegment, max_eq_right hab, edgeField_self]
  · simp [splitObservedSegment, ite_eq_right h, observedSegment, max_eq_right hbc]

theorem rowPathComposition_attach (glue : RowPathCompositionStatement)
    {m : ℕ} {Y : Type} [MeasurableSpace Y]
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (a b c : Level) (x : Fin m → ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (K : Kernel (VectorBrownianSample m) (VectorBrownianSample m)) [IsSFiniteKernel K]
    (hK : ∀ u, K u = freshEdge R g b c (edgeField R a x u b))
    (κ : Kernel (Fin m → ℝ) Y) [IsSFiniteKernel κ]
    (before : Measurable (fun w => edgeField R a x w c))
    (after : Measurable (fun p : VectorBrownianSample m × VectorBrownianSample m =>
      edgeField R b (edgeField R a x p.1 b) p.2 c)) :
    ((freshEdge R g a c x) ⊗ₘ κ.comap (fun w => edgeField R a x w c) before).map
        (Prod.map (observedSegment R a c x) id) =
      (((freshEdge R g a b x) ⊗ₘ K) ⊗ₘ
        κ.comap (fun p => edgeField R b (edgeField R a x p.1 b) p.2 c) after).map
        (Prod.map (splitObservedSegment R a b c x) id) := by
  have : IsProbabilityMeasure (freshEdge R g a c x) := freshEdgeProbability R hR g a c x (hab.trans hbc)
  let F := observedSegment R a c x
  let G := splitObservedSegment R a b c x
  let E := κ.comap (fun p : Level → Fin m → ℝ => p c) (measurable_pi_apply c)
  have hF : Measurable F :=
    (measurable_observedSegment R a c).comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := measurable_splitObservedSegment R a b c x
  have hf (w : VectorBrownianSample m) : F w c = edgeField R a x w c := by
    simp [F, observedSegment, max_eq_right (hab.trans hbc)]
  have he₁ : κ.comap (fun w => edgeField R a x w c) before = E.comap F hF := by
    apply Kernel.ext
    intro w
    change κ (edgeField R a x w c) = κ (F w c)
    rw [hf]
  have he₂ :
      κ.comap (fun p => edgeField R b (edgeField R a x p.1 b) p.2 c) after = E.comap G hG := by
    apply Kernel.ext
    intro p
    change κ (edgeField R b (edgeField R a x p.1 b) p.2 c) = κ (G p c)
    exact congrArg (fun z => κ z) (splitObservedSegment_final R hab hbc x p).symm
  rw [he₁, he₂, map_compProd_comap_first _ F hF E, map_compProd_comap_first _ G hG E,
    rowPathComposition_full_compProd glue R hR g a b c x hab hbc K hK]

end SKUpper.Subdivision
