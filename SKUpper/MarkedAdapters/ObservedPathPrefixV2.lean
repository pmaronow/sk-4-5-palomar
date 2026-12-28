module
public import SKUpper.Marked.SubdivisionObserved
public import SKUpper.MarkedAdapters.RowLawsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open QuantitativePaper

abbrev ObservedPrefixState (m : ℕ) := Couplings m × (Level → Fin m → ℝ)

def extendObservedPrefix {m : ℕ} (a b : Level) (p segment : Level → Fin m → ℝ) :
    Level → Fin m → ℝ := fun r => if r ∈ Ioc a b then segment r else p r

theorem measurable_extendObservedPrefix {m : ℕ} (a b : Level) :
    Measurable (fun z : (Level → Fin m → ℝ) × (Level → Fin m → ℝ) => extendObservedPrefix a b z.1 z.2) := by
  apply Measurable.of_eval
  intro r
  by_cases hr : r ∈ Ioc a b
  · simp only [extendObservedPrefix, hr, ite_true]
    exact (measurable_pi_apply r).comp measurable_snd
  · simp only [extendObservedPrefix, hr, ite_false]
    exact (measurable_pi_apply r).comp measurable_fst

def sampleObservedPrefix {m : ℕ} (R : CascadeRow m) (a b : Level)
    (z : ObservedPrefixState m) (w : VectorBrownianSample m) : ObservedPrefixState m :=
  (z.1, extendObservedPrefix a b z.2 (observedSegment R a b (z.2 a) w))

theorem measurable_sampleObservedPrefix {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Measurable (fun z : ObservedPrefixState m × VectorBrownianSample m => sampleObservedPrefix R a b z.1 z.2) := by
  have hSegment : Measurable (fun z : ObservedPrefixState m × VectorBrownianSample m =>
      observedSegment R a b (z.1.2 a) z.2) := by
    apply Measurable.of_eval
    intro r
    have hx : Measurable (fun z : ObservedPrefixState m × VectorBrownianSample m => (z.1.2 a,z.2)) :=
      ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact (measurable_edgeField_fixed R a (max a (min b r))).comp hx
  exact (measurable_fst.comp measurable_fst).prodMk
    ((measurable_extendObservedPrefix a b).comp ((measurable_snd.comp measurable_fst).prodMk hSegment))

theorem sampleObservedPrefix_endpoint {m : ℕ} (R : CascadeRow m) {a b : Level} (hab : a ≤ b)
    (z : ObservedPrefixState m) (w : VectorBrownianSample m) :
    (sampleObservedPrefix R a b z w).2 b = edgeField R a (z.2 a) w b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [sampleObservedPrefix, extendObservedPrefix, edgeField_self]
  · have hm : b ∈ Ioc a b := ⟨hlt,le_rfl⟩
    simp [sampleObservedPrefix, extendObservedPrefix, hm, observedSegment, max_eq_right hlt.le]

private theorem extendObservedPrefix_split {m : ℕ} (R : CascadeRow m) {a b c : Level}
    (hbc : b ≤ c) (z : ObservedPrefixState m) (u v : VectorBrownianSample m)
    (hab : a ≤ b) :
    sampleObservedPrefix R b c (sampleObservedPrefix R a b z u) v =
      (z.1, extendObservedPrefix a c z.2 (Subdivision.splitObservedSegment R a b c (z.2 a) (u,v))) := by
  refine Prod.ext rfl ?_
  funext r
  have he := sampleObservedPrefix_endpoint R hab z u
  by_cases hr : r ≤ b
  · have hc : r ≤ c := hr.trans hbc
    have hout : r ∉ Ioc b c := fun h => h.1.not_ge hr
    by_cases hlow : a < r
    · simp [sampleObservedPrefix, extendObservedPrefix, hout, Subdivision.splitObservedSegment,
        Set.mem_Ioc, hlow, hr, hc]
    · simp [sampleObservedPrefix, extendObservedPrefix, hout, Set.mem_Ioc, hlow]
  · have hrb : b < r := lt_of_not_ge hr
    have har : a < r := hab.trans_lt hrb
    by_cases hc : r ≤ c
    · have hm₁ : r ∈ Ioc b c := ⟨hrb,hc⟩
      have hm₂ : r ∈ Ioc a c := ⟨har,hc⟩
      change extendObservedPrefix b c (sampleObservedPrefix R a b z u).2
          (observedSegment R b c ((sampleObservedPrefix R a b z u).2 b) v) r = _
      simp only [extendObservedPrefix, hm₁, hm₂, ite_true, Subdivision.splitObservedSegment, hr, ite_false, he]
    · simp [sampleObservedPrefix, extendObservedPrefix, Set.mem_Ioc, hr, hc]

def rowObservedPrefixKernel {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Kernel (ObservedPrefixState m) (ObservedPrefixState m) :=
  let raw := (rowStieltjesKernel R).comap (fun z : ObservedPrefixState m => (z.1,a,b,z.2 a))
    (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
      ((measurable_pi_apply a).comp measurable_snd))))
  (Kernel.id ×ₖ raw).map (fun z => sampleObservedPrefix R a b z.1 z.2)

theorem rowObservedPrefixKernel_apply {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (z : ObservedPrefixState m) :
    rowObservedPrefixKernel R a b z = (freshEdge R z.1 a b (z.2 a)).map (sampleObservedPrefix R a b z) := by
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hTag : Measurable (Prod.mk z : VectorBrownianSample m → ObservedPrefixState m × VectorBrownianSample m) :=
    measurable_const.prodMk measurable_id
  rw [rowObservedPrefixKernel, Kernel.map_apply _ (measurable_sampleObservedPrefix R a b),
    Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_sampleObservedPrefix R a b) hTag,
    rowStieltjesKernel_apply R hc (measurable_rowPotential R hc)]
  rfl

theorem rowObservedPrefixKernel_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) : IsMarkovKernel (rowObservedPrefixKernel R a b) := by
  refine ⟨fun z => ?_⟩
  rw [rowObservedPrefixKernel_apply R hR]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_sampleObservedPrefix R a b).comp (measurable_const.prodMk measurable_id)).aemeasurable).2
    ((normalizedRowLawsV3.1 m R hR).2.2.2.2.1 z.1 a b (z.2 a) hab)

theorem rowObservedPrefixKernel_self {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) : rowObservedPrefixKernel R a a = Kernel.id := by
  ext z : 1
  rw [rowObservedPrefixKernel_apply R hR, Kernel.id_apply]
  have he : sampleObservedPrefix R a a z = fun _ => z := by
    funext w
    refine Prod.ext rfl ?_
    funext r
    simp [sampleObservedPrefix, extendObservedPrefix]
  rw [he, Measure.map_const]
  have h := (normalizedRowLawsV3.1 m R hR).2.2.2.2.1 z.1 a a (z.2 a) le_rfl
  rw [measure_univ, one_smul]

theorem rowObservedPrefixKernel_comp {m : ℕ} (glue : RowPathCompositionStatement)
    (R : CascadeRow m) (hR : AdmissibleRow R) (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) :
    rowObservedPrefixKernel R b c ∘ₖ rowObservedPrefixKernel R a b = rowObservedPrefixKernel R a c := by
  let := rowObservedPrefixKernel_markov R hR a b hab
  let := rowObservedPrefixKernel_markov R hR b c hbc
  ext z : 1
  apply Measure.ext_of_lintegral
  intro f hf
  let W := VectorBrownianSample m
  let E : W → RowEdgeParameters m := fun u => (z.1,b,c,edgeField R a (z.2 a) u b)
  have hE : Measurable E := measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id))))
  let κ := (rowStieltjesKernel R).comap E hE
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hκ (u : W) : κ u = freshEdge R z.1 b c (edgeField R a (z.2 a) u b) := by
    unfold κ
    rw [Kernel.comap_apply, rowStieltjesKernel_apply R hclock (measurable_rowPotential R hclock)]
  let hS : IsSFiniteKernel κ := by unfold κ; infer_instance
  let finish := fun p : Level → Fin m → ℝ => (z.1, extendObservedPrefix a c z.2 p)
  have hFinish : Measurable finish := measurable_const.prodMk
    ((measurable_extendObservedPrefix a c).comp (measurable_const.prodMk measurable_id))
  have hPath := congrArg (fun ν : Measure (Level → Fin m → ℝ) => ∫⁻ y, f (finish y) ∂ν)
    (Subdivision.rowPathComposition_full_compProd glue R hR z.1 a b c (z.2 a) hab hbc κ hκ)
  have hLong : Measurable (fun w : W => observedSegment R a c (z.2 a) w) := by
    apply Measurable.of_eval
    intro r
    exact (measurable_edgeField_fixed R a _).comp (measurable_const.prodMk measurable_id)
  have hSplit := Subdivision.measurable_splitObservedSegment R a b c (z.2 a)
  change (∫⁻ p, f (finish p) ∂(freshEdge R z.1 a c (z.2 a)).map
      (observedSegment R a c (z.2 a))) =
    ∫⁻ p, f (finish p) ∂((freshEdge R z.1 a b (z.2 a)) ⊗ₘ κ).map
      (Subdivision.splitObservedSegment R a b c (z.2 a)) at hPath
  have hEval : Measurable (fun p : Level → Fin m → ℝ => f (finish p)) := hf.comp hFinish
  rw [lintegral_map hEval hLong, lintegral_map hEval hSplit] at hPath
  have hTest : Measurable (fun p : W × W => f (finish (Subdivision.splitObservedSegment R a b c (z.2 a) p))) :=
    (hf.comp hFinish).comp hSplit
  let _ : IsProbabilityMeasure (freshEdge R z.1 a b (z.2 a)) :=
    (normalizedRowLawsV3.1 m R hR).2.2.2.2.1 z.1 a b (z.2 a) hab
  rw [Measure.lintegral_compProd hTest] at hPath
  have hNext : Measurable (fun p => ∫⁻ y, f y ∂rowObservedPrefixKernel R b c p) := hf.lintegral_kernel
  have hFirst : Measurable (sampleObservedPrefix R a b z) :=
    (measurable_sampleObservedPrefix R a b).comp (measurable_const.prodMk measurable_id)
  have hLast : Measurable (sampleObservedPrefix R a c z) :=
    (measurable_sampleObservedPrefix R a c).comp (measurable_const.prodMk measurable_id)
  rw [Kernel.lintegral_comp _ _ _ hf, rowObservedPrefixKernel_apply R hR a b,
    lintegral_map hNext hFirst, rowObservedPrefixKernel_apply R hR a c, lintegral_map hf hLast]
  refine Eq.trans ?_ hPath.symm
  apply lintegral_congr
  intro u
  have hStep : Measurable (sampleObservedPrefix R b c (sampleObservedPrefix R a b z u)) :=
    (measurable_sampleObservedPrefix R b c).comp (measurable_const.prodMk measurable_id)
  rw [rowObservedPrefixKernel_apply R hR b c, lintegral_map hf hStep, hκ u,
    sampleObservedPrefix_endpoint R hab]
  exact lintegral_congr fun v => congrArg f (extendObservedPrefix_split R hbc z u v hab)

end SKUpper.Marked
