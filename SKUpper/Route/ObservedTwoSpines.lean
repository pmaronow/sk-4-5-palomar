module
public import SKUpper.Assemblies.VI.ReservedObservedSpineV1
import all SKUpper.Assemblies.VI.ReservedObservedSpineV1
import all SKUpper.Native.PhysicalSummandForkEntrance
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import all SKUpper.Marked.SubdivisionObserved
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
namespace SKUpper.Route
open Marked

open private TreeRecord continueObservedSpine measurable_continueObservedSpine
  continueObservedSpine_advance continueObservedSpine_law
  from SKUpper.Assemblies.VI.ReservedObservedSpineV1
open private map_tagged_entrance from SKUpper.Native.PhysicalSummandForkEntrance
open private bind_map_measurable from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
open private map_compProd_comap_first from SKUpper.Marked.SubdivisionObserved

private theorem compProd_section {A B C : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsMarkovKernel κ] (η : Kernel B C) [IsMarkovKernel η] (x : A) :
    κ x ⊗ₘ η = ((Kernel.id ×ₖ η) ∘ₖ κ) x := by
  rw [Measure.compProd_eq_comp_prod, Kernel.comp_apply]

private theorem measurable_compProd_sections {A B C : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel A B) [IsMarkovKernel κ] (η : Kernel B C) [IsMarkovKernel η] :
    Measurable (fun x => κ x ⊗ₘ η) := by
  simp_rw [compProd_section κ η]
  exact ((Kernel.id ×ₖ η) ∘ₖ κ).measurable

private theorem bind_compProd_sections {A B C : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsMarkovKernel κ]
    (η : Kernel B C) [IsMarkovKernel η] :
    μ.bind (fun x => κ x ⊗ₘ η) = (κ ∘ₘ μ) ⊗ₘ η := by
  simp_rw [compProd_section κ η]
  change ((Kernel.id ×ₖ η) ∘ₖ κ) ∘ₘ μ = _
  rw [← Measure.comp_assoc, ← Measure.compProd_eq_comp_prod]

private theorem product_eq_continuation {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) (s : ObservedPrefixState m) :
    (rowObservedPrefixKernel R a 1 s).prod (rowObservedPrefixKernel R a 1 s) =
      (rowObservedPrefixKernel R a 1 s) ⊗ₘ rowObservedPrefixKernel R a 1 := by
  let K := rowObservedPrefixKernel R a 1
  let μ := freshEdge R s.1 a 1 (s.2 a)
  let sample := sampleObservedPrefix R a 1 s
  let _ := rowObservedPrefixKernel_markov R hR a 1 a.property.2
  let _ : IsProbabilityMeasure μ :=
    (normalizedRowLawsV3.1 m R hR).2.2.2.2.1 s.1 a 1 (s.2 a) a.property.2
  have hSample : Measurable sample :=
    (measurable_sampleObservedPrefix R a 1).comp measurable_prodMk_left
  have hLaw : K s = μ.map sample := rowObservedPrefixKernel_apply R hR a 1 s
  have hPrefix (w : VectorBrownianSample m) : K (sample w) = K s := by
    have ha : (sample w).2 a = s.2 a := by
      simp [sample, sampleObservedPrefix, extendObservedPrefix]
    have hRead : sampleObservedPrefix R a 1 (sample w) = sample := by
      funext v
      refine Prod.ext rfl ?_
      funext r
      change extendObservedPrefix a 1 (sample w).2 (observedSegment R a 1 ((sample w).2 a) v) r = _
      rw [ha]
      by_cases hr : r ∈ Ioc a 1
      · simp [extendObservedPrefix, sample, sampleObservedPrefix, hr]
      · simp [extendObservedPrefix, sample, sampleObservedPrefix, hr]
    change rowObservedPrefixKernel R a 1 (sample w) = _
    rw [rowObservedPrefixKernel_apply R hR, hRead, ha]
    exact hLaw.symm
  have he : K.comap sample hSample = Kernel.const _ (K s) := by
    ext w : 1
    exact hPrefix w
  change (K s).prod (K s) = (K s) ⊗ₘ K
  calc
    (K s).prod (K s) = (μ.prod (K s)).map (Prod.map sample id) := by
      rw [← Measure.map_prod_map _ _ hSample measurable_id, Measure.map_id, ← hLaw]
    _ = (μ ⊗ₘ K.comap sample hSample).map (Prod.map sample id) := by
      rw [he, Measure.compProd_const]
    _ = (K s) ⊗ₘ K := by
      rw [map_compProd_comap_first μ sample hSample K, ← hLaw]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem continueTwoSpines_law {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) {d : ℕ}
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) (s : ObservedPrefixState m) :
    (treeContinuation R s.1 q T (s.2 (q d))).map
        (fun r => (continueObservedSpine R q T i s r, continueObservedSpine R q T j s r)) =
      (rowObservedPrefixKernel R (q d) 1 s) ⊗ₘ
        rowObservedPrefixKernel R (q (observationCommonLevel T i j)) 1 := by
  have hK : RecordKernelsOn R q := recordKernelsOn_of_rowKernel R q normalizedRowLawsV3.1 hR h₁ hq
  induction T generalizing s with
  | leaf =>
    have hConst (i : SpinAddress (.leaf : FiniteTerminalGenealogy 0)) :
        continueObservedSpine R q .leaf i s = fun _ => s := by
      funext z
      refine Prod.ext rfl ?_
      funext r
      simp [continueObservedSpine, h₁, show r ≤ (1 : Level) from r.property.2]
    change (treeContinuation R s.1 q .leaf (s.2 (q 0))).map _ =
      (rowObservedPrefixKernel R (q 0) 1 s) ⊗ₘ rowObservedPrefixKernel R (q 0) 1
    simp_rw [hConst]
    rw [h₁, rowObservedPrefixKernel_self R hR, Kernel.id_apply, Measure.compProd_id,
      Measure.map_const, ((hK .leaf).2 s.1 (s.2 1)).measure_univ, one_smul]
    exact (Measure.map_dirac' (show Measurable (Function.diag : ObservedPrefixState m →
      ObservedPrefixState m × ObservedPrefixState m) from measurable_id.prodMk measurable_id) s).symm
  | @fork d T U ihT ihU =>
    let μ := treeContinuation R s.1 q T (s.2 (q d))
    let ν := treeContinuation R s.1 q U (s.2 (q d))
    let _ : IsProbabilityMeasure μ := (hK T).2 s.1 (s.2 (q d))
    let _ : IsProbabilityMeasure ν := (hK U).2 s.1 (s.2 (q d))
    have hmT (i : SpinAddress T) : Measurable (continueObservedSpine R q T i s) :=
      (measurable_continueObservedSpine R q T i).comp measurable_prodMk_left
    have hmU (i : SpinAddress U) : Measurable (continueObservedSpine R q U i s) :=
      (measurable_continueObservedSpine R q U i).comp measurable_prodMk_left
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        let read := fun r => (continueObservedSpine R q T i s r, continueObservedSpine R q T j s r)
        change (μ.prod ν).map (read ∘ Prod.fst) = _
        rw [← Measure.map_map ((hmT i).prodMk (hmT j)) measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul]
        exact ihT i j s
      | inr j =>
        change (μ.prod ν).map (Prod.map (continueObservedSpine R q T i s)
          (continueObservedSpine R q U j s)) = _
        rw [← Measure.map_prod_map _ _ (hmT i) (hmU j),
          continueObservedSpine_law R hR q h₁ hq, continueObservedSpine_law R hR q h₁ hq]
        exact product_eq_continuation R hR (q d) s
    | inr i =>
      cases j with
      | inl j =>
        change (μ.prod ν).map (Prod.map (continueObservedSpine R q U i s)
          (continueObservedSpine R q T j s) ∘ Prod.swap) = _
        rw [← Measure.map_map ((hmU i).prodMap (hmT j)) measurable_swap, Measure.prod_swap,
          ← Measure.map_prod_map _ _ (hmU i) (hmT j),
          continueObservedSpine_law R hR q h₁ hq, continueObservedSpine_law R hR q h₁ hq]
        exact product_eq_continuation R hR (q d) s
      | inr j =>
        let read := fun r => (continueObservedSpine R q U i s r, continueObservedSpine R q U j s r)
        change (μ.prod ν).map (read ∘ Prod.snd) = _
        rw [← Measure.map_map ((hmU i).prodMk (hmU j)) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact ihU i j s
  | @advance d T ih =>
    let a := q (d+1)
    let b := q d
    have hab : a ≤ b := hq (Nat.le_succ d)
    let μ := freshEdge R s.1 a b (s.2 a)
    let sample := sampleObservedPrefix R a b s
    let K := fun w => treeContinuation R s.1 q T (edgeField R a (s.2 a) w b)
    let κ := rowObservedPrefixKernel R b 1
    let η := rowObservedPrefixKernel R (q (observationCommonLevel T i j)) 1
    let _ : IsMarkovKernel κ := rowObservedPrefixKernel_markov R hR b 1 b.property.2
    let _ : IsMarkovKernel η := rowObservedPrefixKernel_markov R hR _ 1 (q _).property.2
    let _ := rowObservedPrefixKernel_markov R hR a b hab
    have hSample : Measurable sample :=
      (measurable_sampleObservedPrefix R a b).comp measurable_prodMk_left
    have hKm : Measurable K := (hK T).1.comp (measurable_const.prodMk
      ((measurable_edgeField_fixed R a b).comp measurable_prodMk_left))
    let read := fun r : TreeRecord m (.advance T) =>
      (continueObservedSpine R q (.advance T) i s r, continueObservedSpine R q (.advance T) j s r)
    have hRead : Measurable read := ((measurable_continueObservedSpine R q (.advance T) i).comp
      measurable_prodMk_left).prodMk ((measurable_continueObservedSpine R q (.advance T) j).comp
      measurable_prodMk_left)
    change (μ.bind (fun w => (K w).map (Prod.mk w))).map read =
      (rowObservedPrefixKernel R a 1 s) ⊗ₘ η
    calc
      _ = μ.bind (fun w => κ (sample w) ⊗ₘ η) := by
        refine map_tagged_entrance μ K _ hKm (fun w => (hK T).2 _ _)
          ((measurable_compProd_sections κ η).comp hSample) read hRead (fun w => ?_)
        have he : (fun r => read (w,r)) = fun r =>
            (continueObservedSpine R q T i (sample w) r, continueObservedSpine R q T j (sample w) r) :=
          funext fun r => Prod.ext (continueObservedSpine_advance R q hq T i s w r)
            (continueObservedSpine_advance R q hq T j s w r)
        rw [he]
        have hNext := ih i j (sample w)
        rw [sampleObservedPrefix_endpoint R hab s w] at hNext
        exact hNext
      _ = ((rowObservedPrefixKernel R a b s).bind (fun y => κ y ⊗ₘ η)) := by
        rw [rowObservedPrefixKernel_apply R hR a b,
          bind_map_measurable μ hSample (measurable_compProd_sections κ η)]
        rfl
      _ = (rowObservedPrefixKernel R a 1 s) ⊗ₘ η := by
        rw [bind_compProd_sections _ κ η]
        change ((κ ∘ₖ rowObservedPrefixKernel R a b) s) ⊗ₘ η = _
        rw [rowObservedPrefixKernel_comp rowPathCompositionV3 R hR a b 1 hab b.property.2]

set_option maxHeartbeats 1200000 in

theorem rawLaw_map_twoObservedSpines {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q d = 0)
    (T : FiniteTerminalGenealogy d) (i j : SpinAddress T) :
    (rawLaw R q T).map (fun z => ((z.1, fieldAlong R q T i 0 z.2),
      (z.1, fieldAlong R q T j 0 z.2))) =
      ((rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))) ⊗ₘ
        rowObservedPrefixKernel R (q (observationCommonLevel T i j)) 1 := by
  have hK : RecordKernelsOn R q := recordKernelsOn_of_rowKernel R q normalizedRowLawsV3.1 hR h₁ hq
  let _ := (normalizedRowLawsV3.1 m R hR).1
  let read (i : SpinAddress T) := fun z : RawSample m T => (z.1, fieldAlong R q T i 0 z.2)
  have hRead (i : SpinAddress T) : Measurable (read i) :=
    measurable_fst.prodMk (Measurable.of_eval fun r =>
      (measurable_fieldAlong R q T i r).comp (measurable_const.prodMk measurable_snd))
  let enter := fun g : Couplings m => ((g,0) : ObservedPrefixState m)
  have hEnter : Measurable enter := measurable_id.prodMk measurable_const
  let κ := (rowObservedPrefixKernel R 0 1).comap enter hEnter
  let η := rowObservedPrefixKernel R (q (observationCommonLevel T i j)) 1
  let _ := rowObservedPrefixKernel_markov R hR 0 1 zero_le_one
  let _ : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  let _ : IsMarkovKernel η := rowObservedPrefixKernel_markov R hR _ 1 (q _).property.2
  change (rawLaw R q T).map (fun z => (read i z, read j z)) = (κ ∘ₘ rowRoot R) ⊗ₘ η
  rw [← bind_compProd_sections (rowRoot R) κ η]
  refine map_tagged_entrance (rowRoot R) (fun g => treeContinuation R g q T 0) _
    ((hK T).1.comp (measurable_id.prodMk measurable_const)) (fun g => (hK T).2 g 0)
    (measurable_compProd_sections κ η) _ ((hRead i).prodMk (hRead j)) (fun g => ?_)
  have hReadEq (i : SpinAddress T) (z : TreeRecord m T) :
      read i (g,z) = continueObservedSpine R q T i (g,0) z := by
    refine Prod.ext rfl ?_
    funext r
    by_cases hr : r ≤ q d
    · simp only [continueObservedSpine, hr, ite_true, read]
      exact fieldAlong_before_entry R q hq T i 0 z r hr
    · simp [continueObservedSpine, hr, read]
  simp_rw [hReadEq]
  change (treeContinuation R g q T 0).map _ = (rowObservedPrefixKernel R 0 1 (g,0)) ⊗ₘ η
  rw [← h₀]
  exact continueTwoSpines_law R hR q h₁ hq T i j (g,0)

end SKUpper.Route
