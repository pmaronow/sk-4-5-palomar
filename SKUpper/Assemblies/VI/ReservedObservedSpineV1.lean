module
public import SKUpper.MarkedAdapters.ObservedPathPrefixV2
public import SKUpper.Native.PhysicalSummandForkEntrance
import all SKUpper.Native.PhysicalSummandForkEntrance
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

namespace SKUpper.Route
open Marked

private abbrev TreeRecord (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (VectorBrownianSample m) (Configuration m) T

private def continueObservedSpine {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (leaf : SpinAddress T) (s : ObservedPrefixState m)
    (z : TreeRecord m T) : ObservedPrefixState m :=
  (s.1, fun r => if r ≤ q d then s.2 r else fieldAlong R q T leaf (s.2 (q d)) z r)

private theorem measurable_continueObservedSpine {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (leaf : SpinAddress T) :
    Measurable (fun z : ObservedPrefixState m × TreeRecord m T => continueObservedSpine R q T leaf z.1 z.2) := by
  apply (measurable_fst.comp measurable_fst).prodMk
  apply Measurable.of_eval
  intro r
  have hEval (t : Level) : Measurable (fun z : ObservedPrefixState m × TreeRecord m T => z.1.2 t) :=
    (measurable_pi_apply t).comp measurable_fst.snd
  by_cases h : r ≤ q d
  · simpa only [continueObservedSpine, h, ite_true] using hEval r
  · simpa only [continueObservedSpine, h, ite_false, Function.comp_def] using
      (measurable_fieldAlong R q T leaf r).comp
        ((hEval (q d)).prodMk measurable_snd)

private theorem continueObservedSpine_advance {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hq : Antitone q) (T : FiniteTerminalGenealogy d) (leaf : SpinAddress T)
    (s : ObservedPrefixState m) (w : VectorBrownianSample m) (z : TreeRecord m T) :
    continueObservedSpine R q (.advance T) leaf s (w,z) =
      continueObservedSpine R q T leaf (sampleObservedPrefix R (q (d+1)) (q d) s w) z := by
  refine Prod.ext rfl ?_
  funext r
  have hab : q (d+1) ≤ q d := hq (Nat.le_succ d)
  by_cases hOld : r ≤ q (d+1)
  · have hCut : r ≤ q d := hOld.trans hab
    simp [continueObservedSpine, hOld, hCut, sampleObservedPrefix, extendObservedPrefix,
      hOld.not_gt]
  · by_cases hCut : r ≤ q d
    · simp [continueObservedSpine, hOld, hCut, fieldAlong, sampleObservedPrefix,
        extendObservedPrefix, lt_of_not_ge hOld]
    · simp only [continueObservedSpine, hOld, hCut, ite_false, fieldAlong,
        sampleObservedPrefix_endpoint R hab]

set_option maxHeartbeats 1200000 in
private theorem continueObservedSpine_law {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) {d : ℕ}
    (T : FiniteTerminalGenealogy d) (leaf : SpinAddress T) (s : ObservedPrefixState m) :
    (treeContinuation R s.1 q T (s.2 (q d))).map (continueObservedSpine R q T leaf s) =
      rowObservedPrefixKernel R (q d) 1 s := by
  have hK : RecordKernelsOn R q := recordKernelsOn_of_rowKernel R q normalizedRowLawsV3.1 hR h₁ hq
  induction T generalizing s with
  | leaf =>
    let _ := (hK (.leaf)).2 s.1 (s.2 (q 0))
    have hConst : continueObservedSpine R q (.leaf) leaf s = fun _ => s := by
      funext z
      refine Prod.ext rfl ?_
      funext r
      simp [continueObservedSpine, h₁, show r ≤ (1 : Level) from r.property.2]
    rw [hConst, h₁, rowObservedPrefixKernel_self R hR, Kernel.id_apply,
      Measure.map_const]
    have hMass : treeContinuation R s.1 q (.leaf) (s.2 1) univ = 1 :=
      ((hK (.leaf)).2 s.1 (s.2 1)).measure_univ
    rw [hMass, one_smul]
  | @fork d T U ihT ihU =>
    let _ := (hK T).2 s.1 (s.2 (q d))
    let _ := (hK U).2 s.1 (s.2 (q d))
    cases leaf with
    | inl leaf =>
      have hRead : Measurable (continueObservedSpine R q T leaf s) :=
        (measurable_continueObservedSpine R q T leaf).comp measurable_prodMk_left
      change ((treeContinuation R s.1 q T (s.2 (q d))).prod
        (treeContinuation R s.1 q U (s.2 (q d)))).map
          (continueObservedSpine R q T leaf s ∘ Prod.fst) = _
      rw [← Measure.map_map hRead measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, ihT]
    | inr leaf =>
      have hRead : Measurable (continueObservedSpine R q U leaf s) :=
        (measurable_continueObservedSpine R q U leaf).comp measurable_prodMk_left
      change ((treeContinuation R s.1 q T (s.2 (q d))).prod
        (treeContinuation R s.1 q U (s.2 (q d)))).map
          (continueObservedSpine R q U leaf s ∘ Prod.snd) = _
      rw [← Measure.map_map hRead measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, ihU]
  | @advance d T ih =>
    let a := q (d+1)
    let b := q d
    have hab : a ≤ b := hq (Nat.le_succ d)
    let μ := freshEdge R s.1 a b (s.2 a)
    let sample := sampleObservedPrefix R a b s
    let K := fun w => treeContinuation R s.1 q T (edgeField R a (s.2 a) w b)
    let η := rowObservedPrefixKernel R b 1
    have hSample : Measurable sample :=
      (measurable_sampleObservedPrefix R a b).comp measurable_prodMk_left
    have hKm : Measurable K := (hK T).1.comp (measurable_const.prodMk
      ((measurable_edgeField_fixed R a b).comp measurable_prodMk_left))
    let read := continueObservedSpine R q (.advance T) leaf s
    have hRead : Measurable read :=
      (measurable_continueObservedSpine R q (.advance T) leaf).comp measurable_prodMk_left
    change (μ.bind (fun w => (K w).map (Prod.mk w))).map read = rowObservedPrefixKernel R a 1 s
    rw [← rowObservedPrefixKernel_comp rowPathCompositionV3 R hR a b 1 hab b.property.2,
      Kernel.comp_apply, rowObservedPrefixKernel_apply R hR a b,
      bind_map_measurable μ hSample η.measurable]
    refine map_tagged_entrance μ K (η ∘ sample) hKm (fun w => (hK T).2 _ _)
      (η.measurable.comp hSample) read hRead (fun w => ?_)
    change (K w).map (fun z => read (w,z)) = η (sample w)
    simp_rw [show (fun z => read (w,z)) = continueObservedSpine R q T leaf (sample w) from
      funext (continueObservedSpine_advance R q hq T leaf s w)]
    have hNext := ih leaf (sample w)
    rw [sampleObservedPrefix_endpoint R hab s w] at hNext
    exact hNext

theorem rawLaw_map_observedSpine {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h₁ : q 0 = 1) (hq : Antitone q) (h₀ : q d = 0)
    (T : FiniteTerminalGenealogy d) (leaf : SpinAddress T) :
    (rawLaw R q T).map (fun z => (z.1, fieldAlong R q T leaf 0 z.2)) =
      (rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g, 0)) := by
  have hK : RecordKernelsOn R q := recordKernelsOn_of_rowKernel R q normalizedRowLawsV3.1 hR h₁ hq
  let read := fun z : RawSample m T => (z.1, fieldAlong R q T leaf 0 z.2)
  have hRead : Measurable read := measurable_fst.prodMk (Measurable.of_eval fun r =>
    (measurable_fieldAlong R q T leaf r).comp (measurable_const.prodMk measurable_snd))
  refine map_tagged_entrance (rowRoot R) (fun g => treeContinuation R g q T 0) _
    ((hK T).1.comp (measurable_id.prodMk measurable_const)) (fun g => (hK T).2 g 0)
    ((rowObservedPrefixKernel R 0 1).measurable.comp (measurable_id.prodMk measurable_const))
    read hRead (fun g => ?_)
  have hReadEq : (fun z => read (g,z)) = continueObservedSpine R q T leaf (g, 0) := by
    funext z
    refine Prod.ext rfl ?_
    funext r
    by_cases hr : r ≤ q d
    · simp only [continueObservedSpine, hr, ite_true, read]
      exact fieldAlong_before_entry R q hq T leaf 0 z r hr
    · simp [continueObservedSpine, hr, read]
  rw [hReadEq, ← h₀]
  exact continueObservedSpine_law R hR q h₁ hq T leaf (g, 0)

end SKUpper.Route
