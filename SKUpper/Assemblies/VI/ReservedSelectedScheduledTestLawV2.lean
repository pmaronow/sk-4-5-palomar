module
public import SKUpper.Assemblies.VI.ReservedSelectedScheduledMomentV1
import all SKUpper.Assemblies.VI.ReservedSelectedScheduledMomentV1
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import SKUpper.Marked.ScheduledRecords
import Mathlib.Probability.Kernel.Integral

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper

set_option maxHeartbeats 550000

namespace SKUpper.Route

def reservedReplacementPairOnScheduleV2 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k) (q : Level) (a : ℝ)
    (originalFirst : Bool) (fresh : OverlapPart) (raw : Bool) (y : ObservedTreeSample D.N k 3) : ℝ × ℝ :=
  let μ := observedLaw D G original first second
  let U := wholeOnSchedule D G first second q a originalFirst
  let mean := ∫ x, U x ∂μ
  (if raw then
      centeredPairClip D q (y.2.1 (original 2)) (y.2.1 (original 3)) *
        originalTest D G first second originalFirst y - U y
    else U y - mean, freshTest D G first second originalFirst fresh y)

theorem reservedReplacementPair_eq_scheduledV2 {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool)
    (fresh : OverlapPart) (raw : Bool) (y : ObservedTreeSample D.N X.arity 3) :
    reservedReplacementPair (D := D) q a X originalFirst fresh raw y =
      reservedReplacementPairOnScheduleV2 D X.history.original X.original X.first X.second
        q a originalFirst fresh raw y := by
  cases originalFirst <;> rfl

theorem measurable_reservedReplacementPairOnScheduleV2 {I : Type} [MeasurableSpace I]
    (D : Trial) (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    {d k : ℕ} (T : FiniteTerminalGenealogy d) (labels : Fin k ≃ SpinAddress T)
    (schedule : I → ℕ → Level) (measured : ∀ j, Measurable (fun i => schedule i j))
    (valid : ∀ i, Antitone (schedule i) ∧ schedule i 0 = 1 ∧ schedule i d = 0)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k)
    (q : I → Level) (hq : Measurable q) (a : ℝ) (originalFirst : Bool)
    (fresh : OverlapPart) (raw : Bool) :
    Measurable (fun u : I × ObservedTreeSample D.N k 3 =>
      reservedReplacementPairOnScheduleV2 D ⟨d,T,schedule u.1,valid u.1,labels⟩
        original first second (q u.1) a originalFirst fresh raw u.2) := by
  classical
  let G (i : I) : OriginalTree k := ⟨d,T,schedule i,valid i,labels⟩
  let Ω := I × ObservedTreeSample D.N k 3
  let path := reservedClassSchedulePathV6 original first second
  let mark (i : I) := reservedClassScheduleMarksV6 (G i) original first second
  have hMeet (ab : Fin k × Fin k) : Measurable (fun i => pairMeet (G i) ab) :=
    measured (observationCommonLevel T (labels ab.1) (labels ab.2))
  have hMark (j : Fin 3) : Measurable (fun i => mark i j) := by
    unfold mark reservedClassScheduleMarksV6
    split
    · exact hMeet _
    · split <;> exact hMeet _
  have hLevel : Measurable (fun u : Ω => q u.1) := hq.comp measurable_fst
  have hSpin (j : Fin k) : Measurable (fun u : Ω => u.2.2.1 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.fst
  have hField (j : Fin 3) : Measurable (fun u : Ω => u.2.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd.snd
  have hPart (ab : Fin k × Fin k) (j : Fin 3) (part : OverlapPart) :
      Measurable (fun u : Ω => physicalPairPart D (G u.1) ab u.2.1 u.2.2.1 (u.2.2.2 j) part) := by
    have level : Measurable (fun u : Ω => pairMeet (G u.1) ab) := (hMeet ab).comp measurable_fst
    have entering := (jointEnteringSelf_measurableV6 D).comp
      (level.prodMk (measurable_snd.fst.prodMk (hField j)))
    have mean := (expectedSelfOverlap_measurableV6 D).comp level
    have overlap_read := (measurable_of_finite (fun st : Configuration D.N × Configuration D.N =>
      overlap D.N st.1 st.2)).comp ((hSpin ab.1).prodMk (hSpin ab.2))
    cases part
    · exact entering.sub mean
    · exact overlap_read.sub entering
  let V := fun u : Ω => originalTest D (G u.1) first second originalFirst u.2
  have hV : Measurable V :=
    hPart (if originalFirst then first else second) (if originalFirst then 1 else 2) .prefix
  let F := fun u : Ω => freshTest D (G u.1) first second originalFirst fresh u.2
  have hF : Measurable F :=
    hPart (if originalFirst then second else first) (if originalFirst then 2 else 1) fresh
  let P := fun u : Ω => centeredPairClip D (q u.1) (u.2.2.1 (original 2)) (u.2.2.1 (original 3))
  have hP : Measurable P := by
    have read : Measurable (fun u : Ω => (q u.1, u.2.2.1 (original 2), u.2.2.1 (original 3))) :=
      hLevel.prodMk ((hSpin (original 2)).prodMk (hSpin (original 3)))
    simpa only [P, Function.comp_def] using (jointCenteredPairClip_measurableV6 D hρ).comp read
  let B := fun u : Ω => enteringSelf D (q u.1) u.2.1 (u.2.2.2 0) - expectedSelfOverlap D (q u.1)
  have hB : Measurable B := by
    have read : Measurable (fun u : Ω => (q u.1, u.2.1, u.2.2.2 0)) :=
      hLevel.prodMk (measurable_snd.fst.prodMk (hField 0))
    convert ((jointEnteringSelf_measurableV6 D).comp read).sub
      ((expectedSelfOverlap_measurableV6 D).comp hLevel) using 1
    funext u
    rfl
  have hC := (reservedClipMean_measurableV6 D hρ).comp hLevel
  have hClip {r z : Ω → ℝ} (hr : Measurable r) (hz : Measurable z) :
      Measurable (fun u => clip (r u) (z u)) := hr.neg.max (hr.min hz)
  let U : Ω → ℝ := fun u => wholeOnSchedule D (G u.1) first second (q u.1) a originalFirst u.2
  have hU : Measurable U := by
    have hw : Measurable (fun u : Ω => 2 * |B u| + a) := (hB.abs.const_mul 2).add_const a
    change Measurable (fun u => clip (endpointWidth D.N) (B u) * clip (2 * |B u| + a) (V u) -
      clipMean D (q u.1) * V u)
    exact ((hClip measurable_const hB).mul (hClip hw hV)).sub (hC.mul hV)
  let mean (i : I) := ∫ y, U (i,y) ∂observedLaw D (G i) original first second
  have hMean : Measurable mean :=
    measurable_observedTreeIntegralOnScheduleV5 (physicalRow D) (physicalSourceRow_admissible D) rows
      T labels schedule measured valid path mark hMark U hU
  change Measurable (fun u : Ω => (if raw then P u * V u - U u else U u - mean u.1, F u))
  cases raw
  · exact (hU.sub (hMean.comp measurable_fst)).prodMk hF
  · exact ((hP.mul hV).sub hU).prodMk hF

theorem measurable_reservedReplacementTestLawOnScheduleV2 {I : Type} [MeasurableSpace I]
    (D : Trial) (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    {d k : ℕ} (T : FiniteTerminalGenealogy d) (labels : Fin k ≃ SpinAddress T)
    (schedule : I → ℕ → Level) (measured : ∀ j, Measurable (fun i => schedule i j))
    (valid : ∀ i, Antitone (schedule i) ∧ schedule i 0 = 1 ∧ schedule i d = 0)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k)
    (q : I → Level) (hq : Measurable q) (a : ℝ) (originalFirst : Bool)
    (fresh : OverlapPart) (raw : Bool) :
    Measurable (fun i => let G : OriginalTree k := ⟨d,T,schedule i,valid i,labels⟩
      (observedTreeLaw (physicalRow D) G (reservedClassSchedulePathV6 original first second)
        (reservedClassScheduleMarksV6 G original first second)).map (fun y =>
        (PUnit.unit, reservedReplacementPairOnScheduleV2 D G original first second
          (q i) a originalFirst fresh raw y))) := by
  let G (i : I) : OriginalTree k := ⟨d,T,schedule i,valid i,labels⟩
  let path := reservedClassSchedulePathV6 original first second
  let mark (i : I) := reservedClassScheduleMarksV6 (G i) original first second
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  have hclock (j : Fin D.N) : Measurable (R.clock j) := (hR.2.2.2 j).2.1.measurable
  have hMeet (ab : Fin k × Fin k) : Measurable (fun i => pairMeet (G i) ab) :=
    measured (observationCommonLevel T (labels ab.1) (labels ab.2))
  have hm (j : Fin 3) : Measurable (fun i => mark i j) := by
    unfold mark reservedClassScheduleMarksV6
    split
    · exact hMeet _
    · split <;> exact hMeet _
  let observe : I × Marked.RawSample D.N T → ObservedTreeSample D.N k 3 := fun z =>
    (z.2.1, (fun j => spinAt (E := VectorBrownianSample D.N) (labels j) z.2.2),
      fun j => fieldAlong R (schedule z.1) T (labels (path j)) 0 z.2.2 (mark z.1 j))
  have hObserve : Measurable observe := by
    refine measurable_snd.fst.prodMk ((Measurable.of_eval fun j => ?_).prodMk
      (Measurable.of_eval fun j => ?_))
    · exact (measurable_observationLeafSpin T (labels j)).comp measurable_snd.snd
    · exact (measurable_fieldAlongOnScheduleV5 R hclock schedule measured (fun i => mark i j) (hm j) T
        (labels (path j))).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  let pay : I × ObservedTreeSample D.N k 3 → PUnit × ℝ × ℝ := fun u =>
    (PUnit.unit, reservedReplacementPairOnScheduleV2 D (G u.1) original first second
      (q u.1) a originalFirst fresh raw u.2)
  have hPay : Measurable pay := measurable_const.prodMk
    (measurable_reservedReplacementPairOnScheduleV2 D hρ rows T labels schedule measured valid
      original first second q hq a originalFirst fresh raw)
  let read : I × Marked.RawSample D.N T → PUnit × ℝ × ℝ := pay ∘ fun z => (z.1, observe z)
  have hRead : Measurable read := hPay.comp (measurable_fst.prodMk hObserve)
  let κ : Kernel I (Marked.RawSample D.N T) := ⟨_, Marked.scheduledRawLaw R hR schedule measured T⟩
  let _ : IsMarkovKernel κ := ⟨fun i => (rows D.N R hR).2.2.2.2.2.2.2 d (schedule i) T
    (valid i).2.1 (valid i).1 (valid i).2.2⟩
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he (i : I) :
      ((observedLaw D (G i) original first second).map (fun y => pay (i,y))) S =
        κ i (Prod.mk i ⁻¹' (read ⁻¹' S)) := by
    change (((κ i).map (observe ∘ Prod.mk i)).map (pay ∘ Prod.mk i)) S = _
    rw [Measure.map_map (hPay.comp measurable_prodMk_left) (hObserve.comp measurable_prodMk_left),
      Measure.map_apply ((hPay.comp measurable_prodMk_left).comp (hObserve.comp measurable_prodMk_left)) hS]
    rfl
  change Measurable (fun i => ((observedLaw D (G i) original first second).map
    (fun y => pay (i,y))) S)
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hRead hS)

end SKUpper.Route
