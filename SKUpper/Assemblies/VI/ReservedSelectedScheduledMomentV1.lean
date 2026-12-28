module
public import SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper

set_option maxHeartbeats 550000

namespace SKUpper.Route

private def originalTest {k : ℕ} (D : Trial) (G : OriginalTree k) (first second : Fin k × Fin k)
    (originalFirst : Bool) (y : ObservedTreeSample D.N k 3) : ℝ :=
  let ab := if originalFirst then first else second
  let j : Fin 3 := if originalFirst then 1 else 2
  physicalPairPart D G ab y.1 y.2.1 (y.2.2 j) .prefix

private def freshTest {k : ℕ} (D : Trial) (G : OriginalTree k) (first second : Fin k × Fin k)
    (originalFirst : Bool) (fresh : OverlapPart) (y : ObservedTreeSample D.N k 3) : ℝ :=
  let ab := if originalFirst then second else first
  let j : Fin 3 := if originalFirst then 2 else 1
  physicalPairPart D G ab y.1 y.2.1 (y.2.2 j) fresh

private def wholeOnSchedule {k : ℕ} (D : Trial) (G : OriginalTree k)
    (first second : Fin k × Fin k) (q : Level) (a : ℝ) (originalFirst : Bool)
    (y : ObservedTreeSample D.N k 3) : ℝ :=
  reservedClip D q a (enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q)
    (originalTest D G first second originalFirst y)

private def observedLaw {k : ℕ} (D : Trial) (G : OriginalTree k) (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) : Measure (ObservedTreeSample D.N k 3) :=
  observedTreeLaw (physicalRow D) G (reservedClassSchedulePathV6 original first second)
    (reservedClassScheduleMarksV6 G original first second)

def reservedReplacementMomentOnScheduleV1 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k) (q : Level) (a : ℝ)
    (originalFirst : Bool) (fresh : OverlapPart) (raw : Bool) : ℝ :=
  let μ := observedLaw D G original first second
  let U := wholeOnSchedule D G first second q a originalFirst
  let mean := ∫ y, U y ∂μ
  ∫ y, (if raw then
      centeredPairClip D q (y.2.1 (original 2)) (y.2.1 (original 3)) *
        originalTest D G first second originalFirst y - U y
    else U y - mean) * freshTest D G first second originalFirst fresh y ∂μ

theorem reservedReplacementMoment_eq_scheduledV1 {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool)
    (fresh : OverlapPart) (raw : Bool) :
    reservedReplacementMoment (D := D) q a X originalFirst fresh raw =
      reservedReplacementMomentOnScheduleV1 D X.history.original X.original X.first X.second
        q a originalFirst fresh raw := by
  cases originalFirst <;> rfl

theorem measurable_reservedReplacementMomentOnScheduleV1 {I : Type} [MeasurableSpace I]
    (D : Trial) (hρ : 0 < D.ρ) (rows : RowKernelStatement)
    {d k : ℕ} (T : FiniteTerminalGenealogy d) (labels : Fin k ≃ SpinAddress T)
    (schedule : I → ℕ → Level) (measured : ∀ j, Measurable (fun i => schedule i j))
    (valid : ∀ i, Antitone (schedule i) ∧ schedule i 0 = 1 ∧ schedule i d = 0)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k)
    (q : I → Level) (hq : Measurable q) (a : ℝ) (originalFirst : Bool)
    (fresh : OverlapPart) (raw : Bool) :
    Measurable (fun i => reservedReplacementMomentOnScheduleV1 D ⟨d,T,schedule i,valid i,labels⟩
      original first second (q i) a originalFirst fresh raw) := by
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
  let Z := fun u : Ω => (if raw then P u * V u - U u else U u - mean u.1) * F u
  have hZ : Measurable Z := by
    cases raw
    · exact (hU.sub (hMean.comp measurable_fst)).mul hF
    · exact ((hP.mul hV).sub hU).mul hF
  change Measurable (fun i => ∫ y, Z (i,y) ∂observedLaw D (G i) original first second)
  exact measurable_observedTreeIntegralOnScheduleV5 (physicalRow D) (physicalSourceRow_admissible D) rows
    T labels schedule measured valid path mark hMark Z hZ

end SKUpper.Route
