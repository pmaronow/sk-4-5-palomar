module
public import SKUpper.Route.Marked.NativeFiveLinear
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open SKUpper.Marked
namespace SKUpper.Route.MarkedHeat
open private rowTest_sub_mul_right from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

def incidentGraftValue (D : Trial) {k : ℕ} {H : HistoryTree k} (R : CascadeRow ((D.N-1)+2))
    (P : SourceTest D k) (color : Fin 2) (B : AddressedAppend H) : ℝ :=
  rowTestValue D R B.after.original (insertedTest B P (sourcePairTest D color (fun _ => sourceRestOverlap D)))

def clockGraftValue (D : Trial) {k : ℕ} {H : HistoryTree k} (R : CascadeRow ((D.N-1)+2))
    (P : SourceTest D k) (color : Fin 2) (B : AddressedAppend H) : ℝ :=
  rowTestValue D R B.after.original (fun σ => P (σ ∘ B.keep.spin) *
    (sourceProbeFeature D color (σ B.first) * sourceProbeFeature D color (σ B.second))) *
      extendedMean D (nativeTestedMeet B (.inr false) (.inr true))

theorem clockGraftValue_eq_observation (D : Trial) {k : ℕ} {H : HistoryTree k} (R : CascadeRow ((D.N-1)+2))
    (P : SourceTest D k) (color : Fin 2) (B : AddressedAppend H) :
    clockGraftValue D R P color B = graftMeetObservation D R B B.after.original
      (fun q y => (P (y ∘ Sum.inl) * (sourceProbeFeature D color (y (.inr false)) *
        sourceProbeFeature D color (y (.inr true)))) * extendedMean D q) := by
  unfold clockGraftValue graftMeetObservation labeledGraftObservation rowTestValue
  rw [integral_mul_const]
  rfl

theorem nativeDefect_eq_incident_sub_clock (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (P : SourceTest D k) (color : Fin 2)
    (B : AddressedAppend H) :
    graftMeetObservation D R B B.after.original (defectObservation D P color) =
      incidentGraftValue D R P color B - clockGraftValue D R P color B := by
  let G := B.after.original
  let q := nativeTestedMeet B (.inr false) (.inr true)
  let U := insertedTest B P (sourcePairTest D color (fun _ => sourceRestOverlap D))
  let V : SourceTest D B.arity := fun σ => P (σ ∘ B.keep.spin) *
    (sourceProbeFeature D color (σ B.first)*sourceProbeFeature D color (σ B.second))
  change _ = rowTestValue D R G U - rowTestValue D R G V * extendedMean D q
  rw [← rowTest_sub_mul_right D G R hR U V (extendedMean D q)]
  unfold graftMeetObservation labeledGraftObservation
  apply congrArg (rowTestValue D R G)
  funext σ
  change P (σ ∘ B.keep.spin) * ((sourceProbeFeature D color (σ B.first) * sourceProbeFeature D color (σ B.second)) *
    (sourceRestOverlap D (σ B.first) (σ B.second) - extendedMean D q)) =
    P (σ ∘ B.keep.spin) * ((sourceProbeFeature D color (σ B.first) * sourceProbeFeature D color (σ B.second)) *
    sourceRestOverlap D (σ B.first) (σ B.second)) - V σ * extendedMean D q
  dsimp only [V]
  ring

theorem nativeFiveDefect_eq_incident_sub_clock (D : Trial) {E : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource E H) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (P : SourceTest D k) (color : Fin 2)
    (hi : NativePayIntegrable A (incidentGraftValue D R P color))
    (hc : NativePayIntegrable A (clockGraftValue D R P color)) :
    nativeFiveSum E A (fun B => graftMeetObservation D R B B.after.original (defectObservation D P color)) =
      nativeFiveSum E A (incidentGraftValue D R P color) - nativeFiveSum E A (clockGraftValue D R P color) := by
  simp_rw [nativeDefect_eq_incident_sub_clock D R hR P color]
  exact nativeFiveSum_sub A _ _ hi hc

end SKUpper.Route.MarkedHeat
