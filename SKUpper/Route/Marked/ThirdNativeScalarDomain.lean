module
public import SKUpper.Route.Marked.ThirdNativeColorCut
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.W.K_III_9_8_scalar_motion_V5_e94493949e1f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup FiniteTerminalGenealogy
open scoped NNReal
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.clock_properties SKUpper.speed_pos SKUpper.scalarRow_admissible
  SKUpper.scalarEndpoint_eq SKUpper.treeValue_leaf SKUpper.treeValue_fork SKUpper.treeValue_bound
  SKUpper.treeValue_advance SKUpper.transition_integral SKUpper.transition_eq
  from SKUpper.W.K_III_9_8_scalar_motion_V5_e94493949e1f.Main

structure ScalarCutDomain (D : Trial) : Prop where
  speed : 0 < scalarSpeed D
  row : AdmissibleRow (responseScalarRow D)
  mono : Monotone (varianceMap D)
  zero : varianceMap D 0 = 0
  one : varianceMap D 1 = 1

theorem scalarCutDomain {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) : ScalarCutDomain D := by
  obtain ⟨hm,h0,h1,hmass,_⟩ := SKUpper.clock_properties Marked.trialVarianceTransportV4 D K trial dom.2.2
  have speed := SKUpper.speed_pos D dom.2.1
  exact ⟨speed, SKUpper.scalarRow_admissible D speed hmass, hm.monotone,h0,h1⟩

namespace ScalarCutDomain
variable {D : Trial} (h : ScalarCutDomain D)
include h

theorem endpoint (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : ℝ) :
    (edgeEndpoint (responseScalarRow D) g a b (fun _ => x)).map (fun y => y 0) =
      scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab x :=
  SKUpper.scalarEndpoint_eq D h.speed h.row.2.1 g a b hab x

theorem leaf (Q : ℕ → Level) (L : List (SpinAddress .leaf)) (x : ℝ) :
    reservedScalarTreeValueV5 D 0 Q .leaf L x = if L.length % 2 = 0 then 1 else Real.tanh x :=
  SKUpper.treeValue_leaf D h.row Q L x

theorem bound (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (x : ℝ) : |reservedScalarTreeValueV5 D 0 Q T L x| ≤ 1 :=
  SKUpper.treeValue_bound D h.row Q hQ T L x

theorem fork (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T U : FiniteTerminalGenealogy d)
    (L : List (SpinAddress (.fork T U))) (x : ℝ) :
    reservedScalarTreeValueV5 D 0 Q (.fork T U) L x =
      reservedScalarTreeValueV5 D 0 Q T (reservedScalarLeftLeavesV5 L) x *
        reservedScalarTreeValueV5 D 0 Q U (reservedScalarRightLeavesV5 L) x :=
  congrFun (SKUpper.treeValue_fork D h.row Q hQ T U L) x

theorem advance (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (x : ℝ) :
    reservedScalarTreeValueV5 D 0 Q (.advance T) L x =
      scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D) (Q (d+1)) (Q d)
        (hQ (Nat.le_succ d)) (reservedScalarTreeValueV5 D 0 Q T L) x :=
  (congrFun (SKUpper.treeValue_advance D h.speed h.row Q hQ T L) x).trans
    (SKUpper.transition_eq D _ _ (hQ (Nat.le_succ d)) _ x)

theorem advance_edge (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (hm : Measurable (reservedScalarTreeValueV5 D 0 Q T L)) (x : ℝ) :
    reservedScalarTreeValueV5 D 0 Q (.advance T) L x =
      ∫ y, reservedScalarTreeValueV5 D 0 Q T L (y 0)
        ∂edgeEndpoint (responseScalarRow D) 0 (Q (d+1)) (Q d) (fun _ => x) :=
  (congrFun (SKUpper.treeValue_advance D h.speed h.row Q hQ T L) x).trans
    (SKUpper.transition_integral D h.speed h.row _ _ (hQ (Nat.le_succ d)) _ hm x)

end ScalarCutDomain
end SKUpper.Route.MarkedHeat.ThirdNative
