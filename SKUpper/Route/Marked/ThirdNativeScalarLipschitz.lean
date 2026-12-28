module
public import SKUpper.Route.Marked.ThirdNativeScalarDomain
import all SKUpper.Assemblies.VI.ReservedScalarTreeRegularityV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon QuantitativeFollowup FiniteTerminalGenealogy Set
open scoped NNReal
namespace SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
open private SKUpper.scalarSign_rpow SKUpper.scalarFlowGain_zeroV5 SKUpper.scalarFlowGain_addV5
  SKUpper.scalarTransitionParityV5 SKUpper.lipschitz_scalar_productV5
  from SKUpper.Assemblies.VI.ReservedScalarTreeRegularityV5

theorem regularity {D : Trial} (h : ScalarCutDomain D) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    let β := Real.sqrt (scalarSpeed D)
    let V := reservedScalarTreeValueV5 D 0 Q T L
    LipschitzWith ((L.length : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q d : ℝ))) V ∧
      (∀ x, V (-x) = (-1 : ℝ)^L.length * V x) := by
  let β := Real.sqrt (scalarSpeed D)
  have hβ : β ≠ 0 := Real.sqrt_ne_zero'.mpr h.speed
  induction T with
  | leaf =>
    change LipschitzWith ((L.length : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q 0 : ℝ)))
      (reservedScalarTreeValueV5 D 0 Q .leaf L) ∧ _
    have topR : (Q 0 : ℝ) = 1 := congrArg (fun t : Level => (t : ℝ)) top
    rw [topR, sub_self, scalarFlowGain_zeroV5, mul_one]
    have h (x : ℝ) := h.leaf Q L x
    have hn := scalarSign_rpow false L.length
    simp only [Paper.spinSign, Bool.false_eq_true, ite_false] at hn
    by_cases e : L.length % 2 = 0
    · have h' : reservedScalarTreeValueV5 D 0 Q .leaf L = fun _ => 1 := by
        funext x; simpa only [e, ite_true] using h x
      constructor
      · rw [h']
        exact (LipschitzWith.const (1 : ℝ)).weaken zero_le
      · intro x
        simp only [h', hn, e, ite_true, one_mul]
    · have h' : reservedScalarTreeValueV5 D 0 Q .leaf L = Real.tanh := by
        funext x; simpa only [e, ite_false] using h x
      have hl : (1 : ℝ≥0) ≤ L.length := by
        have b : 1 ≤ L.length := by omega
        exact_mod_cast b
      simp only [h', hn, e, ite_false, neg_one_mul]
      exact ⟨Paper.lipschitzWith_tanh.weaken hl, Real.tanh_neg⟩
  | @fork d T U ihT ihU =>
    let P := reservedScalarLeftLeavesV5 L
    let S := reservedScalarRightLeavesV5 L
    let gain := reservedScalarFlowGainV5 β (1-(Q d : ℝ))
    obtain ⟨hT, pT⟩ := ihT P
    obtain ⟨hU, pU⟩ := ihU S
    have he : reservedScalarTreeValueV5 D 0 Q (.fork T U) L = fun x =>
        reservedScalarTreeValueV5 D 0 Q T P x * reservedScalarTreeValueV5 D 0 Q U S x :=
      funext (h.fork Q mono T U L)
    constructor
    · rw [he]
      have h := lipschitz_scalar_productV5 hT hU
        (h.bound Q mono T P)
        (h.bound Q mono U S)
      have hlen : (P.length : ℝ≥0) + (S.length : ℝ≥0) = L.length := by
        exact_mod_cast reservedScalarLeaves_lengthV5 L
      change LipschitzWith ((P.length : ℝ≥0) * gain + (S.length : ℝ≥0) * gain) _ at h
      rw [← add_mul, hlen] at h
      exact h
    · intro x
      rw [he]
      dsimp only
      rw [pT x, pU x, ← reservedScalarLeaves_lengthV5 L, pow_add]
      change ((-1 : ℝ)^P.length * _) * ((-1 : ℝ)^S.length * _) = _
      ring
  | @advance d T ih =>
    obtain ⟨hT, pT⟩ := ih L
    have ha := mono (Nat.le_succ d)
    have he : reservedScalarTreeValueV5 D 0 Q (.advance T) L =
        scalarTransitionExpectation β (imageProfile D) (Q (d+1)) (Q d) ha
          (reservedScalarTreeValueV5 D 0 Q T L) :=
      funext (h.advance Q mono T L)
    have hB (x : ℝ) : ‖reservedScalarTreeValueV5 D 0 Q T L x‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact h.bound Q mono T L x
    constructor
    · rw [he]
      have h := reservedScalarTransition_lipschitzV5 β hβ (imageProfile D) (Q (d+1)) (Q d) ha
        (reservedScalarTreeValueV5 D 0 Q T L) hT hB
      change LipschitzWith (((L.length : ℝ≥0)*reservedScalarFlowGainV5 β (1-(Q d : ℝ))) *
        reservedScalarFlowGainV5 β ((Q d : ℝ)-Q (d+1))) _ at h
      rw [mul_assoc, scalarFlowGain_addV5, show 1-(Q d : ℝ)+((Q d : ℝ)-Q (d+1)) =
        1-(Q (d+1) : ℝ) by ring] at h
      exact h
    · intro x
      rw [he]
      exact scalarTransitionParityV5 β hβ (imageProfile D) (Q (d+1)) (Q d) ha _
        hT.continuous.measurable _ pT x

end SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
