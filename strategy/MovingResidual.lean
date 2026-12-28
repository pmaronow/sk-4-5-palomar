module
public import MovingPrimitive
public import MovingSecond

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν] {a b : ℝ}

def longitudinal (D : Trial) (z : Level) := Thermal.residualVariance D z z

lemma xi_meas (hN : 2 ≤ D.N) (ht : 0 < D.ρ) : Measurable (Function.uncurry (xi D)) :=
  measurable_uncurry_of_continuous_of_measurable (xi_cont D hN ht)
    (fun z => Thermal.directionMeasurable hN ht z z)

lemma xi_joint (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    MemLp (Function.uncurry (xi D)) ⊤ (ν.prod (law D)) :=
  joint_bound (χ := ν) measurable_id (xi_meas hN ht) (xi_bound D)

lemma xi_sq_int (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Integrable (Function.uncurry (fun z ω => xi D z ω^2)) (ν.prod (law D)) :=
  (MomentBound.finitePow (xi_joint hN ht) 2).integrable le_top

lemma long_int (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Integrable (longitudinal D) ν :=
  (xi_sq_int hN ht).integral_prod_left

lemma xi_square (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hν : ν ≤ freeMeasure D) :
    (∫ ω, (∫ z, xi D z ω ∂ν)^2 ∂law D) ≤ ∫ z, longitudinal D z ∂ν := by
  have h := xi_sq_int (ν := ν) hN ht
  change _ ≤ ∫ z, ∫ ω, xi D z ω^2 ∂law D ∂ν
  rw [integral_integral_swap h]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) h.integral_prod_right ?_
  filter_upwards [h.prod_left_ae,((xi_joint (ν := ν) hN ht).integrable le_top).prod_left_ae]
    with ω hi hf
  have hi' : Integrable (fun z => |xi D z ω|^2) ν := by simpa only [sq_abs,Function.uncurry] using hi
  have hh := MomentBound.jensen (subprob hν) (show Integrable (fun z => xi D z ω) ν from hf)
    hi' (by norm_num)
  simpa only [sq_abs] using hh

def fluctuation (D : Trial) (z : Level) (ω : Point D) :=
  centeredSelf D z (show Sample D from ω)

lemma fluctuation_eq (D : Trial) (z : Level) (ω : Point D) :
    fluctuation D z ω = Y D z ω - 2 * xi D z ω := by
  rw [Y_eq,spinScore_centered,add_sub_cancel_right]
  rfl

lemma fluctuation_meas (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (Function.uncurry (fluctuation D)) :=
  measurable_uncurry_of_continuous_of_measurable (centeredSelf_cont D hN ht) fun z => by
    simp_rw [show fluctuation D z = fun ω => ‖x D z ω‖^2 - expectedSelfOverlap D z by
      ext ω; rw [fluctuation,centeredSelf,selfOverlap_eq_normSq]]
    exact ((xMeas hN ht z).norm.pow_const 2).sub measurable_const

theorem fluctuation_square (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hν : ν ≤ freeMeasure D) :
    (∫ ω, (∫ z, fluctuation D z ω ∂ν)^2 ∂law D) ≤
      16 * (∫ z, meanEnergy D z ∂ν) + 8 * (∫ z, longitudinal D z ∂ν) := by
  have hy := joint_bound (χ := ν) measurable_id (Y_meas D) (Y_bound D)
  have hx := xi_joint (ν := ν) hN ht
  have iY : Integrable (fun ω => (∫ z, Y D z ω ∂ν)^2) (law D) :=
    (Power.boundedPow (Delay.average_bounded hy) 2).integrable le_top
  have iX : Integrable (fun ω => (∫ z, xi D z ω ∂ν)^2) (law D) :=
    (Power.boundedPow (Delay.average_bounded hx) 2).integrable le_top
  have h₁ := add_le_add
    (mul_le_mul_of_nonneg_left (signed_square hN ht hν) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (xi_square hN ht hν) (by norm_num : (0:ℝ) ≤ 8))
  rw [← mul_assoc,show (2:ℝ)*8=16 by norm_num] at h₁
  refine le_trans ?_ h₁
  rw [← integral_const_mul,← integral_const_mul,← integral_add (iY.const_mul 2) (iX.const_mul 8)]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((iY.const_mul 2).add (iX.const_mul 8)) ?_
  filter_upwards [(hy.integrable le_top).prod_left_ae,(hx.integrable le_top).prod_left_ae]
    with ω hY hX
  change Integrable (fun z => Y D z ω) ν at hY
  change Integrable (fun z => xi D z ω) ν at hX
  simp_rw [fluctuation_eq]
  rw [integral_sub hY (hX.const_mul 2),integral_const_mul]
  linarith only [sq_nonneg ((∫ z, Y D z ω ∂ν)+2*(∫ z, xi D z ω ∂ν))]

end
end SKSharp.Moving
