module
public import EnergyMixedEarlier

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false

theorem earlierChildPayoff_bound_of_prediction (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) {F : Path.Branch D → ℝ} (hF : Measurable F)
    (hFp : ∀ σ, Measurable[Path.past D p] (fun ω => F (ω,σ))) {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ z, ‖F z‖ ≤ L) {R : ℝ}
    (hR : (∫ z, (Path.partner D p z)^2 ∂Path.branchLaw D q) ≤ R) :
    |earlierChildPayoff D q p F| ≤ L*Real.sqrt (SKUpper.longitudinal D p)*Real.sqrt R := by
  let P := Path.law D
  let Q := Path.branchLaw D q
  let x := Path.xi D p
  let X := fun z : Path.Branch D => (x z.1)^2
  let Y := fun z : Path.Branch D => (Path.partner D p z)^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have : IsProbabilityMeasure Q := by unfold Q Path.branchLaw; infer_instance
  have hXm : Measurable X := ((Thermal.directionMeasurable hN hρ p p).comp measurable_fst).pow_const 2
  have hX : Integrable X Q := by
    refine Integrable.of_bound hXm.aestronglyMeasurable 4 (.of_forall fun z => ?_)
    rw [show X z = (x z.1)^2 from rfl,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Thermal.directionBound D p p z.1) 2).trans_eq (by norm_num)
  have hY : Integrable Y Q := by
    refine Integrable.of_bound ((partner_measurable D p hN hρ).pow_const 2).aestronglyMeasurable 4 (.of_forall fun z => ?_)
    rw [show Y z = (Path.partner D p z)^2 from rfl,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (partner_abs_le D p z) 2).trans_eq (by norm_num)
  have hI : (∫ z, X z ∂Q) = SKUpper.longitudinal D p := by
    rw [Measure.integral_compProd hX]
    simp only [X,integral_const,probReal_univ,one_smul]
    exact Thermal.longitudinal_eq_native D p
  rw [earlierChildPayoff_eq D hN hρ hqp hF hFp hL]
  refine abs_integral_le_integral_abs.trans ?_
  have hB := integral_abs_le_sqrt_mul (f:=fun z => F z*Path.partner D p z*x z.1)
    (hX.const_mul (L^2)) hY (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun z => ?_)
  swap
  · change |F z*Path.partner D p z*x z.1| ≤ Real.sqrt (L^2*(x z.1)^2)*Real.sqrt ((Path.partner D p z)^2)
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL₀,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_mul,abs_mul]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hL z) (abs_nonneg _)) (abs_nonneg _))).trans_eq (by ring)
  rw [integral_const_mul,hI,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL₀] at hB
  exact hB.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) (mul_nonneg hL₀ (Real.sqrt_nonneg _)))

theorem earlierChildPayoff_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q < p) {F : Path.Branch D → ℝ} (hF : Measurable F)
    (hFp : ∀ σ, Measurable[Path.past D p] (fun ω => F (ω,σ))) {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ z, ‖F z‖ ≤ L) :
    |earlierChildPayoff D q p F| ≤ L*Real.sqrt (SKUpper.longitudinal D p)*
      Real.sqrt (min (physicalThermalSquare D q) (8640/elapsedClock D q p)) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have : IsProbabilityMeasure (Path.branchLaw D q) := by unfold Path.branchLaw; infer_instance
  refine earlierChildPayoff_bound_of_prediction D hN hρ hqp.le hF hFp hL₀ hL (le_min
    (retainedExterior_prediction_sq D hN hρ hqp.le) ?_)
  have h := ((Path.partnerMoment hN hρ hqp (k:=2) (by norm_num)).lower (p:=2) (by norm_num)).bound
  have hC : 0 ≤ 8640 / elapsedClock D q p := by positivity [Path.positive hρ hqp]
  simpa only [sq_abs,Path.riskRadius,Nat.cast_ofNat,show (4320:ℝ)*2=8640 by norm_num,Real.sq_sqrt hC] using h

end
end SKSharp.Energy
