module
public import EnergyPairArm
public import EnergyThermalWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def pairArmTrace (D : Trial) (t r p : Level) (w : ℝ) (j : ℕ)
    (W : Path.Point D → ℝ) (ω : Path.Point D) : ℝ :=
  ((V D t ω+V D p ω)/2)*W ω^2*(Path.law D)[Path.sidePair D r w (2*j)|Path.past D t] ω

theorem pairArmTrace_bounded (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (t r p : Level) (w : ℝ) (j : ℕ) (W : Path.Point D → ℝ) (hW : MemLp W ⊤ (Path.law D)) :
    MemLp (pairArmTrace D t r p w j W) ⊤ (Path.law D) := by
  let F := fun z : Level × Path.Point D => Path.sidePair D z.1 w (2*j) z.2
  let T := fun ω : Path.Point D => (r,ω)
  have hF : Measurable F := Path.sidePair_meas D w (2*j)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hS : MemLp (Path.sidePair D r w (2*j)) ⊤ (Path.law D) := by
    have h : Measurable (F ∘ T) := hF.comp hT
    refine MemLp.of_bound h.aestronglyMeasurable ((2/|w|)^(2*j)) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Path.sidePair_nonneg D r w (2*j) ω)]
    exact Path.sidePair_bound D r w (2*j) ω
  have hV : MemLp (fun ω => (V D t ω+V D p ω)/2) ⊤ (Path.law D) := by
    simpa only [Pi.add_apply,div_eq_mul_inv,mul_comm] using
      ((V_memLp_top D hN hρ t).add (V_memLp_top D hN hρ p)).const_mul (2:ℝ)⁻¹
  have hU : MemLp (fun ω => ((V D t ω+V D p ω)/2)*W ω^2) ⊤ (Path.law D) :=
    hV.fun_mul (Power.boundedPow hW 2)
  have hC : MemLp ((Path.law D)[Path.sidePair D r w (2*j)|Path.past D t]) ⊤ (Path.law D) := hS.condExp le_top
  exact hU.fun_mul hC

theorem pairArmTrace_nonneg (D : Trial) (t r p : Level) (w : ℝ) (j : ℕ) (W : Path.Point D → ℝ) :
    0 ≤ᵐ[Path.law D] pairArmTrace D t r p w j W := by
  have hS := condExp_nonneg (m:=Path.past D t) (μ:=Path.law D)
    (show 0 ≤ᵐ[Path.law D] Path.sidePair D r w (2*j) from .of_forall (Path.sidePair_nonneg D r w (2*j)))
  filter_upwards [hS] with ω hω
  exact mul_nonneg (mul_nonneg (div_nonneg (add_nonneg (V_nonneg D t ω) (V_nonneg D p ω)) (by norm_num))
    (sq_nonneg _)) hω

theorem weightedPairArm_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t r p : T → Level) (htr : ∀ᵐ z ∂χ, t z ≤ r z)
    (w : ℝ) (j : ℕ) (A : T → Path.Point D → RealMatrix D.N) (W : T → Path.Point D → ℝ)
    (hA : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (A z ω).PosSemidef ∧ (covarianceMatrix D (p z) ω - A z ω).PosSemidef)
    (hW : ∀ᵐ z ∂χ, MemLp (W z) ⊤ (Path.law D)) {J V₀ : ℝ}
    (hJ : Moving.Majorant χ (fun z => SKUpper.longitudinal D (p z)) J)
    (hV : Moving.Majorant χ (fun z => ∫ ω, pairArmTrace D (t z) (r z) (p z) w j (W z) ω ∂Path.law D) V₀) :
    Moving.Majorant χ (fun z => |∫ ω, W z ω * ⟪Path.x D (p z) ω,
      matrixOp (A z ω) (pairExterior D (t z) (r z) (branchPairWeight D (r z) w j) ω)⟫_ℝ ∂Path.law D|)
      (Real.sqrt J*Real.sqrt V₀) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  refine (sqrtProduct_majorant hJ hV).mono ?_
  filter_upwards [htr,hA,hW] with z hz ha hw
  obtain ⟨hInt,hJ₀,hEq⟩ := covarianceForm_longitudinal D hN hρ (p z)
  have hPair := pairArmTrace_bounded D hN hρ (t z) (r z) (p z) w j (W z) hw
  have hB := integral_abs_le_sqrt_mul hInt (hPair.integrable le_top) hJ₀
    (pairArmTrace_nonneg D (t z) (r z) (p z) w j (W z))
    (weightedPairArm_contraction D hN hρ hz w j (A z) (W z) ha)
  rw [hEq] at hB
  exact abs_integral_le_integral_abs.trans hB

end
end SKSharp.Energy
