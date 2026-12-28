module
public import EnergyDrawThermalLaw
public import MovingResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem drawUnitSpin_eq_x (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    (fun ω => ∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) =ᵐ[Path.law D] Path.x D p := by
  filter_upwards [drawSpin_first D hρ p] with ω hw
  apply PiLp.ext
  intro i
  have hc := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin D.N) i).integral_comp_comm
    (μ:=Path.draw D p ω) (φ:=Path.unitSpin D) Integrable.of_finite
  change ((∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) : Field D.N) i = _
  change (∫ σ, (Path.unitSpin D σ) i ∂Path.draw D p ω) =
    ((∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) : Field D.N) i at hc
  rw [← hc]
  change (∫ σ, (Real.sqrt (D.N:ℝ))⁻¹*Paper.spinSign (σ i) ∂Path.draw D p ω) =
    (Real.sqrt (D.N:ℝ))⁻¹*spinMean D p ω.1 i
  rw [integral_const_mul,hw i]

theorem read_centeredLeaf (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    Path.read D p (centeredLeaf D p) =ᵐ[Path.law D] Path.xi D p := by
  filter_upwards [drawUnitSpin_eq_x D hρ p] with ω hw
  unfold Path.read
  change (∫ σ, QuantitativePaper.overlap D.N ω.2 σ - selfOverlap D p ω ∂Path.draw D p ω) = _
  rw [integral_sub Integrable.of_finite (integrable_const _),integral_const,probReal_univ,one_smul]
  have he := (innerSL ℝ (Path.unitSpin D ω.2)).integral_comp_comm (μ:=Path.draw D p ω)
    (φ:=Path.unitSpin D) Integrable.of_finite
  change (∫ σ, ⟪Path.unitSpin D ω.2,Path.unitSpin D σ⟫_ℝ ∂Path.draw D p ω) =
    ⟪Path.unitSpin D ω.2,∫ σ, Path.unitSpin D σ ∂Path.draw D p ω⟫_ℝ at he
  simp_rw [Path.spin_overlap D] at he
  rw [he,hw,Path.selfOverlap_eq_normSq]
  change ⟪Path.spin D ω,Path.x D p ω⟫_ℝ - ‖Path.x D p ω‖^2 =
    ⟪Path.x D p ω,Path.spin D ω-Path.x D p ω⟫_ℝ
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm]

theorem xi_condExp_zero (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    (Path.law D)[Path.xi D p|Path.past D p] =ᵐ[Path.law D] 0 := by
  have h := Thermal.directionProjection hN hρ (le_rfl (a:=p))
  filter_upwards [h] with ω hω
  change Path.xi D p ω - (Path.law D)[Path.xi D p|Path.past D p] ω = Path.xi D p ω at hω
  exact sub_eq_self.mp hω

theorem X_sub_Xat_eq_partner (D : Trial) (q p : Level) (z : Path.Branch D) :
    Path.X D q z - Path.Xat D q p z = Path.partner D p z := by
  unfold Path.X Path.Xat Path.partner Path.residual
  rw [← Path.spin_overlap D,inner_sub_right]
  rw [show ⟪Path.unitSpin D z.1.2,Path.unitSpin D z.2⟫_ℝ =
    ⟪Path.unitSpin D z.2,Path.unitSpin D z.1.2⟫_ℝ from real_inner_comm _ _]
  change ⟪Path.unitSpin D z.2,Path.spin D z.1⟫_ℝ - expectedSelfOverlap D q -
    (⟪Path.unitSpin D z.2,Path.x D p z.1⟫_ℝ - expectedSelfOverlap D q) =
    ⟪Path.unitSpin D z.2,Path.spin D z.1⟫_ℝ - ⟪Path.unitSpin D z.2,Path.x D p z.1⟫_ℝ
  ring

theorem read_X_eq_B_add_xi (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    Path.read D p (Path.X D p) =ᵐ[Path.law D] fun ω => Moving.fluctuation D p ω + Path.xi D p ω := by
  filter_upwards [read_centeredLeaf D hρ p] with ω hw
  let B := Moving.fluctuation D p ω
  have h (σ : Configuration D.N) : Path.X D p (ω,σ) = B + centeredLeaf D p (ω,σ) := by
    unfold B Moving.fluctuation centeredSelf centeredLeaf Path.X
    ring
  unfold Path.read at hw ⊢
  simp_rw [h]
  rw [integral_add (integrable_const _) Integrable.of_finite,integral_const,probReal_univ,one_smul,hw]

theorem read_X_eq_Y_sub_xi (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    Path.read D p (Path.X D p) =ᵐ[Path.law D] fun ω => Path.Y D p ω - Path.xi D p ω := by
  filter_upwards [read_X_eq_B_add_xi D hρ p] with ω hw
  rw [hw,Moving.fluctuation_eq]
  ring

end
end SKSharp.Energy
