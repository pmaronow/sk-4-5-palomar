module
public import EnergyArmIntegral
public import EnergyBranchPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false

def averageSecondLeaf (D : Trial) (r : Level) (H : MomentBranch D × Configuration D.N → ℝ)
    (z : MomentBranch D) : ℝ := ∫ σ, H (z,σ) ∂branchSecondKernel D r z

theorem averageSecondLeaf_measurable (D : Trial) (r : Level) {H : MomentBranch D × Configuration D.N → ℝ}
    (hH : Measurable H) : Measurable (averageSecondLeaf D r H) :=
  (hH.stronglyMeasurable.integral_kernel_prod_right' (κ:=branchSecondKernel D r)).measurable

theorem averageSecondLeaf_bound (D : Trial) (r : Level) {H : MomentBranch D × Configuration D.N → ℝ}
    {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L) (z : MomentBranch D) : ‖averageSecondLeaf D r H z‖ ≤ L := by
  simpa only [averageSecondLeaf,probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=branchSecondKernel D r z) (.of_forall fun σ => hL (z,σ)))

theorem averageSecondLeaf_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r : Level} (htr : t ≤ r) {H : MomentBranch D × Configuration D.N → ℝ}
    (hH : Measurable H) {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L) (ω : Sample D) :
    (∫ z, (averageSecondLeaf D r H z)^2 ∂momentBranchKernel D t r ω) ≤
      ∫ z, (H z)^2 ∂branchPairLaw D t r ω := by
  have hHb (z : MomentBranch D × Configuration D.N) : ‖(H z)^2‖ ≤ L^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL z) _
  have hSq (z : MomentBranch D) : (averageSecondLeaf D r H z)^2 ≤ ∫ σ, (H (z,σ))^2 ∂branchSecondKernel D r z := by
    have h := MomentBound.jensen (χ:=branchSecondKernel D r z) (F:=fun σ => H (z,σ)) (p:=2)
      (by simp) Integrable.of_finite Integrable.of_finite (by norm_num)
    simpa only [averageSecondLeaf,sq_abs] using h
  have : IsMarkovKernel (momentBranchKernel D t r) := (Path.forkEntrance D hN hρ t r htr).1
  have : IsProbabilityMeasure (branchPairLaw D t r ω) := branchPairLaw_probability D hN hρ htr ω
  have hI : Integrable (fun z => (H z)^2) (branchPairLaw D t r ω) :=
    Integrable.of_bound (hH.pow_const 2).aestronglyMeasurable (L^2) (.of_forall hHb)
  rw [show (∫ z, (H z)^2 ∂branchPairLaw D t r ω) =
      ∫ z, ∫ σ, (H (z,σ))^2 ∂branchSecondKernel D r z ∂momentBranchKernel D t r ω from Measure.integral_compProd hI]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hI.integral_compProd (.of_forall hSq)

def pairExterior (D : Trial) (t r : Level) (H : MomentBranch D × Configuration D.N → ℝ)
    (ω : Path.Point D) : Field D.N :=
  ∫ z, H z • (Path.branchSpin D z.1 - Path.x D t ω) ∂branchPairLaw D t r ω

theorem pairExterior_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r : Level} (htr : t ≤ r) {H : MomentBranch D × Configuration D.N → ℝ}
    (hH : Measurable H) {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L) (ω : Path.Point D) :
    pairExterior D t r H ω = branchExterior D t r (averageSecondLeaf D r H) ω := by
  have : IsMarkovKernel (momentBranchKernel D t r) := (Path.forkEntrance D hN hρ t r htr).1
  have : IsProbabilityMeasure (branchPairLaw D t r ω) := branchPairLaw_probability D hN hρ htr ω
  have hI : Integrable (fun z => H z • (Path.branchSpin D z.1 - Path.x D t ω)) (branchPairLaw D t r ω) := by
    refine Integrable.of_bound (hH.smul (((Path.branchSpin_measurable D).comp measurable_fst).sub measurable_const)).aestronglyMeasurable
      (L*2) (.of_forall fun z => ?_)
    rw [norm_smul]
    refine mul_le_mul (hL _) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg (H z)).trans (hL z))
    rw [Path.branchSpin_norm]
    linarith only [Path.meanNorm D t ω]
  calc
    _ = ∫ z, ∫ σ, H (z,σ) • (Path.branchSpin D z - Path.x D t ω)
      ∂branchSecondKernel D r z ∂momentBranchKernel D t r (show Sample D from ω) := Measure.integral_compProd hI
    _ = _ := integral_congr_ae (.of_forall fun z => integral_smul_const _ _)

theorem pairExterior_sq_norm_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r : Level} (htr : t ≤ r) {H : MomentBranch D × Configuration D.N → ℝ}
    (hH : Measurable H) {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L) :
    ∀ᵐ ω ∂Path.law D, ‖pairExterior D t r H ω‖^2 ≤ ‖covarianceOperator D t ω‖ *
      ∫ z, (H z)^2 ∂branchPairLaw D t r ω := by
  filter_upwards [branchExterior_sq_norm_le D hN hρ htr (averageSecondLeaf_measurable D r hH)
    (averageSecondLeaf_bound D r hL)] with ω hω
  rw [pairExterior_eq D hN hρ htr hH hL]
  exact hω.trans (mul_le_mul_of_nonneg_left (averageSecondLeaf_sq_le D hN hρ htr hH hL ω) (norm_nonneg _))

theorem weightedPairArm_contraction (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r p : Level} (htr : t ≤ r) (w : ℝ) (j : ℕ)
    (A : Path.Point D → RealMatrix D.N) (W : Path.Point D → ℝ)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω - A ω).PosSemidef) :
    ∀ᵐ ω ∂Path.law D,
      |W ω * ⟪Path.x D p ω,matrixOp (A ω) (pairExterior D t r (branchPairWeight D r w j) ω)⟫_ℝ| ≤
      Real.sqrt (Path.covarianceForm D p (Path.x D p ω) ω) *
      Real.sqrt (((V D t ω+V D p ω)/2)*W ω^2 * (Path.law D)[Path.sidePair D r w (2*j)|Path.past D t] ω) := by
  let H := branchPairWeight D r w j
  have hH := branchPairWeight_measurable D r w j
  have hL := branchPairWeight_bound D r w j
  have h := sideArm_contraction D hN hρ htr (averageSecondLeaf_measurable D r hH) (averageSecondLeaf_bound D r hL) A W hA
  filter_upwards [h,branchPair_square_condExp D hN hρ htr w j] with ω hω he
  rw [pairExterior_eq D hN hρ htr hH hL]
  refine hω.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  rw [← he]
  exact mul_le_mul_of_nonneg_left (averageSecondLeaf_sq_le D hN hρ htr hH hL ω)
    (mul_nonneg (div_nonneg (add_nonneg (V_nonneg D t ω) (V_nonneg D p ω)) (by norm_num)) (sq_nonneg _))

end
end SKSharp.Energy
