module
public import EnergyBranchReceipt
public import EnergyArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def branchExterior (D : Trial) (q r : Level) (H : MomentBranch D → ℝ) (ω : Path.Point D) : Field D.N :=
  ∫ z, H z • (Path.branchSpin D z - Path.x D q ω) ∂momentBranchKernel D q r ω

theorem branchExterior_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q r : Level} (hqr : q ≤ r)
    {H : MomentBranch D → ℝ} (hH : Measurable H) {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L) :
    branchExterior D q r H =ᵐ[Path.law D] exteriorVector D q (fun ω => H (physicalBranchRecord D r ω)) := by
  let P := Path.law D
  let O := fun ω : Path.Point D => H (physicalBranchRecord D r ω)
  let F := fun z : MomentBranch D => H z • Path.branchSpin D z
  let X := Path.x D q
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have : IsMarkovKernel (momentBranchKernel D q r) := (Path.forkEntrance D hN hρ q r hqr).1
  have hFm : Measurable F := hH.smul (Path.branchSpin_measurable D)
  have hFb (z : MomentBranch D) : ‖F z‖ ≤ L := by
    unfold F
    rw [norm_smul,Path.branchSpin_norm,mul_one]
    exact hL z
  have hO : Measurable O := hH.comp ((physicalBranchRecord_measurable D r).comp (Path.measurable_sample D))
  have hXi := x_past D hN hρ q
  have hX : Measurable X := hXi.mono (Path.pastLe hN hρ q) le_rfl
  have hOi : Integrable O P := Integrable.of_bound hO.aestronglyMeasurable L (.of_forall fun z => hL _)
  have hXO : Integrable (fun z => O z • X z) P := by
    refine hOi.norm.mono' (hO.smul hX).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (Path.meanNorm D q z) (norm_nonneg _)).trans_eq (mul_one _)
  have hFO : Integrable (fun z : Path.Point D => F (physicalBranchRecord D r z)) P :=
    Integrable.of_bound (hFm.comp ((physicalBranchRecord_measurable D r).comp (Path.measurable_sample D))).aestronglyMeasurable
      L (.of_forall fun z => hFb _)
  have hE := branchIntegral_eq_condExp D hN hρ hqr hFm.stronglyMeasurable hFb
  have hHk := branchIntegral_eq_condExp D hN hρ hqr hH.stronglyMeasurable hL
  have hP := condExp_bilin_of_stronglyMeasurable_right (μ:=P) (m:=Path.past D q)
    (ContinuousLinearMap.lsmul ℝ ℝ (E:=Field D.N)) hXi.stronglyMeasurable hXO hOi
  have hS := condExp_sub hFO hXO (Path.past D q)
  filter_upwards [hE,hHk,hP,hS] with ω he hh hp hs
  have hD (z : MomentBranch D) : H z • (Path.branchSpin D z - X ω) = F z - H z • X ω := smul_sub _ _ _
  have hFint : Integrable F (momentBranchKernel D q r ω) :=
    Integrable.of_bound hFm.aestronglyMeasurable L (.of_forall hFb)
  have hHint : Integrable H (momentBranchKernel D q r ω) :=
    Integrable.of_bound hH.aestronglyMeasurable L (.of_forall hL)
  have hInt := hHint.smul_const (X ω)
  have hJ : branchExterior D q r H ω =
      ∫ z, F z - H z • X ω ∂momentBranchKernel D q r (show Sample D from ω) :=
    integral_congr_ae (.of_forall hD)
  have hC : branchExterior D q r H ω = P[(fun z => F (physicalBranchRecord D r z))|Path.past D q] ω -
      P[O|Path.past D q] ω • X ω := by
    rw [hJ,integral_sub hFint hInt,integral_smul_const,he,hh]
  have hXr : (fun z => O z • Path.residual D q z) =
      (fun z : Path.Point D => F (physicalBranchRecord D r z)) - (fun z => O z • X z) :=
    funext fun z => smul_sub _ _ _
  change P[(fun z => O z • X z)|Path.past D q] ω = P[O|Path.past D q] ω • X ω at hp
  change branchExterior D q r H ω = P[(fun z => O z • Path.residual D q z)|Path.past D q] ω
  rw [hXr,hs,Pi.sub_apply,hp]
  exact hC

theorem branchExterior_sq_norm_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q r : Level} (hqr : q ≤ r)
    {H : MomentBranch D → ℝ} (hH : Measurable H) {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L) :
    ∀ᵐ ω ∂Path.law D, ‖branchExterior D q r H ω‖^2 ≤
      ‖covarianceOperator D q ω‖ * ∫ z, (H z)^2 ∂momentBranchKernel D q r ω := by
  have hΦ : Measurable (fun ω : Path.Point D => H (physicalBranchRecord D r ω)) :=
    hH.comp ((physicalBranchRecord_measurable D r).comp (Path.measurable_sample D))
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hO : MemLp (fun ω : Path.Point D => H (physicalBranchRecord D r ω)) 2 (Path.law D) :=
    MemLp.of_bound hΦ.aestronglyMeasurable L (.of_forall fun z => hL _)
  have hS := branchIntegral_eq_condExp D hN hρ hqr (f:=fun z => (H z)^2)
    (hH.pow_const 2).stronglyMeasurable (L:=L^2) (fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL z) 2)
  filter_upwards [exteriorVector_sq_norm_le D hN hρ q hO,branchExterior_eq D hN hρ hqr hH hL,hS]
    with ω ho he hs
  change _ = (Path.law D)[(fun z => (H (physicalBranchRecord D r z))^2)|Path.past D q] ω at hs
  rw [he,hs]
  exact ho

end
end SKSharp.Energy
