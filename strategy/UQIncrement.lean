module
public import UQProjSquare
public import EnergyBranchReceipt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 800000 in
theorem raw_mean_measurable (D : Trial) (p : Level) :
    Measurable (fun ω : Sample D => Path.x D p ω) := by
  change Measurable (fun ω : Sample D => Path.branchMean D p (physicalBranchRecord D p ω))
  exact (Path.branchMean_measurable D p).comp (Energy.physicalBranchRecord_measurable D p)

set_option maxHeartbeats 1050000 in
theorem raw_mean_increment_second (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) :
    (∫ ω : Sample D, ‖Path.x D p ω-Path.x D q ω‖^2 ∂physicalLaw D) =
      expectedSelfOverlap D p-expectedSelfOverlap D q := by
  let P := Path.law D
  let X := Path.x D p
  let Y := Path.x D q
  let F := fun ω => ⟪Y ω,X ω⟫_ℝ
  let Q (r : Level) := fun ω : Path.Point D => ‖Path.x D r ω‖^2
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hQ (r : Level) : Integrable (Q r) P := by
    apply Integrable.of_bound ((Path.xMeas hN hρ r).norm.pow_const 2).aestronglyMeasurable 1
    exact .of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_one₀ (norm_nonneg _) (Path.meanNorm D r ω))
  have hF : Integrable F P := by
    apply Integrable.of_bound ((Path.xMeas hN hρ q).inner (Path.xMeas hN hρ p)).aestronglyMeasurable 1
    refine .of_forall fun ω => (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (Path.meanNorm D q ω) (Path.meanNorm D p ω)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨G,_,hM⟩ := Path.martingale (D := D) hN hρ
  have hCond := condExp_bilin_of_stronglyMeasurable_left (m := G q) (μ := P) (innerSL ℝ)
    (hM.stronglyMeasurable q) hF (hM.integrable p)
  have hCross : (∫ ω, F ω ∂P) = expectedSelfOverlap D q := by
    rw [← integral_condExp (m := G q) (G.le q),← Thermal.meanSize_eq_native]
    apply integral_congr_ae
    filter_upwards [hCond,hM.condExp_ae_eq hqp] with ω hC hE
    change P[F|G q] ω = ⟪Y ω,P[X|G q] ω⟫_ℝ at hC
    rw [hC,hE,real_inner_self_eq_norm_sq]
  have hExpr :
      (fun ω : Path.Point D => ‖X ω-Y ω‖^2) = fun ω => Q p ω+Q q ω-2*F ω := by
    funext ω
    change ‖X ω-Y ω‖^2 = ‖X ω‖^2+‖Y ω‖^2-2*⟪Y ω,X ω⟫_ℝ
    rw [norm_sub_sq_real,real_inner_comm]
    ring
  have hC : (∫ ω : Path.Point D, ‖X ω-Y ω‖^2 ∂P) =
      (∫ ω : Sample D, ‖Path.x D p ω-Path.x D q ω‖^2 ∂physicalLaw D) :=
    Thermal.integralCompletion (physicalLaw D)
      (((raw_mean_measurable D p).sub (raw_mean_measurable D q)).norm.pow_const 2)
  refine hC.symm.trans ?_
  rw [hExpr]
  change (∫ ω, (Q p + Q q) ω-2*F ω ∂P) = _
  rw [integral_sub ((hQ p).add (hQ q)) (hF.const_mul 2)]
  change (∫ ω, Q p ω+Q q ω ∂P)-(∫ ω, 2*F ω ∂P) = _
  rw [integral_add (hQ p) (hQ q),integral_const_mul,hCross]
  change Thermal.meanSize D p+Thermal.meanSize D q-2*expectedSelfOverlap D q = _
  rw [Thermal.meanSize_eq_native,Thermal.meanSize_eq_native]
  ring

theorem continuing_arm_exterior_cutoff_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H) :
    (∫ ω, ∫ z, ⟪Path.x D p ω-Path.x D q ω,Path.branchResidual D b z⟫_ℝ^2
      ∂momentBranchKernel D q b ω ∂physicalLaw D)
      ≤ (4320*H)/(clockMass D.N D.β D.ρ*v^2*u) := by
  let W (ω : Sample D) := Path.x D p ω-Path.x D q ω
  have hWm : Measurable W := (raw_mean_measurable D p).sub (raw_mean_measurable D q)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hI : Integrable (fun ω => ‖W ω‖^2) (physicalLaw D) := by
    apply Integrable.of_bound (hWm.norm.pow_const 2).aestronglyMeasurable 4
    refine .of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hNorm : ‖W ω‖ ≤ 2 := (norm_sub_le _ _).trans
      ((add_le_add (Path.meanNorm D p ω) (Path.meanNorm D q ω)).trans_eq (by norm_num))
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (by norm_num)
  exact independent_exterior_cutoff_price D hN hρ hqb hu hv hSince hCDF W hI
    ((raw_mean_increment_second D hN hρ hqp).trans_le hWidth)

end
end SKSharp.UpperFlank
