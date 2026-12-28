module
public import UQIncrement
public import EnergyExteriorPrediction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000 in
theorem restarted_terminal_marginal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q b : Level} (hqb : q ≤ b) :
    ∀ᵐ ω ∂physicalLaw D, (momentBranchKernel D q b ω).map Prod.snd = Path.draw D q ω := by
  let P := Path.law D
  have hUnit (σ : Configuration D.N) : ∀ᵐ ω : Path.Point D ∂P,
      ((momentBranchKernel D q b ω).map Prod.snd).real {σ} = (Path.draw D q ω).real {σ} := by
    let A : Set (MomentBranch D) := Prod.snd ⁻¹' {σ}
    have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _)
    let f := ({σ} : Set (Configuration D.N)).indicator (fun _ => (1:ℝ))
    have h₁ := ((Path.forkEntrance D hN hρ q b hqb).2 A hA).2
    have h₂ := Path.draw_cond hN hρ q f
    have he : (fun ω : Path.Point D => A.indicator (fun _ => (1:ℝ)) (physicalBranchRecord D b ω)) =
      (fun ω : Path.Point D => f ω.2) := rfl
    change (fun ω : Path.Point D => (momentBranchKernel D q b ω).real A) =ᵐ[P]
      P[(fun ω : Path.Point D => A.indicator (fun _ => (1:ℝ)) (physicalBranchRecord D b ω))|Path.past D q] at h₁
    rw [he] at h₁
    filter_upwards [h₁,h₂] with ω h₁ h₂
    rw [measureReal_def,Measure.map_apply measurable_snd (measurableSet_singleton _)]
    change (momentBranchKernel D q b ω).real A = _
    rw [h₁,← h₂]
    exact integral_indicator_one (measurableSet_singleton _)
  have h : ∀ᵐ ω : Path.Point D ∂P, (momentBranchKernel D q b ω).map Prod.snd = Path.draw D q ω := by
    let _ : IsMarkovKernel (momentBranchKernel D q b) := (Path.forkEntrance D hN hρ q b hqb).1
    filter_upwards [ae_all_iff.mpr hUnit] with ω hω
    apply Measure.ext_of_singleton
    intro σ
    rw [← ENNReal.toReal_eq_toReal_iff' (by
      rw [Measure.map_apply measurable_snd (measurableSet_singleton _)]
      exact measure_ne_top _ _) (measure_ne_top _ _)]
    exact hω σ
  exact h

def terminalIncrement (D : Trial) (q p : Level) (z : Path.Branch D) : ℝ :=
  ⟪Path.x D p z.1-Path.x D q z.1,Path.unitSpin D z.2⟫_ℝ

theorem terminalIncrement_eq (D : Trial) (q p : Level) (z : Path.Branch D) :
    terminalIncrement D q p z = Path.partner D q z-Path.partner D p z := by
  unfold terminalIncrement Path.partner Path.residual
  rw [inner_sub_left,real_inner_comm _ (Path.x D p z.1),real_inner_comm _ (Path.x D q z.1)]
  simp only [inner_sub_right]
  ring

theorem terminalIncrement_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) :
    (∫ z, (terminalIncrement D q p z)^2 ∂Path.branchLaw D q) ≤ 4*physicalThermalSquare D q := by
  let P := Path.branchLaw D q
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hi (s : Level) : Integrable (fun z => (Path.partner D s z)^2) P := by
    apply Integrable.of_bound ((Energy.partner_measurable D s hN hρ).pow_const 2).aestronglyMeasurable 4
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D s z) 2).trans_eq (by norm_num)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hi q).const_mul 2).add ((hi p).const_mul 2)) ?_).trans ?_
  · exact .of_forall fun z => by
      change (terminalIncrement D q p z)^2 ≤ _
      rw [terminalIncrement_eq]
      change (Path.partner D q z-Path.partner D p z)^2 ≤ 2*(Path.partner D q z)^2+2*(Path.partner D p z)^2
      nlinarith [sq_nonneg (Path.partner D q z+Path.partner D p z)]
  · change (∫ z, 2*(Path.partner D q z)^2+2*(Path.partner D p z)^2 ∂P) ≤ _
    rw [integral_add ((hi q).const_mul 2) ((hi p).const_mul 2),integral_const_mul,integral_const_mul]
    linarith only [Energy.retainedExterior_prediction_sq D hN hρ hqp,
      Energy.retainedExterior_prediction_sq D hN hρ (le_rfl (a := q))]

end
end SKSharp.UpperFlank
