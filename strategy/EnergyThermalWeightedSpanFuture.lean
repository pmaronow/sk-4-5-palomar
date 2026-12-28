module
public import EnergyThermalWeightedFuture
public import WeakClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 860000
set_option backward.isDefEq.respectTransparency false

theorem weightedRetainedFuture_le_of_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) {p : Level}
    {v A C B ε : ℝ} (hv : 0 < v) (hpv : v ≤ (p:ℝ)) (hA : 0 < A) (hC : 0 ≤ C)
    (hν : CutoffMassBound (freeMeasure D) v C) (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z)
    (hε : 0 ≤ ε) (hSpan : ∀ u : Level, p ≤ u →
      (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+ε))
    {H : Sample D → ℝ} (hHm : StronglyMeasurable[Path.past D p] (fun ω : Path.Point D => H ω))
    (hH : MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D))
    (hH₀ : ∀ᵐ ω ∂Path.law D, 0 ≤ H ω) (hB : 0 ≤ B)
    (hB₂ : (∫ ω : Path.Point D, (H ω)^2 ∂Path.law D) ≤ B^2) :
    weightedRetainedFuture D p H ≤
      (4*(thermalBeta D)^2)*(17280*B/(clockMass D.N D.β D.ρ*A^2))*(2*C/v)
      +4*(thermalBeta D)^2*ε*diagonalWeighted D p p H := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let β := thermalBeta D
  let J := diagonalWeighted D p p H
  let F := fun u : Level => diagonalWeighted D p u H
  let a := fun u : Level => coefficientSameFuture β (imageProfile D) (varianceMap D p) (varianceMap D u)
  let m := fun u : Level => (u:ℝ)-(p:ℝ)+ε
  have hβ := (thermalBeta_pos D clock).ne'
  have hφ := clock.2.2.2.2.1.monotone
  have hJ : 0 ≤ J := (diagonalWeighted_nonneg_le D hN ht (le_refl (a:=p)) hH hHm hH₀).1
  have hF (u : Level) (hu : p ≤ u) : 0 ≤ F u ∧ F u ≤ J := diagonalWeighted_nonneg_le D hN ht hu hH hHm hH₀
  have hM : Measurable F := diagonalWeighted_measurable D hN ht p (hHm.mono (Path.pastLe hN ht p)).measurable
  have ha : Measurable a := by
    have hT : Measurable (fun u : Level => (varianceMap D p,varianceMap D u)) := measurable_const.prodMk hφ.measurable
    have h := (coefficientSameFuture_joint_measurable β hβ (imageProfile D)).comp hT
    exact h
  have hm : Measurable m := (measurable_subtype_coe.sub measurable_const).add_const ε
  have hf : IntegrableOn (fun u => a u*F u) (Ioi p) ν := by
    refine integrableOn_tail_of_bound p _ (ha.mul hM) (3*J) fun u hu => ?_
    rw [abs_mul,abs_of_nonneg (hF u hu.le).1]
    exact mul_le_mul (coefficientSameFuture_abs_le β (imageProfile D) (hφ hu.le))
      (hF u hu.le).2 (hF u hu.le).1 (by norm_num)
  have hg : IntegrableOn (fun u => m u*F u) (Ioi p) ν := by
    refine integrableOn_tail_of_bound p _ (hm.mul hM) ((1+ε)*J) fun u hu => ?_
    have h₀ : 0 ≤ m u := add_nonneg (sub_nonneg.mpr hu.le) hε
    have h₁ : m u ≤ 1+ε := add_le_add ((sub_le_self _ p.property.1).trans u.property.2) le_rfl
    rw [abs_of_nonneg (mul_nonneg h₀ (hF u hu.le).1)]
    exact mul_le_mul h₁ (hF u hu.le).2 (hF u hu.le).1 (by positivity)
  have hComparison : weightedRetainedFuture D p H ≤ 4*β^2*(∫ u in Ioi p, m u*F u ∂ν) := by
    change (∫ u in Ioi p, a u*F u ∂ν) ≤ _
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf (hg.const_mul _) measurableSet_Ioi fun u hu => ?_
    have h := (coefficientSameFuture_le β hβ (imageProfile D) (hφ hu.le)).trans
      (mul_le_mul_of_nonneg_left (hSpan u hu.le) (sq_nonneg β))
    exact (mul_le_mul_of_nonneg_right h (hF u hu.le).1).trans_eq (by unfold m; ring)
  have _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have _ : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hG : (∫ ω : Path.Point D, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ (1:ℝ)^2 := by
    calc
      _ ≤ ∫ _ω : Path.Point D, (1:ℝ) ∂Path.law D :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity) (integrable_const _) (.of_forall fun ω => by
          rw [← one_pow (n:=4)]
          exact pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D p ω) 4)
      _ = _ := by simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,one_pow]
  have hb := diagonalWeighted_integral_le D hN ht ν p hv hpv hC hν hA hCDF hH hHm hH₀
    hB zero_le_one zero_le_one hε hB₂ hG m (fun u hu => by
      simp only [m,one_mul,abs_of_nonneg (add_nonneg (sub_nonneg.mpr hu.le) hε),le_refl])
  have hνp := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) hv hpv
  have hm₀ : 0 ≤ 17280*B/(clockMass D.N D.β D.ρ*A^2) := by
    have := clockMass_pos D ht
    positivity
  change |∫ u in Ioi p, m u*F u ∂ν| ≤ _ at hb
  simp only [mul_one,one_mul] at hb
  have hν₀ : ν.real univ ≤ 1 := by
    change (parisiFreeMeasure D.profile.val D.s univ).toReal ≤ 1
    rw [parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have hB' : ε*J*ν.real (Ioi p) ≤ ε*J :=
    mul_le_of_le_one_right (mul_nonneg hε hJ) ((measureReal_mono (subset_univ _)).trans hν₀)
  have hBound := (le_abs_self _).trans (hb.trans (add_le_add (mul_le_mul_of_nonneg_left hνp hm₀) hB'))
  exact (hComparison.trans (mul_le_mul_of_nonneg_left hBound (by positivity))).trans_eq (by unfold J β; ring)

end
end SKSharp.Energy
