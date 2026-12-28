module
public import EnergyThermalRankResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Heat
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem thermalCutoffMeasure_mass_le (D : Trial) {v : ℝ} (hv : 0 < v) :
    (thermalCutoffMeasure D v).real univ ≤ 1/v^2 := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hmass : (∫ _ : Level, (1:ℝ) ∂thermalCutoffMeasure D v) = (thermalCutoffMeasure D v).real univ := by
    rw [integral_const,smul_eq_mul,mul_one]
  rw [← hmass]
  have h := cutoffMeasure_bound D hv
    (f:=fun _ : Level => (1:ℝ)) (integrable_const _).integrableOn
    (.of_forall fun _ => zero_le_one) (B:=1) ?_
  · exact h
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono (subset_univ _)).trans (freeReal_mass D le_rfl)

theorem thermal_rankPaid_le (D : Trial) {v M β₀ : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1)
    (hM : 0 < M) (hMN : M ≤ (D.N:ℝ)*v) (hNv : (D.N:ℝ)⁻¹ ≤ v)
    (hα : incidentVariance D ∈ Icc 0 (β₀^2))
    {c : Level → ℝ} (hFour : rankFourthIntegral D c ≤ v^3/M) :
    integratedRankPaid D c ((thermalCutoffMeasure D v).real univ) ((v^3/M)/v^2) ≤
      (20480000*152*(2*β₀^8))*(v/M) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let m := (thermalCutoffMeasure D v).real univ
  let B := v^3/M
  let R := restMultiplier D 0
  let n := (D.N:ℝ)
  have hm : 0 ≤ m := measureReal_nonneg
  have hm' : m ≤ 1/v^2 := thermalCutoffMeasure_mass_le D hv
  have hn : 0 < n := Nat.cast_pos.mpr D.positiveSize
  have hvS : 0 < v^2 := sq_pos_of_pos hv
  have hMass : 0 ≤ ν.real univ := measureReal_nonneg
  have hMass' : ν.real univ ≤ 1 := freeReal_mass D le_rfl
  have hR : 0 ≤ R := by unfold R restMultiplier; positivity
  have hR' : R ≤ 2*β₀^8 := by
    have h := pow_le_pow_left₀ hα.1 hα.2 4
    unfold R restMultiplier
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  have hCharge : chargeRestOffset D ≤ 16*B := by
    have hN₀ : 0 ≤ n⁻¹ := inv_nonneg.mpr hn.le
    have hN₁ : (n⁻¹)^3 ≤ v^3 := pow_le_pow_left₀ hN₀ hNv 3
    have hN₂ : M*n⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hn).mpr (hMN.trans (mul_le_of_le_one_right hn.le hv₁))
    change (2/n)^4 ≤ 16*(v^3/M)
    apply (mul_le_mul_iff_right₀ hM).mp
    calc
      _ = (16*(M*n⁻¹))*(n⁻¹)^3 := by ring
      _ ≤ (16*1)*v^3 := mul_le_mul (mul_le_mul_of_nonneg_left hN₂ (by norm_num)) hN₁
        (pow_nonneg hN₀ _) (by norm_num)
      _ = _ := by field_simp [hM.ne']
  have hB : 0 ≤ B := by unfold B; positivity
  have hOne : 0 ≤ 1+ν.real univ := by positivity
  have hOne' : 1+ν.real univ ≤ 2 := by linarith only [hMass']
  have hSq : (1+ν.real univ)^2 ≤ 4 := (pow_le_pow_left₀ hOne hOne' 2).trans_eq (by norm_num)
  have hRest : weightRestError D 1 0 1 ≤ 32*B := by
    unfold weightRestError oldRestOffset
    simp only [ite_true,zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_right hCharge (by norm_num : 0 ≤ (1:ℝ)+1)).trans_eq (by ring)
  have hUn : unweightedRankPaid D 0 (fun q => (c q)⁻¹) ≤ R*(148*B) := by
    unfold unweightedRankPaid localBirthBudget
    simp only [Real.sqrt_zero,mul_zero,zero_add]
    change R*((1+ν.real univ)^2*weightRestError D 1 0 1+10*(1+ν.real univ)*rankFourthIntegral D c) ≤ _
    have hO : 0 ≤ weightRestError D 1 0 1 := by unfold weightRestError oldRestOffset; positivity

    have hA := (mul_le_mul_of_nonneg_left hFour (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) hOne)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOne' (by norm_num : (0:ℝ) ≤ 10)) hB)
    exact mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul hSq hRest hO (by norm_num)) hA).trans_eq (by ring)) hR
  have hBv : B/v^2 = v/M := by unfold B; field_simp [hv.ne']
  change 20480000*(R*(1+ν.real univ)^2*(B/v^2)+unweightedRankPaid D 0 (fun q => (c q)⁻¹)*m) ≤ _
  have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hR) (div_nonneg hB hvS.le)
  have hU := (mul_le_mul_of_nonneg_right hUn hm).trans
    (mul_le_mul_of_nonneg_left hm' (mul_nonneg hR (mul_nonneg (by norm_num) hB)))
  have hh := (add_le_add hL hU).trans_eq (by ring : R*4*(B/v^2)+R*(148*B)*(1/v^2)=152*R*(B/v^2))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (20480000:ℝ))).trans ?_
  rw [hBv]
  calc
    _ = (20480000*152)*R*(v/M) := by ring
    _ ≤ (20480000*152)*(2*β₀^8)*(v/M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' (by norm_num)) (div_nonneg hv.le hM.le)
    _ = _ := by ring

end
end SKSharp.Thermal
