module
public import SX.Lower.Statements.Cubic
public import HeatCubicRate
public import LowerGlobalFourth
public import LowerSupport

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper
open SKSharp.Heat.Sites

private theorem pow_nineteen_le (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (s ^ 2) ^ 19 ≤ s * (s ^ 2) ^ 3 := by
  have hp : s ^ 31 ≤ 1 := pow_le_one₀ hs0.le hs1
  calc (s ^ 2) ^ 19 = (s * (s ^ 2) ^ 3) * s ^ 31 := by ring
    _ ≤ (s * (s ^ 2) ^ 3) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = s * (s ^ 2) ^ 3 := mul_one _

private theorem inv_sqrt_mul_le (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (d : ℝ) :
    (Real.sqrt r)⁻¹ * (Real.sqrt r * d + r ^ 19) ≤ d + r ^ 3 := by
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hs1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr1).trans_eq Real.sqrt_one
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have h19 := pow_nineteen_le (Real.sqrt r) hs0 hs1
  rw [hsq] at h19
  have h19' : (Real.sqrt r)⁻¹ * r ^ 19 ≤ r ^ 3 := by
    rw [inv_mul_le_iff₀ hs0]
    exact h19
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  linarith

private theorem cubic_arith (r d M₂ M₄ H K c : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hc : 1 + K + H + Real.sqrt K ≤ c)
    (hM₂ : M₂ ≤ d) (hM₄ : M₄ ≤ K * (r * d + r ^ 20)) :
    (Real.sqrt r)⁻¹ * ((Real.sqrt r / 2) * M₂ + (1 / (2 * Real.sqrt r)) * M₄) ≤ c * (d + r ^ 3) ∧
    (Real.sqrt r)⁻¹ * ((H * Real.sqrt r) * M₂ + Real.sqrt M₂ * Real.sqrt M₄) ≤ c * (d + r ^ 3) := by
  obtain ⟨h₅, h₆⟩ := threeMoment_caps hr hr1 hd hK hH hM₂ hM₄
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hkey := inv_sqrt_mul_le r hr hr1 d
  have hdr : 0 ≤ d + r ^ 3 := by
    have := pow_nonneg hr.le 3
    linarith
  have hsK : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hinv : 0 ≤ (Real.sqrt r)⁻¹ := inv_nonneg.mpr hs0.le
  constructor
  · have h1 := mul_le_mul_of_nonneg_left h₅ hinv
    have h2 : (Real.sqrt r)⁻¹ * ((1 + K) * (Real.sqrt r * d + r ^ 19))
        = (1 + K) * ((Real.sqrt r)⁻¹ * (Real.sqrt r * d + r ^ 19)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hkey (by linarith : (0:ℝ) ≤ 1 + K)
    have h4 := mul_le_mul_of_nonneg_right (by linarith : 1 + K ≤ c) hdr
    linarith
  · have h1 := mul_le_mul_of_nonneg_left h₆ hinv
    have h2 : (Real.sqrt r)⁻¹ * ((H + Real.sqrt K) * (Real.sqrt r * d + r ^ 19))
        = (H + Real.sqrt K) * ((Real.sqrt r)⁻¹ * (Real.sqrt r * d + r ^ 19)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hkey (by linarith : (0:ℝ) ≤ H + Real.sqrt K)
    have h4 := mul_le_mul_of_nonneg_right (by linarith : H + Real.sqrt K ≤ c) hdr
    linarith

private theorem young_integral (D : Trial) (hρ : 0 < D.ρ) (η : ℝ) :
    (∫ q, cubicYoungCharge D η q ∂freeMeasure D) =
      (η / 2) * (∫ q, evenReplicaCharge D 1 q ∂freeMeasure D) +
        (1 / (2 * η)) * (∫ q, evenReplicaCharge D 2 q ∂freeMeasure D) := by
  have hI₂ : Integrable (fun q => (η / 2) * evenReplicaCharge D 1 q) (freeMeasure D) :=
    (centered_replicaMoment_integrable D hρ 2).const_mul _
  have hI₄ : Integrable (fun q => (1 / (2 * η)) * evenReplicaCharge D 2 q) (freeMeasure D) :=
    (centered_replicaMoment_integrable D hρ 4).const_mul _
  unfold cubicYoungCharge
  rw [integral_add hI₂ hI₄, integral_const_mul, integral_const_mul]

private theorem even_one_eq (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    evenReplicaCharge D 1 q = replicaVariance D q := by
  unfold evenReplicaCharge
  simpa only [Nat.mul_one] using replica_centered_second D hρ q

public theorem CubicBudget : SKSharp.Low.CubicBudgetStatement := by
  unfold SKSharp.Low.CubicBudgetStatement SKSharp.Low.GeometryStatement
  intro hGeo
  have hGeo' : ∀ P : SKSharp.Low.Parameters,
      ∃ C : ℕ, SKSharp.Low.Along P (fun X => X.Geo C) := hGeo
  unfold SKSharp.Low.Uniform
  intro P
  obtain ⟨H, hH, hTrunc⟩ := signed_global_truncation P.hβ P.J
  obtain ⟨K, hK, hFour⟩ := signed_replica_fourth P.hβ P.J
  obtain ⟨C₀, hGeoP⟩ := hGeo' P
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (1 + K + H + Real.sqrt K) (by norm_num : (1:ℝ) < 2)
  refine ⟨C, ?_⟩
  unfold SKSharp.Low.Along at hGeoP ⊢
  filter_upwards [eventually_ge_atTop (1:ℝ), hGeoP] with b hb1 hGb
  filter_upwards [hGb, hTrunc P.A 20, hFour P.A] with n hGn hTn hFn
  intro X hXb hXn
  subst hXb
  subst hXn
  obtain ⟨B, M, hdes⟩ := (hGn X rfl rfl).design
  have hr : 0 < SKSharp.radius X.n := SKSharp.radius_pos (by have := X.hn; omega)
  have hr1 : SKSharp.radius X.n ≤ 1 := SKSharp.radius_le (by have := X.hn; omega)
  have hρ' : 0 < X.D.ρ := X.ht.1
  have hR0 : 0 ≤ X.r / X.b ^ 3 := div_nonneg hr.le (pow_nonneg (by linarith [X.hb]) 3)
  have hRle : X.r / X.b ^ 3 ≤ X.r := div_le_self hr.le (one_le_pow₀ X.hb)
  have hsmall : defect X.D ≤ P.A * X.r ^ 2 :=
    X.small.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRle 2) P.hA.le)
  have hT := hTn X.b hb1 hdes X.formula X.hN X.hρ X.hs hRle hsmall
  have hF := hFn X.b hb1 hdes X.formula X.hN X.hρ X.hs hRle hsmall
  have h₄ : (∫ q, evenReplicaCharge X.D 2 q ∂freeMeasure X.D) ≤
      K * (X.r * defect X.D + X.r ^ 20) := hF
  have hM₂ : (∫ q, evenReplicaCharge X.D 1 q ∂freeMeasure X.D) ≤ defect X.D := by
    simp_rw [even_one_eq X.D hρ']
    exact replicaVariance_integral_le_defect X.D hρ'
  have hd : 0 ≤ defect X.D :=
    (integral_nonneg (evenReplicaCharge_nonneg X.D 1)).trans hM₂
  have hA := cubic_arith X.r (defect X.D) (∫ q, evenReplicaCharge X.D 1 q ∂freeMeasure X.D)
    (∫ q, evenReplicaCharge X.D 2 q ∂freeMeasure X.D) H K ((2:ℝ) ^ C) hr hr1 hd hH.le hK.le
    hC.le hM₂ h₄
  refine ⟨H, ⟨hH, ?_, ?_, ?_, ?_⟩⟩
  · exact (show ∀ᵐ q ∂freeMeasure X.D, q ∈ freeSupport X.D from Measure.support_mem_ae).mono
      fun q hq => SKSharp.LowerDensity.signed_support_top hdes X.formula hq
  · intro q hq
    exact (hT q hq).2.2
  · show (Real.sqrt X.r)⁻¹ * (∫ q, cubicYoungCharge X.D (Real.sqrt X.r) q ∂freeMeasure X.D)
      ≤ (2:ℝ) ^ C * (defect X.D + X.r ^ 3)
    rw [young_integral X.D hρ' (Real.sqrt X.r)]
    exact hA.1
  · exact hA.2

end SKSharp.Lower.Proofs
