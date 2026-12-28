module
public import ExactOrder

@[expose] public section

open Filter
open scoped Topology

namespace SKSharp
noncomputable section

private lemma depthExponent (k : ℕ) (hk : 2560 ≤ k) :
    20*(32*(k+2)^2) ≤ k^3 := by
  have h : k+2 ≤ 2*k := by omega
  calc
    20*(32*(k+2)^2) ≤ 20*(32*(2*k)^2) := by gcongr
    _ = 2560*k^2 := by ring
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ hk
    _ = k^3 := by ring

theorem lowerDepth {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ,
      1/(2:ℝ)^(j^3) ≤ radius n ^ 10 ∧
      (∀ i < j, radius n ^ 10 < 1/(2:ℝ)^(i^3)) ∧
      2048 * radius n * (2:ℝ)^(32*(j+1)^2) ≤ η := by
  classical
  let cutoff : ℕ := 2560
  have hrad : Tendsto radius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/5:ℝ))).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n => radius n ^ 10) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (10:ℕ) ≠ 0)] using hrad.pow 10
  have hsmall : ∀ᶠ n : ℕ in atTop, radius n ^ 10 < 1/(2:ℝ)^(cutoff^3) :=
    hpow.eventually_lt_const (by positivity)
  have hηsmall : ∀ᶠ n : ℕ in atTop, radius n < (η/2048)^2 :=
    hrad.eventually_lt_const (by positivity)
  filter_upwards [hsmall, hηsmall, eventually_gt_atTop (0:ℕ)] with n hcut hscale hn
  let r := radius n
  have hr : 0 < r := radius_pos hn
  have hex : ∃ j : ℕ, 1/(2:ℝ)^(j^3) ≤ r^10 := by
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (pow_pos hr 10) (by norm_num : (1:ℝ)/2 < 1)
    have hm' : m ≤ m^3 := by
      by_cases hm₀ : m = 0
      · simp [hm₀]
      · exact le_self_pow₀ (by omega) (by decide)
    refine ⟨m,(one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hm')).trans ?_⟩
    simpa only [one_div_pow] using hm.le
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjlarge : cutoff < j := by
    by_contra! h
    have hcompare := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.pow_le_pow_left h 3)
    exact (not_le_of_gt hcut) ((one_div_le_one_div_of_le (by positivity) hcompare).trans hj)
  have hprev : r^10 < 1/(2:ℝ)^((j-1)^3) :=
    lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
  let e := 32*(j+1)^2
  have he : 20*e ≤ (j-1)^3 := by
    have hpred : j-1+2 = j+1 := by omega
    simpa only [hpred, e] using depthExponent (j-1) (by omega)
  have hcompare := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) he
  have hprod : r^10 * (2:ℝ)^(20*e) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hcompare (pow_nonneg hr.le 10)).trans
      ((le_div_iff₀ (by positivity)).mp hprev.le)
  have hsquare : (r * (2:ℝ)^e)^2 ≤ r := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) hr.le
    rw [← pow_mul, mul_pow, ← pow_mul, show (2:ℕ)*10 = 20 by decide,
      Nat.mul_comm e 20, show r^20 = r^10*r^10 by ring, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod (pow_nonneg hr.le 10)).trans_eq (mul_one _)
  have hresult : r * (2:ℝ)^e ≤ η/2048 :=
    le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (hsquare.trans hscale.le)
  refine ⟨j, hj, fun _ hi => lt_of_not_ge (Nat.find_min hex hi), ?_⟩
  change 2048 * r * (2:ℝ)^e ≤ η
  calc
    _ = (r * (2:ℝ)^e) * 2048 := by ring
    _ ≤ η := (le_div_iff₀ (by norm_num)).mp hresult

end
end SKSharp
