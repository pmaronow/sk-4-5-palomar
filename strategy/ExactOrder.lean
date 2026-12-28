module
public import Geometric

@[expose] public section

open Filter

namespace SKSharp
noncomputable section

def radius (n : ℕ) : ℝ := (n:ℝ)^(-(1/5:ℝ))

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem radius_le {n : ℕ} (hn : 0 < n) : radius n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ n from hn)) (by norm_num)

theorem radius_four (n : ℕ) : radius n ^ 4 = (n:ℝ)^(-(4/5:ℝ)) := by
  unfold radius
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem tilt_five (n : ℕ) : ((n:ℝ)^(-(4/25:ℝ)))^5 = radius n ^ 4 := by
  rw [radius_four, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

def UpperSteps (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
    radius n ^ 2 ≤ x → x < 1 →
      f n (min 1 (2*x)) - f n x ≤ C * radius n ^ 4 * (x / radius n ^ 2)^(-ε)

theorem eventualUpper {f : ℕ → ℝ → ℝ} {gap : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (shell : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      f n (radius n ^ 2) - f n 0 ≤ (n:ℝ)⁻¹ + C * radius n ^ 4)
    (tilt : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      gap n / β ≤ 2 * ((f n 1 - f n 0) / β) + 32 * K * ((n:ℝ)^(-(4/25:ℝ)))^5)
    (h : UpperSteps f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, gap n ≤ C * radius n ^ 4 := by
  obtain ⟨C, hC, hs⟩ := shell
  obtain ⟨K, hK, ht⟩ := tilt
  obtain ⟨ε, D, hε, hD, hd⟩ := h
  have hq : 0 < 1 - (2:ℝ)^(-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine ⟨2 * (1+C + D / (1 - (2:ℝ)^(-ε))) + 32*K*β, by positivity, ?_⟩
  filter_upwards [hs, ht, hd, eventually_gt_atTop (0:ℕ)] with n ha hb he hn
  have hr := radius_pos hn
  have hr1 := radius_le hn
  have h0 : (n:ℝ)⁻¹ ≤ radius n ^ 4 := by
    rw [radius_four, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from hn))
      (by norm_num)
  have h1 := powerSteps (f n) (sq_pos_of_pos hr) (pow_le_one₀ hr.le hr1)
    hε (mul_pos hD (pow_pos hr 4)).le he
  rw [mul_div_right_comm] at h1
  rw [tilt_five] at hb
  have h2 := (div_le_iff₀ hβ).mp hb
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hβ.ne'] at h2
  linarith only [ha, h0, h1, h2]

theorem allSizes {gap : ℕ → ℝ} (positive : ∀ n, 2 ≤ n → 0 < gap n)
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * radius n ^ 4 ≤ gap n)
    (upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, gap n ≤ C * radius n ^ 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n:ℝ)^(-(4/5:ℝ)) ≤ gap n ∧ gap n ≤ C * (n:ℝ)^(-(4/5:ℝ)) := by
  obtain ⟨c, hc, hl⟩ := lower
  obtain ⟨C, hC, hu⟩ := upper
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.and hu)
  have aux (m : ℕ) (hm : m ≤ max 2 N) (hm2 : 2 ≤ m) :
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, m ≤ n →
        a * radius n ^ 4 ≤ gap n ∧ gap n ≤ b * radius n ^ 4 := by
    induction hm using Nat.decreasingInduction with
    | self => exact ⟨c, C, hc, hC, fun n hn => hN n ((le_max_right 2 N).trans hn)⟩
    | of_succ j _ ih =>
      obtain ⟨a, b, ha, hb, hj⟩ := ih (by omega)
      let z := gap j / radius j ^ 4
      have hr := pow_pos (radius_pos (n := j) (by omega)) 4
      have hz : 0 < z := div_pos (positive j hm2) hr
      refine ⟨min a z, max b z, lt_min ha hz, hb.trans_le (le_max_left _ _), ?_⟩
      intro n hn
      rcases hn.eq_or_lt with rfl | hn'
      · exact ⟨(le_div_iff₀ hr).mp (min_le_right _ z), (div_le_iff₀ hr).mp (le_max_right _ z)⟩
      · have hnn := (pow_pos (radius_pos (n := n) (by omega)) 4).le
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans (hj n hn').1,
          (hj n hn').2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)⟩
  simpa only [radius_four] using aux 2 (le_max_left _ _) le_rfl

end
end SKSharp
