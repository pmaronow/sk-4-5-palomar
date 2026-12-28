module
public import EnergyThermalUpperWeightedData
public import EnergyThermalUpperHistoryStem
public import URankScale
public import UEarlyTailScale

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.UpperFlank SKSharp.BudgetScale
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal LowerTruncation
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem short_polylog_small {C e : ℝ} (_hC : 0 ≤ C) (he : 0 < e) (B k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ (ell n)^B →
      C*A^k*radius n^e ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_negligible (C:=max 1 C) (le_max_left _ _) he (B*k)]
    with n hn h A hA hAmax
  have hr := radius_pos hn
  have hb : C*A^k ≤ (radius n)^(-e) := by
    refine (mul_le_mul (le_max_right 1 C)
      (pow_le_pow_left₀ (zero_le_one.trans hA) hAmax k) (by positivity) (by positivity)).trans ?_
    rwa [← pow_mul]
  refine (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero]

theorem short_rank_floor {A v : ℝ} (hA : 1 ≤ A) (hv : A^(-(501/500:ℝ)) ≤ v) : (A^2)⁻¹ ≤ v := by
  rw [← Real.rpow_natCast,← Real.rpow_neg (zero_le_one.trans hA)]
  exact (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)).trans hv

theorem short_weighted_scales {K Q C : ℝ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hC : 0 ≤ C) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ (ell n)^B →
      let r := radius n
      let z := root n
      let v := 1/(K*A^2)
      let η := Q*z^40
      2*r^(1/4000:ℝ) ≤ v ∧ 2*parameter n ≤ v ∧ C*η ≤ v^2 ∧
      η ≤ v ∧ 2*η ≤ A^(-(13/25:ℝ)) ∧
      A ≤ z⁻¹ ∧ A*r ≤ 1 ∧ logSize n ≤ z⁻¹ ∧ r ≤ 1/2 := by
  have hK₀ := zero_lt_one.trans_le hK
  filter_upwards [eventually_gt_atTop (0:ℕ),short_polylog_small (C:=2*K) (by positivity) (e:=1/4000) (by norm_num) B 2,
    short_polylog_small (C:=C*Q*K^2) (by positivity) (e:=2/5) (by norm_num) B 4,
    short_polylog_small (C:=Q*K) (by positivity) (e:=2/5) (by norm_num) B 2,
    short_polylog_small (C:=2*Q) (by positivity) (e:=2/5) (by norm_num) B 1,
    polylog_to_root (by norm_num : (1:ℝ) ≤ 1) B,
    short_polylog_small (C:=1) (by norm_num) (e:=1) (by norm_num) B 1,
    polylog_to_root (by norm_num : (1:ℝ) ≤ 5) 1,
    smallRadius.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with n hn h₁ h₂ h₃ h₄ h_A h_Ar hLog hHalf
  intro A hA hAmax
  dsimp only
  have hr := radius_pos hn
  have hA₀ := zero_lt_one.trans_le hA
  have hA2 : 0 < K*A^2 := by positivity
  have he : (root n)^40 = radius n^(2/5:ℝ) := by unfold root; rw [← Real.rpow_mul_natCast hr.le]; norm_num
  have hCut : 2*radius n^(1/4000:ℝ) ≤ 1/(K*A^2) := (le_div_iff₀ hA2).mpr
    ((le_of_eq (by ring)).trans (h₁ A hA hAmax))
  have hδ : parameter n ≤ radius n^(1/4000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn) (by norm_num)
  refine ⟨hCut,(mul_le_mul_of_nonneg_left hδ (by norm_num)).trans hCut,?_,?_,?_,
    hAmax.trans (by simpa only [one_mul] using h_A),?_,
    (logSize_le_ell hn).trans (by simpa only [pow_one] using hLog),hHalf⟩
  · rw [div_pow,one_pow,he]
    apply (le_div_iff₀ (sq_pos_of_pos hA2)).mpr
    exact (le_of_eq (by ring)).trans (h₂ A hA hAmax)
  · rw [he]
    exact (le_div_iff₀ hA2).mpr ((le_of_eq (by ring)).trans (h₃ A hA hAmax))
  · calc
      _ ≤ A⁻¹ := by
        rw [← one_div]
        apply (le_div_iff₀ hA₀).mpr
        rw [he]
        exact (le_of_eq (by ring)).trans (h₄ A hA hAmax)
      _ = A^(-(1:ℝ)) := by rw [Real.rpow_neg hA₀.le,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  · simpa only [one_mul,pow_one,Real.rpow_one] using h_Ar A hA hAmax

theorem short_weighted_clock (D : Trial) {n : ℕ} (hn : 0 < n) {A β : ℝ}
    (hN : D.N=n) (hβ : D.β=β) (hA : D.ρ/hardStart n=A) :
    clockMass D.N D.β D.ρ = β^2*A/radius n^3 := by
  rw [physical_clockMass hn hN,hβ,hA]

theorem short_weighted_secondary (D : Trial) {n : ℕ} (hn : 0 < n) {A β E : ℝ}
    (hN : D.N=n) (hβ : D.β=β) (hA : D.ρ/hardStart n=A) (ha : 1 ≤ A) (hAr : A*radius n≤1)
    (d : ℕ) (hE : E ≤ radius n^(4*((d:ℝ)+1))) :
    E ≤ β^2/clockMass D.N D.β D.ρ := by
  have hβ₀ : 0 < β := hβ ▸ D.positiveBeta
  have hr := radius_pos hn
  have hM : 0 < clockMass D.N D.β D.ρ := by
    rw [short_weighted_clock D hn hN hβ hA]
    positivity
  have h₄ : E ≤ radius n^4 := by
    refine hE.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn) (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) d])
  apply (le_div_iff₀ hM).mpr
  calc
    _ ≤ radius n^4*clockMass D.N D.β D.ρ := mul_le_mul_of_nonneg_right h₄ hM.le
    _ = β^2*(A*radius n) := by rw [short_weighted_clock D hn hN hβ hA]; field_simp [hr.ne']
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hAr

theorem short_weighted_eighth (D : Trial) {n : ℕ} (hn : 0 < n) {A β W H : ℝ}
    (hN : D.N=n) (hβ : D.β=β) (hA : D.ρ/hardStart n=A) (ha : 1 ≤ A)
    (hW : 0 < W) (hW' : W ≤ radius n*A) (p : Level)
    (h : replicaMoment D p W 8 ≤ (H*(8:ℝ)^7)^8) :
    replicaMoment D p 1 8 ≤ ((H*(8:ℝ)^7)^8*β^4*A^10)/(clockMass D.N D.β D.ρ)^2 := by
  let r := radius n
  let M := clockMass D.N D.β D.ρ
  let K := (H*(8:ℝ)^7)^8
  have hr := radius_pos hn
  have hβ₀ : 0 < β := hβ ▸ D.positiveBeta
  have hM : 0 < M := by
    rw [show M = β^2*A/r^3 from short_weighted_clock D hn hN hβ hA]
    positivity
  rw [replicaMoment_scale D p hW]
  apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
  calc
    _ ≤ ((r*A)^8*K)*M^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hW.le hW' 8) h (replicaMoment_nonneg' D p W 8) (by positivity)) (sq_nonneg _)
    _ = (K*β^4*A^10)*r^2 := by
      rw [show M = β^2*A/r^3 from short_weighted_clock D hn hN hβ hA]
      field_simp [hr.ne']
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le (radius_le hn))

end
end SKSharp.Energy
