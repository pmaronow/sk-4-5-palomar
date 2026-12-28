module
public import LowerBudgetOrders
public import LowerMarkGeometry

@[expose] public section

open Filter
open scoped Topology

namespace SKSharp.BudgetScale
noncomputable section

set_option maxHeartbeats 900000 in
theorem quadratic_power_negligible {D γ : ℝ} (hγ : 0 < γ) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d:ℝ)+1 ≤ D*(ell n)^(1/3:ℝ) →
      (2:ℝ)^(C*(d+1)^2) ≤ (radius n)^(-γ) := by
  let B := (C:ℝ)*D^2*Real.log 2
  have hB : 0 ≤ B := by unfold B; positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp ell_tendsto
  filter_upwards [eventually_gt_atTop (0:ℕ),ell_tendsto.eventually_ge_atTop (2:ℝ),
    h.eventually_ge_atTop (2*B/γ)] with n hn hℓ hroot d hd
  have hℓ₀ := (by norm_num : (0:ℝ) < 2).trans_le hℓ
  have hd' : ((d:ℝ)+1)^2 ≤ D^2*(ell n)^(2/3:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hd 2).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hℓ₀.le]
    norm_num
  have hM : B*(ell n)^(2/3:ℝ) ≤ γ*(ell n)/2 := by
    have h' := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hℓ₀.le (2/3:ℝ))
    change (2*B/γ)*(ell n)^(2/3:ℝ) ≤ (ell n)^(1/3:ℝ)*(ell n)^(2/3:ℝ) at h'
    rw [← Real.rpow_add hℓ₀,show (1/3:ℝ)+2/3 = 1 by norm_num,Real.rpow_one] at h'
    have h'' := mul_le_mul_of_nonneg_left h' hγ.le
    have he : γ*(2*B/γ*(ell n)^(2/3:ℝ)) = 2*(B*(ell n)^(2/3:ℝ)) := by field_simp
    rw [he] at h''
    linarith only [h'']
  apply (Real.log_le_log_iff (pow_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (radius_pos hn) _)).mp
  rw [Real.log_pow,Real.log_rpow (radius_pos hn)]
  push_cast
  calc
    _ ≤ B*(ell n)^(2/3:ℝ) := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) C))
        (Real.log_nonneg (by norm_num))).trans_eq ?_
      unfold B
      ring
    _ ≤ γ*ell n/2 := hM
    _ ≤ _ := by
      have he : Real.log (radius n) = 1-ell n := by unfold ell; ring
      rw [he]
      nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr hℓ)]

end
end SKSharp.BudgetScale

namespace SKSharp.LowerFork
noncomputable section
open BudgetScale

theorem shift_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ shift r j := by
  unfold shift
  positivity

theorem shift_mono_public {r : ℝ} (hr : 0 ≤ r) : Monotone (shift r) := by
  intro i j hij
  unfold shift
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hij) 2))) (by positivity)

theorem width_le_shift {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : width r j ≤ shift r j := by
  unfold shift width
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (Nat.mul_le_mul_right ((j+1)^2) (show 16 ≤ 32 by decide))
  refine (mul_le_mul_of_nonneg_left h hr).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem shift_step_gap {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} (hij : i < j) :
    2*shift r i+r ≤ shift r j := by
  have he : 32*(i+1)^2+2 ≤ 32*(j+1)^2 := by
    have h : (i+1)^2 < (j+1)^2 := Nat.pow_lt_pow_left (Nat.succ_lt_succ hij)
      (by decide : 2 ≠ 0)
    omega
  have hExp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) he
  have hExp' : 4*shift r i ≤ shift r j := by
    unfold shift
    rw [pow_add,show (2:ℝ)^(2:ℕ)=4 by norm_num] at hExp
    exact (le_of_eq (by ring : 4*(1024*r*2^(32*(i+1)^2)) =
      (1024*r)*(2^(32*(i+1)^2)*4))).trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  have hMin : r ≤ shift r i := by
    unfold shift
    exact (show r ≤ 1024*r by linarith only [hr]).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  linarith only [hExp',hMin,shift_nonneg hr i]

theorem depth_windows_eventually {D η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d:ℝ)+1 ≤ D*(ell n)^(1/3:ℝ) →
      2*radius n ≤ η ∧ ∀ j ≤ d,
        2*shift (radius n) j+2*width (radius n) j ≤ η ∧
        2*shift (radius n) j ≤ Real.sqrt (radius n) := by
  have hS := root_small_multiple (A:=4096/η) (p:=99) (by decide)
  have hL := root_small_multiple (A:=4096) (p:=49) (by decide)
  filter_upwards [eventually_gt_atTop (0:ℕ),quadratic_power_negligible (D:=D)
    (by norm_num : (0:ℝ) < 1/100) 32,hS,hL] with n hn hpow hsmall hlate d hd
  have hr := radius_pos hn
  have ht := root_pos hn
  have hB : 4096*(radius n)*(2:ℝ)^(32*(d+1)^2) ≤ 4096*(root n)^99 := by
    refine (mul_le_mul_of_nonneg_left (hpow d hd) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hr.le,show radius n ^ (1/100:ℝ) = root n from rfl,← root_pow n]
    rw [show (100:ℕ)=99+1 by decide,pow_add,pow_one]
    field_simp
  have hη' : 4096*(root n)^99 ≤ η := by
    have h := mul_le_mul_of_nonneg_right hsmall hη.le
    have he : (4096/η*(root n)^99)*η = 4096*(root n)^99 := by field_simp
    simpa only [he,one_mul] using h
  have hlate' : 4096*(root n)^99 ≤ Real.sqrt (radius n) := by
    rw [← root_sqrt,show (99:ℕ)=49+50 by decide,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg ht.le _) hlate
  have hmax : 4*shift (radius n) d ≤ 4096*(root n)^99 := by
    exact (le_of_eq (by unfold shift; ring)).trans hB
  refine ⟨?_,fun j hj => ?_⟩
  · have hmin : radius n ≤ shift (radius n) d := by
      unfold shift
      exact (show radius n ≤ 1024*radius n by linarith only [hr]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    linarith only [hmin,hmax,hη',hr]
  · have hmono := shift_mono_public hr.le hj
    exact ⟨by linarith only [hmono,width_le_shift hr.le j,hmax,hη'],
      by linarith only [hmono,hmax,hlate',shift_nonneg hr.le j]⟩

end
end SKSharp.LowerFork
