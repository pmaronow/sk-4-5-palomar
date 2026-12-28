module
public import LowerScale
public import Depth

@[expose] public section

open Filter
open scoped Topology

namespace SKSharp.BudgetScale
noncomputable section

def ell (n : ℕ) : ℝ := 1-Real.log (radius n)

def root (n : ℕ) : ℝ := radius n ^ (1/100:ℝ)

theorem root_pos {n : ℕ} (hn : 0 < n) : 0 < root n :=
  Real.rpow_pos_of_pos (radius_pos hn) _

theorem root_le {n : ℕ} (hn : 0 < n) : root n ≤ 1 :=
  Real.rpow_le_one (radius_pos hn).le (radius_le hn) (by norm_num)

theorem root_pow (n : ℕ) : root n ^ 100 = radius n := by
  unfold root
  have hr : 0 ≤ radius n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [← Real.rpow_mul_natCast hr]
  norm_num

theorem root_sqrt (n : ℕ) : root n ^ 50 = Real.sqrt (radius n) := by
  rw [← root_pow n,show (100:ℕ)=50*2 by norm_num,pow_mul,
    Real.sqrt_sq (by unfold root; positivity)]

theorem root_tendsto : Tendsto root atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 (1/100:ℝ) (Or.inr (by norm_num))).tendsto.comp smallRadius
  change Tendsto (fun n : ℕ => radius n ^ (1/100:ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def,Real.zero_rpow (by norm_num : (1/100:ℝ) ≠ 0)] using h

theorem ell_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ ell n := by
  unfold ell
  linarith only [Real.log_nonpos (radius_pos hn).le (radius_le hn)]

theorem ell_tendsto : Tendsto ell atTop atTop := by
  have ht : Tendsto (fun n : ℕ => 1+(1/5:ℝ)*Real.log (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      ((tendsto_const_nhds (x:=(1/5:ℝ))).pos_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold ell radius
  rw [Real.log_rpow (Nat.cast_pos.mpr hn)]
  ring

theorem large_power_negligible {A J γ : ℝ} (hA : 1 ≤ A) (hJ : 0 ≤ J) (hγ : 0 < γ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ J*(ell n)^(1/3:ℝ) →
      (A*(ell n)^b)^j ≤ (radius n)^(-γ) := by
  let C := Real.log A+2*(b:ℝ)
  have hA₀ := zero_lt_one.trans_le hA
  have hC : 0 ≤ C := by unfold C; positivity [Real.log_nonneg hA]
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp ell_tendsto
  filter_upwards [eventually_gt_atTop (0:ℕ),ell_tendsto.eventually_ge_atTop (2:ℝ),
    h.eventually_ge_atTop (2*J*C/γ)] with n hn he he'
  intro j hj
  let ℓ := ell n
  let r := radius n
  have hr := radius_pos hn
  have he₀ : 0 < ℓ := (by norm_num : (0:ℝ) < 2).trans_le he
  have he₁ : 1 ≤ ℓ := by linarith only [he]
  have hlog := Real.log_le_rpow_div he₀.le (by norm_num : (0:ℝ) < 1/2)
  have hroot : 1 ≤ ℓ^(1/2:ℝ) := Real.one_le_rpow he₁ (by norm_num)
  have hpow : Real.log (A*ℓ^b) ≤ C*ℓ^(1/2:ℝ) := by
    rw [Real.log_mul hA₀.ne' (pow_ne_zero _ he₀.ne'),Real.log_pow]
    have ha := le_mul_of_one_le_right (Real.log_nonneg hA) hroot
    have hb := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) b)
    unfold C
    nlinarith only [ha,hb]
  have hN : 0 ≤ Real.log (A*ℓ^b) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ he₁))
  have hExpand : ℓ^(1/3:ℝ)*(ℓ^(1/2:ℝ)) = ℓ^(5/6:ℝ) := by
    rw [← Real.rpow_add he₀]; norm_num
  have hf : J*C*ℓ^(5/6:ℝ) ≤ γ*ℓ/2 := by
    have he₂ : (2*J*C/γ)*ℓ^(5/6:ℝ) ≤ ℓ := by
      refine (mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg he₀.le _)).trans_eq ?_
      change ℓ^(1/6:ℝ)*ℓ^(5/6:ℝ) = ℓ
      rw [← Real.rpow_add he₀,show (1/6:ℝ)+5/6=1 by norm_num,Real.rpow_one]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    have hh := mul_le_mul_of_nonneg_left he₂ hγ.le
    have heq : γ*(2*J*C/γ*ℓ^(5/6:ℝ)) = (J*C*ℓ^(5/6:ℝ))*2 := by field_simp
    rwa [heq] at hh
  apply (Real.log_le_log_iff (pow_pos (mul_pos hA₀ (pow_pos he₀ _)) _) (Real.rpow_pos_of_pos hr _)).mp
  rw [Real.log_pow,Real.log_rpow hr]
  calc
    _ ≤ (J*ℓ^(1/3:ℝ))*(C*ℓ^(1/2:ℝ)) :=
      mul_le_mul hj hpow hN (by positivity)
    _ = J*C*ℓ^(5/6:ℝ) := by rw [← hExpand]; ring
    _ ≤ γ*ℓ/2 := hf
    _ ≤ _ := by
      change γ*ℓ/2 ≤ (-γ)*Real.log r
      have hd : Real.log r = 1-ℓ := by unfold ℓ ell r; ring
      rw [hd]
      nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr he)]

theorem polylog_to_root {A : ℝ} (hA : 1 ≤ A) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(ell n)^b ≤ (root n)⁻¹ := by
  filter_upwards [large_power_negligible hA (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 1/100) b,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have h := hn 1 (by
    rw [Nat.cast_one,one_mul]
    exact Real.one_le_rpow (ell_ge_one hn') (by norm_num))
  rw [pow_one] at h
  simpa only [root,Real.rpow_neg (radius_pos hn').le] using h

theorem root_small_multiple {A : ℝ} {p : ℕ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, A*(root n)^p ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => A*(root n)^p) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := A)).mul (root_tendsto.pow p)
    simpa only [zero_pow hp.ne',mul_zero] using h
  exact (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)).mono fun _ h => h.le

end
end SKSharp.BudgetScale
