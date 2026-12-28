module
public import LowerBudgetNumeric
public import LowerBudgetOrders
public import MovingLeaf

@[expose] public section

open Filter

namespace SKSharp.BudgetScale
noncomputable section
open SKSharp.Path

def threshold (n : ℕ) : ℝ := radius n ^ (1/10:ℝ)

theorem threshold_pow {n : ℕ} (hn : 0 < n) : threshold n = (root n)^10 := by
  unfold threshold root
  rw [← Real.rpow_mul_natCast (radius_pos hn).le]
  norm_num

theorem order_cast_bound {n : ℕ} (hn : 0 < n) :
    ((2*order n:ℕ):ℝ)+1 ≤ 5*(ell n)^2 := by
  push_cast
  have he := one_le_pow₀ (n:=2) (ell_ge_one hn)
  linarith only [(order_bounds hn).2,he]

set_option maxHeartbeats 1200000 in
theorem budgetEnvelope_eventually {J D A C B₀ c : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hC : 1 ≤ C) (hB₀ : 1 ≤ B₀) (_hc : 0 < c) (p b : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, (j:ℝ)+1 ≤ J*((d:ℝ)+1) → (d:ℝ)+1 ≤ D*(ell n)^(1/3:ℝ) →
      ∀ W L v K E R : ℝ, radius n ≤ W → 0 ≤ L → 0 < v → 0 ≤ K → 0 ≤ E →
        L ≤ C*(ell n)^p → v⁻¹ ≤ C*(ell n)^p → K ≤ C*(ell n)^p →
        E ≤ C*(ell n)^p*radius n^3 →
        let B := B₀*(ell n)^b
        let a := balanced (root n) W L B v K E R (order n) j (cutoff n)
        1 ≤ B ∧ root n ≤ v ∧ (17280/c)*(root n)^7 ≤ 1 ∧
        ((((j+1)*(2*order n+2)):ℕ):ℝ) ≤ (root n)⁻¹ ∧
        Moving.primary a (threshold n) ≤ 2*R+1 ∧
        Moving.secondary a (threshold n) ≤ (radius n)^(A*((d:ℝ)+1)) := by
  let Q := 125*C + 6*J*D + 10
  have hQ : 1 ≤ Q := by
    unfold Q
    linarith only [hC,hJ,hD,mul_nonneg hJ hD]
  have hTwoB : 1 ≤ 2*B₀ := by linarith only [hB₀]
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_to_root hQ (p+6),
    large_power_negligible hTwoB (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg hJ hD))
      (by norm_num : (0:ℝ) < 1/100) b,root_small_multiple (A:=73) (p:=8) (by decide),
    root_small_multiple (A:=17280/c) (p:=7) (by decide),secondary_exponent (A:=A) hD]
    with n hn hInv hLarge hSmall hClock hSec
  intro j d hj hd W L v K E R hW hL hv hK hE hL' hv' hK' hE'
  let t := root n
  let ℓ := ell n
  let m := order n
  let B := B₀*ℓ^b
  let a := balanced t W L B v K E R m j (cutoff n)
  have ht := root_pos hn
  have ht₁ := root_le hn
  have hℓ := ell_ge_one hn
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hB₀ (one_le_pow₀ hℓ)
  have hQ' {X : ℝ} {q : ℕ} (_hX : 0 ≤ X) (hX' : X ≤ Q) (hq : q ≤ p+6) :
      X*ℓ^q ≤ t⁻¹ :=
    (mul_le_mul hX' (pow_le_pow_right₀ hℓ hq) (pow_nonneg (zero_le_one.trans hℓ) _)
      (zero_le_one.trans hQ)).trans hInv
  have hInvC : C*ℓ^p ≤ t⁻¹ := hQ' (zero_le_one.trans hC)
    (by unfold Q; linarith only [hC,mul_nonneg hJ hD]) (by omega)
  have hv₀ : t ≤ v := (inv_le_inv₀ hv ht).mp (hv'.trans hInvC)
  have hEnergy : E ≤ t^299 := by
    refine (hE'.trans (mul_le_mul_of_nonneg_right hInvC (pow_nonneg (radius_pos hn).le 3))).trans_eq ?_
    rw [← root_pow n,← pow_mul]
    change t⁻¹*t^300 = t^299
    rw [show (300:ℕ)=1+299 by decide,pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  obtain ⟨_,hp,_,_⟩ := orderEnvelope hn hJ hD hj hd
  have hp' : ((((j+1)*(2*m+2)):ℕ):ℝ) ≤ t⁻¹ :=
    hp.trans (hQ' (by positivity) (by unfold Q; linarith only [hC]) (by omega))
  have hJ' : (j:ℝ)+1 ≤ t⁻¹ := by
    refine le_trans ?_ hp'
    push_cast
    nlinarith only [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) m,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) m)]
  have hX : (((2*m:ℕ):ℝ)+1)^3*L ≤ t⁻¹ := by
    calc
      _ ≤ (5*ℓ^2)^3*(C*ℓ^p) := mul_le_mul
        (pow_le_pow_left₀ (by positivity) (order_cast_bound hn) _) hL' hL (by positivity)
      _ = (125*C)*ℓ^(p+6) := by rw [pow_add]; ring
      _ ≤ _ := hQ' (by positivity) (by unfold Q; linarith only [mul_nonneg hJ hD]) le_rfl
  have hM : 1+((m:ℝ)+1)^2 ≤ t⁻¹ := by
    have hM₀ : (m:ℝ)+1 ≤ 3*ℓ^2 := by
      have hℓ₂ : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
      linarith only [(order_bounds hn).2,hℓ₂]
    calc
      _ ≤ 1+(3*ℓ^2)^2 := add_le_add_right (pow_le_pow_left₀ (by positivity) hM₀ 2) 1
      _ ≤ 10*ℓ^4 := by nlinarith only [one_le_pow₀ (n:=4) hℓ]
      _ ≤ _ := hQ' (by norm_num) (by unfold Q; linarith only [hC,mul_nonneg hJ hD]) (by omega)
  have hP : (2*B)^(2*j+2) ≤ t⁻¹ := by
    have hd' : ((2*j+2:ℕ):ℝ) ≤ (2*(J*D))*ℓ^(1/3:ℝ) := by
      push_cast
      linarith only [hj.trans (mul_le_mul_of_nonneg_left hd hJ)]
    have hh := hLarge _ hd'
    simpa only [B,ℓ,t,mul_assoc,root,Real.rpow_neg (radius_pos hn).le] using hh
  have hW' : t^100 ≤ W := by simpa only [t,root_pow] using hW
  have hLoss := loss_bound (R:=R) ht ht₁ hW' hL hB hv₀ hK (hK'.trans hInvC)
    hE hEnergy m j (cutoff n) hJ' hX hM hP (cutoff_decay hn)
  have hu : 0 < threshold n := Real.rpow_pos_of_pos (radius_pos hn) _
  have hu₁ : threshold n ≤ 1 := Real.rpow_le_one (radius_pos hn).le (radius_le hn) (by norm_num)
  have hLoss' : 4*a.error+a.delay ≤ threshold n := by
    refine hLoss.trans ?_
    rw [threshold_pow hn,show (18:ℕ)=8+10 by decide,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg ht.le _) hSmall
  refine ⟨hB,hv₀,hClock,hp',?_,?_⟩
  · change 2*R+(4*a.error+a.delay)/threshold n ≤ 2*R+1
    exact add_le_add_right ((div_le_one hu).mpr hLoss') (2*R)
  · unfold Moving.secondary
    change (4*a.error+a.delay)*threshold n^(2*m+1) ≤ _
    calc
      _ ≤ threshold n^(2*m+1) := mul_le_of_le_one_left (pow_nonneg hu.le _) (hLoss'.trans hu₁)
      _ = (radius n)^((2*(m:ℝ)+1)/10) := by
        unfold threshold
        rw [← Real.rpow_mul_natCast (radius_pos hn).le]
        push_cast
        congr 1
        ring
      _ ≤ _ := hSec d hd

end
end SKSharp.BudgetScale
