module
public import ULongConeMoments
public import LowerBudgetCount
import all ULongConeScale
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale
open private span_div_clock from ULongConeScale
open private farClockMass from UFarActual

theorem ell_le_logSize {n : ℕ} (hn : 0 < n) : ell n ≤ logSize n := by
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold ell logSize
  rw [show radius n = (n:ℝ)^(-(1/5:ℝ)) from rfl,Real.log_rpow hn₀]
  have hlog := Real.log_le_log hn₀ (by linarith : (n:ℝ) ≤ 2+n)
  linarith only [hlog,Real.log_nonneg hn₁]

theorem early_cone_cutoff_ready {T : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, logSize n^(100:ℝ) ≤ A →
      let k := SKSharp.BudgetScale.cutoff n
      2 ≤ k ∧ ((2*k:ℕ):ℝ) ≤ (root n)⁻¹ ∧
        width (radius n) A*(T*(k:ℝ)^7)/(radius n*A^(49/50:ℝ)) ≤ 1/2 := by
  let P := 2*T*(21:ℝ)^7
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_to_root (by norm_num : (1:ℝ)≤42) 1,
    ell_tendsto.eventually_ge_atTop P] with n hn hRoot hP
  intro A hA' k
  let L := logSize n
  have hL : 1 ≤ L := upperLogSize_ge_one _
  have hLp := zero_lt_one.trans_le hL
  have hℓ := ell_ge_one hn
  have hA := (Real.one_le_rpow hL (by norm_num : 0 ≤ (100:ℝ))).trans hA'
  have hAp := zero_lt_one.trans_le hA
  have hr := radius_pos hn
  obtain ⟨hLo,hHi⟩ := SKSharp.BudgetScale.cutoff_bounds hn
  have hk₂ : 2 ≤ k := by
    change 2 ≤ SKSharp.BudgetScale.cutoff n
    exact_mod_cast (show (2:ℝ) ≤ (SKSharp.BudgetScale.cutoff n:ℝ) by linarith only [hLo,hℓ])
  use hk₂
  constructor
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left hHi (by norm_num)).trans ?_
    simpa only [pow_one] using (show 2*(21*ell n) ≤ (root n)⁻¹ by linarith only [hRoot])
  have hLpow : L^(9:ℝ) ≤ A^(9/100:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hLp.le _) hA' (by norm_num : 0 ≤ (9/100:ℝ))
    rwa [← Real.rpow_mul hLp.le,show (100:ℝ)*(9/100)=9 by norm_num] at h
  have hQ : 2*T*(k:ℝ)^7 ≤ A^(9/100:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hHi 7)
      (by positivity : 0 ≤ 2*T)).trans ?_
    rw [mul_pow,← mul_assoc (2*T)]
    change P*(ell n)^7 ≤ _
    calc
      _ ≤ L*L^7 := mul_le_mul (hP.trans (ell_le_logSize hn))
        (pow_le_pow_left₀ (zero_le_one.trans hℓ) (ell_le_logSize hn) _) (by positivity) hLp.le
      _ ≤ L^(9:ℝ) := by
        rw [← pow_succ',show L^(9:ℝ)=L^9 by norm_num]
        exact pow_le_pow_right₀ hL (by decide)
      _ ≤ _ := hLpow
  have hRatio : width (radius n) A*(T*(k:ℝ)^7)/(radius n*A^(49/50:ℝ)) =
      (T*(k:ℝ)^7)/A^(9/100:ℝ) := by
    unfold width
    have hEx : A^(89/100:ℝ)*A^(9/100:ℝ)=A^(49/50:ℝ) := by
      rw [← Real.rpow_add hAp]
      norm_num
    rw [← hEx]
    field_simp
  rw [hRatio]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hAp _)).2 (by linarith only [hQ])

set_option maxHeartbeats 1600000 in
theorem early_cone_price_scale {r A v M J : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 1 ≤ A)
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hM : r^(-(3:ℝ))*A ≤ M)
    (hJ : 0 ≤ J) (hTail : J ≤ 2*r^10) :
    let b := r*A^(49/50:ℝ)
    let H := rankWidth r A
    b/M+H*Real.sqrt (v*J/M) ≤ (1+Real.sqrt 2)*(r^4*A^(-(1/100:ℝ))) := by
  intro b H
  have hA₀ := zero_lt_one.trans_le hA
  have hM₀ := (mul_pos (Real.rpow_pos_of_pos hr _) hA₀).trans_le hM
  have hb : 0 < b := by unfold b; positivity
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hB : b/M ≤ r^4*A^(-(1/100:ℝ)) := (span_div_clock hr hA₀ hM).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (pow_nonneg hr.le 4))
  have hBound : H*Real.sqrt (v*J/M) ≤ Real.sqrt 2*(r^4*A^(-(1/100:ℝ))) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ v*J/M),mul_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    have hUp : v*J ≤ 2*r^10 := (mul_le_of_le_one_left hJ hv₁).trans hTail
    calc
      _ ≤ H^2*((2*r^10)/(r^(-(3:ℝ))*A)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ v*J) (by positivity) hM |>.trans
          (div_le_div_of_nonneg_right hUp (by positivity))) (sq_nonneg H)
      _ = 2*r^15*A^(-(124/125:ℝ)) := by
        unfold H rankWidth
        rw [mul_pow,← Real.rpow_natCast (A^(1/250:ℝ)) 2,← Real.rpow_mul hA₀.le,
          Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
        have hE : A^((1/250:ℝ)*(2:ℕ))/A = A^(-(124/125:ℝ)) := by
          conv_lhs => rhs; rw [← Real.rpow_one A]
          rw [← Real.rpow_sub hA₀]; norm_num
        calc
          _ = 2*r^15*(A^((1/250:ℝ)*(2:ℕ))/A) := by field_simp
          _ = _ := by rw [hE]
      _ ≤ _ := by
        rw [mul_pow,← Real.rpow_natCast (A^(-(1/100:ℝ))) 2,← Real.rpow_mul hA₀.le]
        rw [← pow_mul,show (4:ℕ)*2=8 by decide,Nat.cast_ofNat,show -(1/100:ℝ)*2=-(1/50) by norm_num]
        have hR := pow_le_pow_of_le_one hr.le hr₁ (by decide : 8 ≤ (15:ℕ))
        have hA' := Real.rpow_le_rpow_of_exponent_le hA (by norm_num : -(124/125:ℝ) ≤ -(1/50))
        rw [← mul_assoc (2:ℝ) (r^8)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hA'
          (Real.rpow_nonneg hA₀.le _) (by positivity)
  exact (add_le_add hB hBound).trans_eq (by ring)

theorem early_actualCone_price (D : Trial) (hD : MomentTrial D) (hρ : hardStart D.N ≤ D.ρ)
    {T : ℝ} (hT : 0 ≤ T) {i : ℕ} (hv₁ : bandValue D.s i ≤ 1)
    {η : Measure Level} [IsFiniteMeasure η] (hη : η.real univ ≤ 1)
    {π : Measure (Level×Level)} (hπ : π.map Prod.fst ≤ (2:ℝ≥0∞) • η) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let b := r*A^(49/50:ℝ)
    let H := rankWidth r A
    let W := width r A
    let k := SKSharp.BudgetScale.cutoff D.N
    let M := clockMass D.N D.β D.ρ
    let v := bandValue D.s i
    (∀ᵐ q ∂η, SKSharp.Path.replicaMoment D q W k ≤ (T*(k:ℝ)^7)^k) →
    W*(T*(k:ℝ)^7)/b ≤ 1/2 →
    b/M+H*Real.sqrt (v*actualCone D b π/M) ≤ (1+Real.sqrt 2)*(pressureBudget D.N*A^(-(1/100:ℝ))) := by
  intro r A b H W k M v hMom hSpan
  have hr : 0 < r := radius_pos D.positiveSize
  have hr₁ : r ≤ 1 := radius_le D.positiveSize
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hb : 0 < b := by unfold b; positivity
  have hW : 0 < W := by unfold W width; positivity
  have hU : 0 ≤ T*(k:ℝ)^7 := by positivity
  have hTail := actualCone_le_local_moments D hD.2.2.1 hb hW hU hη hπ k hMom hSpan
  have hExpo : (1/2:ℝ)^k ≤ r^10 := by
    have h := cutoff_decay D.positiveSize
    rw [show root D.N^1000=r^10 by rw [show (1000:ℕ)=100*10 by decide,pow_mul,root_pow],
      ← inv_pow] at h
    simpa only [one_div] using h
  have hM : r^(-(3:ℝ))*A ≤ M := farClockMass D.positiveSize hD.2.1 hD.2.2.1
  have hJ : 0 ≤ actualCone D b π := integral_nonneg (actualConeAt_nonneg D b)
  exact early_cone_price_scale hr hr₁ hA (Geometry.bandValue_pos D i).le hv₁ hM hJ
    (hTail.trans (mul_le_mul_of_nonneg_left hExpo (by norm_num)))

end
end SKSharp.UpperFlank
