module
public import SX.Short.Statements.OrderedHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKSharp SKUpper
open scoped Classical

private theorem listAbs_add_le' {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {f g : T → ℝ} (hf : Integrable f χ) (hg : Integrable g χ) :
    UpperFlank.listAbs χ (fun z => f z + g z) ≤
      UpperFlank.listAbs χ f + UpperFlank.listAbs χ g := by
  unfold UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private theorem cost_add' {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {F G : ShortOrderedZ → ℝ} {c₁ c₂ : ℝ}
    (hF : d.Cost F c₁) (hG : d.Cost G c₂) :
    d.Cost (fun z => F z + G z) (c₁ + c₂) := by
  unfold ShortOrderedData.Cost at hF hG ⊢
  exact ⟨hF.1.add hG.1, (listAbs_add_le' hF.1 hG.1).trans (add_le_add hF.2 hG.2)⟩

private theorem cost_sub' {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {F G : ShortOrderedZ → ℝ} {c₁ c₂ : ℝ}
    (hF : d.Cost F c₁) (hG : d.Cost G c₂) :
    d.Cost (fun z => F z - G z) (c₁ + c₂) := by
  unfold ShortOrderedData.Cost at hF hG ⊢
  exact ⟨hF.1.sub hG.1,
    (UpperFlank.listAbs_sub hF.1 hG.1).trans (add_le_add hF.2 hG.2)⟩

private theorem cost_congr' {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {F G : ShortOrderedZ → ℝ} {c c' : ℝ} (h : d.Cost F c) (hc : c ≤ c')
    (hFG : ∀ z, F z = G z) : d.Cost G c' := by
  unfold ShortOrderedData.Cost at h ⊢
  have hGF : G = F := funext fun z => (hFG z).symm
  subst hGF
  exact ⟨h.1, h.2.trans hc⟩

private theorem pow_mono_base {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    x ^ m ≤ y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hxy hx (pow_nonneg (le_trans hx hxy) m)

private theorem degree_cost {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k a : ℕ) (hT : d.TaylorCost k) (ha : a ∈ Finset.Icc 3 4) :
    d.Cost (shortOrderedDiff (d.taylor a))
      ((k : ℝ)^12 * d.err k a + 2 * ((d.W k)^25 * d.H / d.x.M)) := by
  have hfresh := (hT a ha).1
  have hfalse := (hT a ha).2 false
  have htrue := (hT a ha).2 true
  have hsum := cost_add' d hfresh hfalse
  have hdiff := cost_sub' d hsum htrue
  apply cost_congr' d hdiff (le_of_eq (by ring))
  intro z
  simp only [shortOrderedDiff]
  dsimp [ShortOrderedData.taylor, ShortOrderedData.freshTerm]
  ring

private theorem radius_cut_power (r A : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hA : 1 ≤ A) (hcap : A ≤ r ^ (-(7/20:ℝ))) :
    r^7 * A^(17/500:ℝ) ≤ 1 := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hAe : A^(17/500:ℝ) ≤ (r^(-(7/20:ℝ)))^(17/500:ℝ) :=
    Real.rpow_le_rpow hApos.le hcap (by norm_num)
  have hpow : (r^(-(7/20:ℝ)))^(17/500:ℝ) = r^(-(119/10000:ℝ)) := by
    rw [← Real.rpow_mul hr.le]
    norm_num
  have hsum : r^7 * r^(-(119/10000:ℝ)) = r^(69881/10000:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  calc r^7 * A^(17/500:ℝ)
      ≤ r^7 * (r^(-(7/20:ℝ)))^(17/500:ℝ) :=
        mul_le_mul_of_nonneg_left hAe (pow_nonneg hr.le 7)
    _ = r^(69881/10000:ℝ) := by rw [hpow, hsum]
    _ ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)

private theorem high_error_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k a : ℕ) (hG : d.Good k) (ha : a ∈ Finset.Icc 3 4) :
    (k : ℝ)^12 * d.err k a ≤
      (d.W k)^18 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) +
        (d.W k)^17 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by
  have hklarge : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hG.geom.large
  have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hA0 : 0 ≤ d.x.A := le_trans zero_le_one hA1
  have hr : 0 < d.x.r := radius_pos d.x.D.positiveSize
  have hr0 : 0 ≤ d.x.r := hr.le
  have hr1 : d.x.r ≤ 1 := radius_le d.x.D.positiveSize
  have hL : 1 ≤ d.L := by
    dsimp [ShortOrderedData.L]
    have hlog := Real.log_nonneg hA1
    linarith
  have hkW : (k:ℝ) ≤ d.W k := le_mul_of_one_le_right hk0 hL
  have hW0 : 0 ≤ d.W k := le_trans hk0 hkW
  have hW1 : 1 ≤ d.W k := le_trans (by norm_num : (1:ℝ) ≤ 100000) (hklarge.trans hkW)
  have hW2 : (2:ℝ) ≤ d.W k := by linarith
  have hH : d.H = d.x.r * d.x.A^(1/250:ℝ) := rfl
  have hH0 : 0 ≤ d.H := by rw [hH]; positivity
  have hApos : 0 < d.x.A := lt_of_lt_of_le zero_lt_one hA1
  have hHsq : d.H^2 = d.x.r^2 * d.x.A^(1/125:ℝ) := by
    rw [hH, mul_pow, ← Real.rpow_natCast (d.x.A^(1/250:ℝ)) 2,
      ← Real.rpow_mul hA0]
    norm_num
  have hD20 : 0 ≤ d.D₂ := by
    unfold ShortOrderedData.D₂ Path.replicaMoment
    exact integral_nonneg fun _ => integral_nonneg fun _ =>
      pow_nonneg (abs_nonneg _) _
  have hD2 : d.D₂ ≤ (k:ℝ) * d.x.r^2 * d.x.A^(-(2/3:ℝ)) :=
    hG.bounds.replica.2
  have hAexp : d.x.A^(1/125:ℝ) * d.x.A^(-(2/3:ℝ)) ≤
      d.x.A^(-(3/100:ℝ)) := by
    rw [← Real.rpow_add hApos]
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hprincipal : d.H^2 * d.D₂ ≤
      (k:ℝ) * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by
    calc d.H^2 * d.D₂ ≤ d.H^2 * ((k:ℝ) * d.x.r^2 * d.x.A^(-(2/3:ℝ))) :=
          mul_le_mul_of_nonneg_left hD2 (sq_nonneg d.H)
      _ = ((k:ℝ) * d.x.r^2 * d.x.r^2) *
            (d.x.A^(1/125:ℝ) * d.x.A^(-(2/3:ℝ))) := by rw [hHsq]; ring
      _ ≤ ((k:ℝ) * d.x.r^2 * d.x.r^2) * d.x.A^(-(3/100:ℝ)) :=
          mul_le_mul_of_nonneg_left hAexp
            (mul_nonneg (mul_nonneg hk0 (sq_nonneg d.x.r)) (sq_nonneg d.x.r))
      _ = (k:ℝ) * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by ring
  have hcut0 : 0 ≤ d.cut := by
    dsimp [ShortOrderedData.cut]
    positivity
  have hcut1 : d.cut ≤ 1 := by
    dsimp [ShortOrderedData.cut]
    exact Real.rpow_le_one hr0 hr1 (by norm_num)
  have hpowcut : d.cut^(a-2) ≤ 1 := pow_le_one₀ hcut0 hcut1
  have hnotone : a ≠ 1 := by
    have haa := Finset.mem_Icc.mp ha
    omega
  have hprice : d.price k a ≤ (d.W k)^5 * d.H^2 * d.D₂ := by
    unfold ShortOrderedData.price
    rw [ite_eq_right hnotone]
    have hsmall : d.cut^(a-2) * d.D₂ ≤ d.D₂ :=
      mul_le_of_le_one_left hD20 hpowcut
    exact mul_le_mul_of_nonneg_left hsmall
      (mul_nonneg (pow_nonneg hW0 5) (sq_nonneg d.H))
  have hsmall : d.H * d.x.r^10 ≤ d.x.r^4 * d.x.A^(-(3/100:ℝ)) := by
    have hcap : d.x.A ≤ d.x.r^(-(7/20:ℝ)) := by
      change d.x.O.ρ / hardStart d.x.O.N ≤ (radius d.x.O.N)^(-(7/20:ℝ))
      simpa [d.x.time.1] using d.x.cap
    have hrA := radius_cut_power d.x.r d.x.A hr hr1 hA1 hcap
    have hsplit : d.x.A^(1/250:ℝ) =
        d.x.A^(-(3/100:ℝ)) * d.x.A^(17/500:ℝ) := by
      rw [← Real.rpow_add hApos]
      norm_num
    have htarget0 : 0 ≤ d.x.r^4 * d.x.A^(-(3/100:ℝ)) := by positivity
    calc d.H * d.x.r^10 =
          (d.x.r^4 * d.x.A^(-(3/100:ℝ))) *
            (d.x.r^7 * d.x.A^(17/500:ℝ)) := by rw [hH, hsplit]; ring
      _ ≤ (d.x.r^4 * d.x.A^(-(3/100:ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hrA htarget0
      _ = d.x.r^4 * d.x.A^(-(3/100:ℝ)) := by ring
  have hprincipal_scaled :
      (k:ℝ)^12 * ((d.W k)^5 * d.H^2 * d.D₂) ≤
        (d.W k)^18 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by
    have hkpow : (k:ℝ)^13 ≤ (d.W k)^13 := pow_mono_base hk0 hkW 13
    have hcoef : (k:ℝ)^13 * (d.W k)^5 ≤ (d.W k)^18 := by
      calc (k:ℝ)^13 * (d.W k)^5 ≤ (d.W k)^13 * (d.W k)^5 :=
            mul_le_mul_of_nonneg_right hkpow (pow_nonneg hW0 5)
        _ = (d.W k)^18 := by rw [← pow_add]
    have hT0 : 0 ≤ d.x.r^4 * d.x.A^(-(3/100:ℝ)) := by positivity
    calc (k:ℝ)^12 * ((d.W k)^5 * d.H^2 * d.D₂)
        = ((k:ℝ)^12 * (d.W k)^5) * (d.H^2 * d.D₂) := by ring
      _ ≤ ((k:ℝ)^12 * (d.W k)^5) *
          ((k:ℝ) * (d.x.r^4 * d.x.A^(-(3/100:ℝ)))) :=
          mul_le_mul_of_nonneg_left hprincipal
            (mul_nonneg (pow_nonneg hk0 12) (pow_nonneg hW0 5))
      _ = ((k:ℝ)^13 * (d.W k)^5) *
          (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by ring
      _ ≤ (d.W k)^18 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) :=
          mul_le_mul_of_nonneg_right hcoef hT0
  have h12 : (k:ℝ)^12 ≤ (d.W k)^12 := pow_mono_base hk0 hkW 12
  have htiny_scaled :
      (k:ℝ)^12 * ((d.W k)^5 * d.H * d.x.r^10) ≤
        (d.W k)^17 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by
    have hcoef : (k:ℝ)^12 * (d.W k)^5 ≤ (d.W k)^17 := by
      calc (k:ℝ)^12 * (d.W k)^5 ≤ (d.W k)^12 * (d.W k)^5 :=
            mul_le_mul_of_nonneg_right h12 (pow_nonneg hW0 5)
        _ = (d.W k)^17 := by rw [← pow_add]
    have ht0 : 0 ≤ d.H * d.x.r^10 := mul_nonneg hH0 (pow_nonneg hr0 10)
    calc (k:ℝ)^12 * ((d.W k)^5 * d.H * d.x.r^10)
        = ((k:ℝ)^12 * (d.W k)^5) * (d.H * d.x.r^10) := by ring
      _ ≤ ((d.W k)^17) * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) :=
          le_trans
            (mul_le_mul_of_nonneg_right hcoef ht0)
            (mul_le_mul_of_nonneg_left hsmall (pow_nonneg hW0 17))
  have herr : d.err k a ≤
      (d.W k)^5 * d.H^2 * d.D₂ + (d.W k)^5 * d.H * d.x.r^10 := by
    unfold ShortOrderedData.err
    exact add_le_add_left hprice _
  have hmain_nonneg : 0 ≤ (k:ℝ)^12 := pow_nonneg hk0 12
  calc (k:ℝ)^12 * d.err k a
      ≤ (k:ℝ)^12 *
          ((d.W k)^5 * d.H^2 * d.D₂ + (d.W k)^5 * d.H * d.x.r^10) :=
          mul_le_mul_of_nonneg_left herr hmain_nonneg
    _ = (k:ℝ)^12 * ((d.W k)^5 * d.H^2 * d.D₂) +
          (k:ℝ)^12 * ((d.W k)^5 * d.H * d.x.r^10) := by ring
    _ ≤ (d.W k)^18 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) +
          (d.W k)^17 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) :=
          add_le_add hprincipal_scaled htiny_scaled

private theorem high_budget_fit {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hG : d.Good k) :
    (k:ℝ)^12 * d.err k 3 + (k:ℝ)^12 * d.err k 4 +
      4 * ((d.W k)^25 * d.H / d.x.M) ≤ d.budget k := by
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hklarge : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hG.geom.large
  have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hA0 : 0 ≤ d.x.A := le_trans zero_le_one hA1
  have hr0 : 0 ≤ d.x.r := (radius_pos d.x.D.positiveSize).le
  have hH : d.H = d.x.r * d.x.A^(1/250:ℝ) := rfl
  have hH0 : 0 ≤ d.H := by rw [hH]; positivity
  have hM : 0 < d.x.M := by
    have hN : 0 < (d.x.D.N:ℝ) := by exact_mod_cast d.x.D.positiveSize
    exact mul_pos hN (mul_pos (pow_pos d.x.D.positiveBeta 2) d.f.ht.1)
  have hW0 : 0 ≤ d.W k := by
    have hL : 1 ≤ d.L := by
      dsimp [ShortOrderedData.L]
      linarith [Real.log_nonneg hA1]
    exact le_trans hk0 (le_mul_of_one_le_right hk0 hL)
  have hL : 1 ≤ d.L := by
    dsimp [ShortOrderedData.L]
    linarith [Real.log_nonneg hA1]
  have hkW : (k:ℝ) ≤ d.W k := le_mul_of_one_le_right hk0 hL
  have hW1 : 1 ≤ d.W k := by
    have hk1 : 1 ≤ (k:ℝ) := by linarith
    exact le_trans hk1 hkW
  have hW2 : (2:ℝ) ≤ d.W k := by
    have hk2 : (2:ℝ) ≤ (k:ℝ) := by linarith
    exact le_trans hk2 hkW
  have hW17 : (d.W k)^17 ≤ (d.W k)^18 :=
    pow_le_pow_right₀ hW1 (by norm_num)
  have hW22 : (4:ℝ) ≤ (d.W k)^22 := by
    have hp := pow_mono_base (by norm_num : (0:ℝ) ≤ 2) hW2 22
    have hfour : (4:ℝ) ≤ (2:ℝ)^22 := by norm_num
    exact le_trans hfour hp
  have hcoeffErr : 2 * (d.W k)^18 + 2 * (d.W k)^17 ≤ (d.W k)^40 := by
    have hmul := mul_le_mul_of_nonneg_left hW22 (pow_nonneg hW0 18)
    have heq : (d.W k)^18 * (d.W k)^22 = (d.W k)^40 := by rw [← pow_add]
    rw [heq] at hmul
    have hsum : 2 * (d.W k)^18 + 2 * (d.W k)^17 ≤ 4 * (d.W k)^18 := by nlinarith
    linarith
  have hW15 : (4:ℝ) ≤ (d.W k)^15 := by
    have hp := pow_mono_base (by norm_num : (0:ℝ) ≤ 2) hW2 15
    have hfour : (4:ℝ) ≤ (2:ℝ)^15 := by norm_num
    exact le_trans hfour hp
  have hcoeffTaylor : 4 * (d.W k)^25 ≤ (d.W k)^40 := by
    have hmul := mul_le_mul_of_nonneg_left hW15 (pow_nonneg hW0 25)
    have heq : (d.W k)^25 * (d.W k)^15 = (d.W k)^40 := by rw [← pow_add]
    rw [heq] at hmul
    linarith
  have hT0 : 0 ≤ d.x.r^4 * d.x.A^(-(3/100:ℝ)) := by positivity
  have hHM : 0 ≤ d.H / d.x.M := div_nonneg hH0 hM.le
  have hIV : 0 ≤ integratedVariance d.D d.x.η := by
    have hv := hG.bounds.var false
    exact le_trans (UpperFlank.listAbs_nonneg _ _) hv.2
  have hb0 : 0 ≤ d.x.b₀ := by
    dsimp [ShortCase.b₀]
    positivity
  have hgoal : d.x.r^4 * d.x.A^(-(3/100:ℝ)) + d.H / d.x.M ≤ d.goal := by
    dsimp [ShortOrderedData.goal]
    have hterm : 0 ≤ d.x.b₀ * d.H * integratedVariance d.D d.x.η :=
      mul_nonneg (mul_nonneg hb0 hH0) hIV
    linarith
  have hE3 := high_error_bound d k 3 hG (by norm_num)
  have hE4 := high_error_bound d k 4 hG (by norm_num)
  have hsumErr : (k:ℝ)^12 * d.err k 3 + (k:ℝ)^12 * d.err k 4 ≤
      (2 * (d.W k)^18 + 2 * (d.W k)^17) *
        (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by
    nlinarith
  have hsumErr' : (k:ℝ)^12 * d.err k 3 + (k:ℝ)^12 * d.err k 4 ≤
      (d.W k)^40 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := by
    calc _ ≤ (2 * (d.W k)^18 + 2 * (d.W k)^17) *
          (d.x.r^4 * d.x.A^(-(3/100:ℝ))) := hsumErr
      _ ≤ (d.W k)^40 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeffErr hT0
  have hTaylor : 4 * ((d.W k)^25 * d.H / d.x.M) ≤
      (d.W k)^40 * (d.H / d.x.M) := by
    have heq : 4 * ((d.W k)^25 * d.H / d.x.M) =
        (4 * (d.W k)^25) * (d.H / d.x.M) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoeffTaylor hHM
  have hbudgetEq : d.budget k =
      (d.W k)^40 * d.goal := rfl
  calc (k:ℝ)^12 * d.err k 3 + (k:ℝ)^12 * d.err k 4 +
        4 * ((d.W k)^25 * d.H / d.x.M)
      ≤ (d.W k)^40 * (d.x.r^4 * d.x.A^(-(3/100:ℝ))) +
          (d.W k)^40 * (d.H / d.x.M) := add_le_add hsumErr' hTaylor
    _ = (d.W k)^40 * (d.x.r^4 * d.x.A^(-(3/100:ℝ)) + d.H / d.x.M) := by ring
    _ ≤ (d.W k)^40 * d.goal :=
        mul_le_mul_of_nonneg_left hgoal (pow_nonneg hW0 40)
    _ = d.budget k := hbudgetEq.symm

public theorem ShortOrderedHighPay : SKSharp.ShortOrderedHighPayStatement := by
  unfold ShortOrderedHighPayStatement ShortOrderedAlong
  intro s
  refine Filter.eventually_atTop.2 ⟨100000, ?_⟩
  intro k hk
  refine Filter.eventually_atTop.2 ⟨0, ?_⟩
  intro n _hn d _hkA hG hT
  have h3 := degree_cost d k 3 hT (by norm_num)
  have h4 := degree_cost d k 4 hT (by norm_num)
  have hsum := cost_add' d h3 h4
  have hhigh : d.Cost (shortOrderedDiff d.high)
      ((k:ℝ)^12 * d.err k 3 + (k:ℝ)^12 * d.err k 4 +
        4 * ((d.W k)^25 * d.H / d.x.M)) := by
    apply cost_congr' d hsum (le_of_eq (by ring))
    intro z
    simp only [shortOrderedDiff, ShortOrderedData.high]
    simp [ShortOrderedData.taylor]
    ring
  exact cost_congr' d hhigh (high_budget_fit d k hG) (fun _ => rfl)

end SKSharp.Short.Proofs
