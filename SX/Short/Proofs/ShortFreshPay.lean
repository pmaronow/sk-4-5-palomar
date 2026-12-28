module
public import SX.Short.Statements.Higher

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private lemma cost_sub_bound {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (F G : Z → ℝ) (c d : ℝ)
    (hF : Integrable F χ ∧ ∫ z, |F z| ∂χ ≤ c)
    (hG : Integrable G χ ∧ ∫ z, |G z| ∂χ ≤ d) :
    Integrable (fun z => F z - G z) χ ∧ ∫ z, |F z - G z| ∂χ ≤ c + d := by
  refine ⟨hF.1.sub hG.1, ?_⟩
  have hle : ∫ z, |F z - G z| ∂χ ≤ ∫ z, (|F z| + |G z|) ∂χ :=
    integral_mono (hF.1.sub hG.1).abs (hF.1.abs.add hG.1.abs) (fun z => by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (F z) (-G z))
  rw [integral_add hF.1.abs hG.1.abs] at hle
  linarith [hF.2, hG.2]

private lemma cost_add_bound {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (F G : Z → ℝ) (c d : ℝ)
    (hF : Integrable F χ ∧ ∫ z, |F z| ∂χ ≤ c)
    (hG : Integrable G χ ∧ ∫ z, |G z| ∂χ ≤ d) :
    Integrable (fun z => F z + G z) χ ∧ ∫ z, |F z + G z| ∂χ ≤ c + d := by
  refine ⟨hF.1.add hG.1, ?_⟩
  have hle : ∫ z, |F z + G z| ∂χ ≤ ∫ z, (|F z| + |G z|) ∂χ :=
    integral_mono (hF.1.add hG.1).abs (hF.1.abs.add hG.1.abs)
      (fun z => abs_add_le (F z) (G z))
  rw [integral_add hF.1.abs hG.1.abs] at hle
  linarith [hF.2, hG.2]

private lemma clip_prod_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ r^(-(1/200:ℝ)) * (r^(3/100:ℝ))^m * r^(199/200:ℝ) ∧
    r^(-(1/200:ℝ)) * (r^(3/100:ℝ))^m * r^(199/200:ℝ) ≤ r := by
  have hpow : (r^(3/100:ℝ))^m = r^((3/100:ℝ)*(m:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
  have hprod : r^(-(1/200:ℝ)) * (r^(3/100:ℝ))^m * r^(199/200:ℝ)
      = r^(-(1/200:ℝ) + (3/100:ℝ)*(m:ℝ) + 199/200) := by
    rw [hpow, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hE : (1:ℝ) ≤ -(1/200:ℝ) + (3/100:ℝ)*(m:ℝ) + 199/200 := by linarith
  have hnn : 0 ≤ r^(-(1/200:ℝ)) * (r^(3/100:ℝ))^m * r^(199/200:ℝ) := by positivity
  refine ⟨hnn, ?_⟩
  rw [hprod]
  calc r^(-(1/200:ℝ) + (3/100:ℝ)*(m:ℝ) + 199/200) ≤ r^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hE
    _ = r := Real.rpow_one r

public theorem ShortFreshPay : SKSharp.ShortFreshPayStatement := by
  unfold SKSharp.ShortFreshPayStatement SKSharp.ShortThen
  intro Z _ s a
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (2*(1+(a:ℝ))*s.β^2) (by norm_num : (1:ℝ) < 2)
  refine Filter.eventually_atTop.2 ⟨a + n0, fun k hk => ?_⟩
  refine Filter.Eventually.of_forall (fun n x _ u _ f w _ hP => ?_)
  obtain ⟨hSup, hScr, hVar⟩ := hP
  have hS : x.Support Z a := hSup
  have hScr' : u.ScreenCost f w a := hScr
  have hVar' : u.Variation f w a := hVar
  have hV : SKSharp.shortFreeVariance x.D ≤ (a:ℝ) * x.star^2 := (show x.global a from hS.1).2

  have hN : x.D.N = n := x.time.1
  have hβ : x.D.β = s.β := x.time.2.1
  have hpos : 0 < x.D.N := by have := x.size; omega
  have hr0 : 0 < x.r := SKSharp.radius_pos hpos
  have hr1 : x.r ≤ 1 := SKSharp.radius_le hpos
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hM : x.M = x.D.β^2 * x.A / x.r^3 :=
    SKSharp.UpperFlank.physical_clockMass (D := x.D) hpos rfl
  have hstar : x.star^2 ≤ x.r^2 := by
    have e : x.star = x.r * x.A^(-(1/3:ℝ)) := rfl
    rw [e, mul_pow]
    have ht1 : x.A^(-(1/3:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by norm_num)
    have hsq : (x.A^(-(1/3:ℝ)))^2 ≤ 1 := by
      have ht0 : 0 ≤ x.A^(-(1/3:ℝ)) := Real.rpow_nonneg (by linarith) _
      nlinarith
    exact mul_le_of_le_one_right (sq_nonneg _) hsq

  have hthr : 2*(1+(a:ℝ))*s.β^2 * SKSharp.Sides.price w.length a
      ≤ (2:ℝ)^(k*(w.length+1)^2) := by
    have hexp : a*(w.length+1)^2 + n0 ≤ k*(w.length+1)^2 := by
      have h1 : (a+n0)*(w.length+1)^2 ≤ k*(w.length+1)^2 := Nat.mul_le_mul_right _ hk
      have h2 : n0 ≤ n0*(w.length+1)^2 := by
        have hq : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      nlinarith
    unfold SKSharp.Sides.price
    calc 2*(1+(a:ℝ))*s.β^2 * (2:ℝ)^(a*(w.length+1)^2)
        ≤ (2:ℝ)^n0 * (2:ℝ)^(a*(w.length+1)^2) :=
          mul_le_mul_of_nonneg_right hn0.le (by positivity)
      _ = (2:ℝ)^(a*(w.length+1)^2 + n0) := by rw [pow_add, mul_comm]
      _ ≤ (2:ℝ)^(k*(w.length+1)^2) := pow_le_pow_right₀ (by norm_num) hexp
  have hP0 : 0 < SKSharp.Sides.price w.length a := SKSharp.Sides.price_pos _ _

  show ∀ a' ∈ Finset.Icc 3 4, u.Cost (fun z => u.fresh f w true z a' - u.fresh f w false z a')
    (u.rate w k 10)
  intro a' ha
  have hmem := Finset.mem_Icc.mp ha
  have hm : 1 ≤ a' - 2 := by omega
  have hScrT := hScr' a' ha true
  have hScrF := hScr' a' ha false
  have hVa := hVar' a' ha
  have hfun : (fun z => u.fresh f w true z a' - u.fresh f w false z a') =
      fun z => ((u.fresh f w true z a' - u.boundedFresh f w a' true z)
        - (u.fresh f w false z a' - u.boundedFresh f w a' false z))
        + (u.boundedFresh f w a' true z - u.boundedFresh f w a' false z) := by
    funext z; ring
  rw [hfun]
  obtain ⟨hI1, hA1'⟩ := cost_sub_bound u.χ
    (fun z => u.fresh f w true z a' - u.boundedFresh f w a' true z)
    (fun z => u.fresh f w false z a' - u.boundedFresh f w a' false z)
    _ _ hScrT hScrF
  obtain ⟨hI2, hA2'⟩ := cost_add_bound u.χ _ _ _ _ ⟨hI1, hA1'⟩ hVa
  refine ⟨hI2, hA2'.trans ?_⟩

  set P := SKSharp.Sides.price w.length a with hPdef
  set r := x.r with hrdef
  set ℓ : ℝ := (a:ℝ) with hℓdef
  have hℓ0 : 0 ≤ ℓ := by positivity
  obtain ⟨hcl0, hcl1⟩ := clip_prod_le hr0 hr1 hm
  have hcS : P * x.oldClip * x.newClip^(a'-2) * (2*x.reach) ≤ P * (2 * r) := by
    have e : P * x.oldClip * x.newClip^(a'-2) * (2*x.reach)
        = P * (2 * (x.oldClip * x.newClip^(a'-2) * x.reach)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [hcl1]) hP0.le
  have hcnn : 0 ≤ P * x.oldClip * x.newClip^(a'-2) * (2*x.reach) := by
    have e : P * x.oldClip * x.newClip^(a'-2) * (2*x.reach)
        = P * (2 * (x.oldClip * x.newClip^(a'-2) * x.reach)) := by ring
    rw [e]
    exact mul_nonneg hP0.le (by linarith [hcl0])
  have hV' : SKSharp.shortFreeVariance x.D ≤ ℓ * r^2 :=
    hV.trans (mul_le_mul_of_nonneg_left hstar hℓ0)
  have hS2 : P * x.oldClip * x.newClip^(a'-2) * (2*x.reach) * SKSharp.shortFreeVariance x.D
      ≤ P * (2 * r) * (ℓ * r^2) :=
    (mul_le_mul_of_nonneg_left hV' hcnn).trans
      (mul_le_mul_of_nonneg_right hcS (by positivity))
  have hS1 : P * r^8 ≤ P * r^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by norm_num)) hP0.le
  have hsum : (P * r^8 + P * r^8) + P * x.oldClip * x.newClip^(a'-2) * (2*x.reach)
      * SKSharp.shortFreeVariance x.D ≤ 2 * P * (1 + ℓ) * r^3 := by
    have e : P * (2 * r) * (ℓ * r^2) = 2 * ℓ * P * r^3 := by ring
    nlinarith [hS1, hS2, e]

  show _ ≤ (2:ℝ)^(k*(w.length+1)^2) * ((u.j:ℝ)+1)^120 * x.A^10 / x.M
  rw [hM, hβ]
  have hK0 : 0 ≤ (2:ℝ)^(k*(w.length+1)^2) := by positivity
  have hJ : 1 ≤ ((u.j:ℝ)+1)^120 := one_le_pow₀ (by linarith [(Nat.cast_nonneg u.j : (0:ℝ) ≤ u.j)])
  have hA10 : x.A ≤ x.A^10 := le_self_pow₀ hA1 (by norm_num)
  have hβ0 : 0 < s.β := by linarith [s.beta]
  have hr3 : 0 < r^3 := pow_pos hr0 3
  have hden : 0 < s.β^2 * x.A / r^3 := div_pos (mul_pos (pow_pos hβ0 2) hA0) hr3
  rw [le_div_iff₀ hden]
  have hT : 2 * P * (1 + ℓ) * r^3 * (s.β^2 * x.A / r^3)
      = 2 * P * (1 + ℓ) * s.β^2 * x.A := by
    rw [mul_div_assoc', div_eq_iff hr3.ne']
    ring
  have hJA : x.A ≤ ((u.j:ℝ)+1)^120 * x.A^10 := by
    have := mul_le_mul_of_nonneg_right hJ (pow_nonneg hA0.le 10)
    linarith [hA10]
  calc (P * r^8 + P * r^8 + P * x.oldClip * x.newClip^(a'-2) * (2*x.reach)
        * SKSharp.shortFreeVariance x.D) * (s.β^2 * x.A / r^3)
      ≤ (2 * P * (1 + ℓ) * r^3) * (s.β^2 * x.A / r^3) :=
        mul_le_mul_of_nonneg_right hsum hden.le
    _ = 2 * P * (1 + ℓ) * s.β^2 * x.A := hT
    _ = (2 * (1 + ℓ) * s.β^2 * P) * x.A := by ring
    _ ≤ (2:ℝ)^(k*(w.length+1)^2) * x.A :=
        mul_le_mul_of_nonneg_right hthr hA0.le
    _ ≤ (2:ℝ)^(k*(w.length+1)^2) * (((u.j:ℝ)+1)^120 * x.A^10) :=
        mul_le_mul_of_nonneg_left hJA hK0
    _ = (2:ℝ)^(k*(w.length+1)^2) * ((u.j:ℝ)+1)^120 * x.A^10 := by ring

end SKSharp.Short.Proofs
