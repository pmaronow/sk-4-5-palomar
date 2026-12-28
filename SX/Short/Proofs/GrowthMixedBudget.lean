module
public import SX.Short.Statements.GrowthPartition

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private theorem wmm_congr {T : Type*} [MeasurableSpace T] (D : SKUpper.Trial)
    (χ : Measure T) {q t t' : T → SKUpper.Level} (h : t =ᵐ[χ] t') (W : ℝ) (j : ℕ) :
    SKSharp.UpperFlank.weightedMixedMoment D χ q t W j =
      SKSharp.UpperFlank.weightedMixedMoment D χ q t' W j := by
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by
    unfold SKSharp.Path.law
    infer_instance
  have h' : ∀ᵐ z ∂χ, t z = t' z := h
  have h2 : ∀ᵐ w ∂(χ.prod (SKSharp.Path.law D)), t w.1 = t' w.1 :=
    Measure.quasiMeasurePreserving_fst.ae h'
  unfold SKSharp.UpperFlank.weightedMixedMoment
  apply integral_congr_ae
  filter_upwards [h2] with w hw
  simp only [hw]

set_option maxHeartbeats 1000000 in
public theorem GrowthMixedBudget : SKSharp.GrowthMixedBudgetStatement := by
  unfold SKSharp.GrowthMixedBudgetStatement SKSharp.GrowthNext
  intro p j
  have hT := SKSharp.UpperFlank.trial_fixed_mixed_budget (T := p.T) (β := p.β)
    (top := p.top) (C := p.C) (Q := p.Q) p.hβ p.hC p.hQ p.htop
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt
    (SKSharp.UpperFlank.sharpMixedPrice 8
      (SKSharp.UpperFlank.linkedHighCoefficient p.β p.top p.C 2048))
    (by norm_num : (1:ℝ) < 2)
  have hk : ∀ᶠ k : ℕ in atTop, SKSharp.UpperFlank.sharpMixedPrice 8
      (SKSharp.UpperFlank.linkedHighCoefficient p.β p.top p.C 2048) ≤ (2:ℝ)^k := by
    filter_upwards [eventually_ge_atTop n0] with k hk
    exact hn0.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  filter_upwards [hk] with k hkk
  filter_upwards [hT] with N hN
  intro R hR
  obtain ⟨⟨⟨hS, hRk⟩, -⟩, hMR⟩ := hR
  obtain ⟨-, hND0, -, hρD0, hMT, -, -, hA1, -, -, -, hMpos, -⟩ := hS
  obtain ⟨hνfin, hνle, hνband, hζle, -, hpinζ, -, hMass, -⟩ := hRk
  have hND : R.D.N = N := hND0
  have hρD : R.D.ρ = R.ρ := hρD0

  have hprice : (2:ℝ)^k ≤ R.price k := by
    show (2:ℝ)^k ≤ (2:ℝ)^(k*(R.m+1)^2)
    exact pow_le_pow_right₀ (by norm_num)
      (le_mul_of_one_le_right (Nat.zero_le k) (Nat.one_le_pow _ _ (Nat.succ_pos _)))
  have hS' : SKSharp.UpperFlank.sharpMixedPrice 8
      (SKSharp.UpperFlank.linkedHighCoefficient p.β p.top p.C 2048) ≤ R.price k :=
    hkk.trans hprice

  have hAeq : R.A = R.ρ / SKUpper.hardStart N := by
    show R.D.ρ / SKUpper.hardStart R.D.N = R.ρ / SKUpper.hardStart N
    rw [hND, hρD]
  have hWeq : R.W = SKSharp.UpperFlank.width (SKSharp.radius N) (R.ρ / SKUpper.hardStart N) := by
    show SKSharp.UpperFlank.width (SKSharp.radius R.D.N) (R.D.ρ / SKUpper.hardStart R.D.N) =
      SKSharp.UpperFlank.width (SKSharp.radius N) (R.ρ / SKUpper.hardStart N)
    rw [hND, hρD]
  have hEarly : R.ρ / SKUpper.hardStart N ≤ SKSharp.radius N ^ (-(7/20:ℝ)) := by
    have h := R.early
    rw [hρD, hND] at h
    exact h
  have hhigh : (R.ρ / SKUpper.hardStart N) ^ (-(501/500:ℝ)) ≤ R.v := by
    have h := R.high
    rw [hρD, hND] at h
    exact h
  have hA0 : 0 ≤ R.A := zero_le_one.trans hA1
  intro a ha
  obtain ⟨x, hxm, hxv, hgood, hlink, hmark⟩ := hMR a ha
  have := hνfin
  have := R.ζfin
  have := R.χfin
  have hMK : SKSharp.UpperFlank.weightedMixedMoment R.D R.χ R.q (R.mark a) R.W 2 =
      SKSharp.UpperFlank.weightedMixedMoment R.D R.χ R.q (SKSharp.UpperFlank.rankMark R.ζ 0 ∘ x)
        R.W 2 :=
    wmm_congr R.D R.χ hmark _ _
  have hT2 := hN R.ρ R.hρ R.half R.O R.node R.ordinary R.μ R.pen _ R.cdf R.small hEarly R.v
    hhigh R.low hMT (ν := R.ν) (ζ := R.ζ) hνle
    (by rw [← hAeq]; exact hνband)
    (by rw [← hWeq, ← hAeq]; exact hζle)
    (χ := R.χ) (x := x) (q := R.q) (w := 0) hxm R.list.markMeas hxv R.list.markDom hgood
    (by simpa only [add_zero] using hgood)
    (by rw [← hWeq]; exact hlink)
    (ae_of_ae_map R.list.markMeas.aemeasurable
      ((Measure.absolutelyContinuous_of_le R.list.markDom).ae_le hpinζ))
    hMass
  have hfin : SKSharp.UpperFlank.weightedMixedMoment R.D R.χ R.q
      (SKSharp.UpperFlank.rankMark R.ζ 0 ∘ x) R.W 2 ≤
      SKSharp.UpperFlank.sharpMixedPrice 8
        (SKSharp.UpperFlank.linkedHighCoefficient p.β p.top p.C 2048) *
        R.A ^ (1/200:ℝ) / R.M := by
    rw [hWeq, hAeq]
    exact hT2
  rw [hMK]
  exact hfin.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS' (Real.rpow_nonneg hA0 _)) hMpos.le)

end SKSharp.Short.Proofs
