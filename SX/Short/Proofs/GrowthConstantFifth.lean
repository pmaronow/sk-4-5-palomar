module
public import SX.Short.Statements.GrowthCut
public import SitesFrameFifth

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper FourPapersCommon FiniteTerminalGenealogy
open scoped Classical ENNReal Topology

namespace SKSharp.Short.Proofs

noncomputable section

private lemma nat_exp_aux (d t k : ℕ) (ht : 1 ≤ t) (hk : 5 + d ≤ k) :
    d + 5 * t ≤ k * t ^ 2 := by
  have h2 : (5 + d) * t ≤ k * t := Nat.mul_le_mul_right t hk
  have h3 : d ≤ d * t := Nat.le_mul_of_pos_right d ht
  have h4 : k * t ≤ k * t ^ 2 := Nat.mul_le_mul_left k (by nlinarith)
  nlinarith

private lemma price_absorb (β : ℝ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ m h : ℕ, h ≤ m + 2 →
    SKSharp.Heat.Sites.frameFactor (3 * h + 3) * ((h : ℝ) + 1 + β ^ 2 / 2) ≤
      (2 : ℝ) ^ (k * (m + 1) ^ 2) := by
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = 39204 * (3 + β ^ 2 / 2) := ⟨_, rfl⟩
  refine ⟨5 + ⌈C0⌉₊, fun k hk m h hh => ?_⟩
  have hd : C0 ≤ (2:ℝ) ^ ⌈C0⌉₊ := by
    have h1 : ((⌈C0⌉₊ : ℕ) : ℝ) ≤ (2:ℝ) ^ ⌈C0⌉₊ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌈C0⌉₊)).le
    exact (Nat.le_ceil C0).trans h1
  have ht : 1 ≤ m + 1 := by omega
  have hpow : (m + 1) ^ 5 ≤ 2 ^ (5 * (m + 1)) := by
    have h1 := Nat.lt_two_pow_self (n := m + 1)
    calc (m + 1) ^ 5 ≤ (2 ^ (m + 1)) ^ 5 := Nat.pow_le_pow_left h1.le 5
      _ = 2 ^ (5 * (m + 1)) := by rw [← pow_mul, mul_comm]
  have hexp : ⌈C0⌉₊ + 5 * (m + 1) ≤ k * (m + 1) ^ 2 :=
    nat_exp_aux _ _ _ ht (by omega)
  have hpow' : ((m : ℝ) + 1) ^ 5 ≤ (2 : ℝ) ^ (5 * (m + 1)) := by exact_mod_cast hpow
  have hm : (h : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hh
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hβ : 0 ≤ β ^ 2 / 2 := by positivity
  have hL0 : (0 : ℝ) ≤ 3 * (h : ℝ) + 3 := by positivity
  have hL9 : 3 * (h : ℝ) + 3 ≤ 9 * ((m : ℝ) + 1) := by linarith
  have hL11 : 3 * (h : ℝ) + 3 + 2 ≤ 11 * ((m : ℝ) + 1) := by linarith
  have hF : SKSharp.Heat.Sites.frameFactor (3 * h + 3) ≤ 39204 * ((m : ℝ) + 1) ^ 4 := by
    unfold SKSharp.Heat.Sites.frameFactor
    push_cast
    calc 4 * (3 * (h : ℝ) + 3) ^ 2 * (3 * (h : ℝ) + 3 + 2) ^ 2
        ≤ 4 * (9 * ((m : ℝ) + 1)) ^ 2 * (11 * ((m : ℝ) + 1)) ^ 2 := by
          gcongr
      _ = 39204 * ((m : ℝ) + 1) ^ 4 := by ring
  have hG : (h : ℝ) + 1 + β ^ 2 / 2 ≤ (3 + β ^ 2 / 2) * ((m : ℝ) + 1) := by
    have := mul_nonneg hβ hm0
    nlinarith
  have hF0 : 0 ≤ SKSharp.Heat.Sites.frameFactor (3 * h + 3) := by
    unfold SKSharp.Heat.Sites.frameFactor
    positivity
  have hG0 : 0 ≤ (h : ℝ) + 1 + β ^ 2 / 2 := by positivity
  calc SKSharp.Heat.Sites.frameFactor (3 * h + 3) * ((h : ℝ) + 1 + β ^ 2 / 2)
      ≤ (39204 * ((m : ℝ) + 1) ^ 4) * ((3 + β ^ 2 / 2) * ((m : ℝ) + 1)) :=
        mul_le_mul hF hG hG0 (by positivity)
    _ = C0 * ((m : ℝ) + 1) ^ 5 := by rw [hC0]; ring
    _ ≤ (2:ℝ) ^ ⌈C0⌉₊ * (2 : ℝ) ^ (5 * (m + 1)) :=
        mul_le_mul hd hpow' (by positivity) (by positivity)
    _ = (2:ℝ) ^ (⌈C0⌉₊ + 5 * (m + 1)) := (pow_add _ _ _).symm
    _ ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

private lemma dirac_le {f : Unit → ℝ} {C : ℝ}
    (h : SKSharp.Moving.Majorant (Measure.dirac ()) f C) : f () ≤ C := by
  obtain ⟨g, -, hgC, hg⟩ := h
  have h1 : ∀ᵐ z ∂(Measure.dirac ()), f z ≤ g z := hg.mono fun z hz => hz.2
  have h2 : f () ≤ g () := by simpa using h1
  rw [integral_dirac] at hgC
  linarith

public theorem GrowthConstantFifth : SKSharp.GrowthConstantFifthStatement := by
  unfold SKSharp.GrowthConstantFifthStatement SKSharp.GrowthNext
  intro p j
  obtain ⟨K, hK⟩ := price_absorb p.β
  refine Filter.eventually_atTop.2 ⟨K, fun k hk => Filter.Eventually.of_forall fun N R hF => ?_⟩
  obtain ⟨hB, hFr, hTr⟩ := hF
  obtain ⟨⟨hS, -⟩, -⟩ := hB
  have hS' := hS
  unfold SKSharp.growthScales at hS'
  obtain ⟨-, hDN, -, hρD, -, hr0, hr1, -, -, -, -, hM0, hMdef, -, -, -, hν, -, -⟩ := hS'
  obtain ⟨δ, hδ, hTail, hmt, hpt, hpaid⟩ := hTr
  unfold SKSharp.growthConstantFifth
  intro w y hy he i
  have h2N : 2 ≤ R.D.N := by
    have := w.hn
    rw [w.hN]
    omega
  have hF := hFr w y hy he
  have hHS : SKUpper.hardStart R.D.N = R.r ^ 2 := rfl
  have hr2ne : R.r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
  have hr3ne : R.r ^ 3 ≠ 0 := pow_ne_zero 3 hr0.ne'
  have hAr : R.A * R.r ^ 2 = R.D.ρ := by
    show R.D.ρ / SKUpper.hardStart R.D.N * R.r ^ 2 = R.D.ρ
    rw [hHS]
    exact div_mul_cancel₀ _ hr2ne
  have hMr5 : R.M * R.r ^ 5 = p.β ^ 2 * (R.A * R.r ^ 2) := by
    rw [hMdef]
    field_simp
  have hMr : R.M * R.r ^ 5 ≤ p.β ^ 2 / 2 := by
    rw [hMr5, hAr, hρD]
    have := mul_le_mul_of_nonneg_left R.half (sq_nonneg p.β)
    linarith
  have hr14 : R.r ^ 14 ≤ R.r ^ (11 / 400 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num : (11 / 400 : ℝ) ≤ 14)
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hr19M : R.r ^ 19 * R.M ≤ p.β ^ 2 / 2 * R.r ^ (11 / 400 : ℝ) := by
    calc R.r ^ 19 * R.M = R.r ^ 14 * (R.M * R.r ^ 5) := by ring
      _ ≤ R.r ^ (11 / 400 : ℝ) * (p.β ^ 2 / 2) :=
          mul_le_mul hr14 hMr (by positivity) (Real.rpow_nonneg hr0.le _)
      _ = p.β ^ 2 / 2 * R.r ^ (11 / 400 : ℝ) := mul_comm _ _
  have hr19 : R.r ^ 19 ≤ p.β ^ 2 / 2 * (R.r ^ (11 / 400 : ℝ) / R.M) := by
    rw [← mul_div_assoc, le_div_iff₀ hM0]
    exact hr19M
  have hW0 : 0 ≤ R.r ^ (-(1 / 400 : ℝ)) / R.M :=
    div_nonneg (Real.rpow_nonneg hr0.le _) hM0.le
  have hT : R.r ^ (3 / 100 : ℝ) * (R.r ^ (-(1 / 400 : ℝ)) / R.M) = R.r ^ (11 / 400 : ℝ) / R.M := by
    rw [← mul_div_assoc, ← Real.rpow_add hr0]
    norm_num
  have hKm : ∀ᵐ _z ∂(Measure.dirac ()),
      SKSharp.Path.replicaMoment R.D (w.markAt y none) 1 (2 * 0) ≤ 1 := by
    refine ae_of_all _ fun _ => ?_
    have : IsProbabilityMeasure (SKUpper.replicaLaw R.D (w.markAt y none)) :=
      vectorConditionalReplicaLaw_probability ..
    simp [SKSharp.Path.replicaMoment]
  have hh : ∀ j' : Option (Fin w.h), SKSharp.Moving.Majorant (Measure.dirac ())
      (fun _ => SKSharp.Heat.Spine.singletonPaid R.D w.ht.1 (w.markAt y none) (w.markAt y j')
        1 0 1 ((SKSharp.GrowthInput.num (p := p) 8 * R.W) ^ 8))
      (R.r ^ (-(1 / 400 : ℝ)) / R.M) := by
    intro j'
    refine ⟨fun _ => R.r ^ (-(1 / 400 : ℝ)) / R.M, integrable_const _, ?_,
      ae_of_all _ fun _ => ⟨?_, ?_⟩⟩
    · simp
    · exact hW0
    · dsimp only
      rw [SKSharp.Heat.Spine.singletonPaid_zero R.D h2N w.ht.1]
      exact hpaid
  have hMaj := SKSharp.Heat.Sites.frame_fifth R.D w.hn w.hN w.ht w.hc hν hF i none one_pos 0
    zero_le_one hδ (pow_nonneg hr0.le 20) hTail hKm hh
  have hcard : ((Fintype.card (Option (Fin w.h)) : ℕ) : ℝ) = (w.h : ℝ) + 1 := by
    simp [Fintype.card_option]
  have hreal : (Measure.dirac ()).real univ = 1 := by simp
  have hmt0 : 0 ≤ SKSharp.Heat.Sites.markThreshold R.D δ :=
    mul_nonneg w.hc.2.1.le (add_nonneg hδ (by positivity))
  refine le_trans (le_of_eq ?_) (le_trans (dirac_le hMaj) ?_)
  · unfold SKSharp.Heat.Sites.singlePrice
    congr 1
    funext v
    simp [SKSharp.Heat.Spine.localOldRestPower]
  · rw [hcard, hreal, mul_one]
    have e1 : SKSharp.Heat.Sites.markThreshold R.D δ * (((w.h : ℝ) + 1) * (R.r ^ (-(1 / 400 : ℝ)) / R.M))
        ≤ R.r ^ (3 / 100 : ℝ) * (((w.h : ℝ) + 1) * (R.r ^ (-(1 / 400 : ℝ)) / R.M)) :=
      mul_le_mul_of_nonneg_right hmt (mul_nonneg (by positivity) hW0)
    have e2 : SKSharp.Heat.Sites.priceTail R.D 1 0 (R.r ^ 20) ≤ p.β ^ 2 / 2 * (R.r ^ (11 / 400 : ℝ) / R.M) :=
      hpt.trans hr19
    have hinner : SKSharp.Heat.Sites.markThreshold R.D δ * (((w.h : ℝ) + 1) * (R.r ^ (-(1 / 400 : ℝ)) / R.M))
        + SKSharp.Heat.Sites.priceTail R.D 1 0 (R.r ^ 20)
        ≤ ((w.h : ℝ) + 1 + p.β ^ 2 / 2) * (R.r ^ (11 / 400 : ℝ) / R.M) := by
      have e3 : R.r ^ (3 / 100 : ℝ) * (((w.h : ℝ) + 1) * (R.r ^ (-(1 / 400 : ℝ)) / R.M))
          = ((w.h : ℝ) + 1) * (R.r ^ (11 / 400 : ℝ) / R.M) := by
        rw [← hT]
        ring
      have := add_le_add (e1.trans (le_of_eq e3)) e2
      linarith [this, show ((w.h : ℝ) + 1 + p.β ^ 2 / 2) * (R.r ^ (11 / 400 : ℝ) / R.M)
        = ((w.h : ℝ) + 1) * (R.r ^ (11 / 400 : ℝ) / R.M) + p.β ^ 2 / 2 * (R.r ^ (11 / 400 : ℝ) / R.M) by ring]
    have hle : w.h ≤ R.m + 2 := by
      show R.m + w.seed ≤ R.m + 2
      rcases w.kind with h | ⟨h, -⟩ <;> omega
    have hpk := hK k hk R.m w.h hle
    have hT0 : 0 ≤ R.r ^ (11 / 400 : ℝ) / R.M := div_nonneg (Real.rpow_nonneg hr0.le _) hM0.le
    have hFF : 0 ≤ SKSharp.Heat.Sites.frameFactor (3 * w.h + 3) := by
      unfold SKSharp.Heat.Sites.frameFactor
      positivity
    calc SKSharp.Heat.Sites.frameFactor (3 * w.h + 3) * (SKSharp.Heat.Sites.markThreshold R.D δ *
            (((w.h : ℝ) + 1) * (R.r ^ (-(1 / 400 : ℝ)) / R.M))
          + SKSharp.Heat.Sites.priceTail R.D 1 0 (R.r ^ 20))
        ≤ SKSharp.Heat.Sites.frameFactor (3 * w.h + 3) *
            (((w.h : ℝ) + 1 + p.β ^ 2 / 2) * (R.r ^ (11 / 400 : ℝ) / R.M)) :=
          mul_le_mul_of_nonneg_left hinner hFF
      _ = (SKSharp.Heat.Sites.frameFactor (3 * w.h + 3) * ((w.h : ℝ) + 1 + p.β ^ 2 / 2)) *
            (R.r ^ (11 / 400 : ℝ) / R.M) := by ring
      _ ≤ R.price k * (R.r ^ (11 / 400 : ℝ) / R.M) :=
          mul_le_mul_of_nonneg_right hpk hT0
      _ = R.price k * R.r ^ (11 / 400 : ℝ) / R.M := by ring

end

end SKSharp.Short.Proofs
