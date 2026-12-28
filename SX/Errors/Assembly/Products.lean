module
public import SX.Errors.Statements.Products

@[expose] public section

open MeasureTheory Set

namespace SKSharp
noncomputable section
open UpperFlank

theorem errProducts_of_parts (h1 : ErrProductPointwiseStatement)
    (h2 : ErrProductEnvelopeStatement) (h3 : ErrProductArithmeticStatement)
    (h4 : ErrProductDominationStatement) : JointProductStatement := by
  intro K hK p
  refine ⟨5 + 2*⌈K⌉₊ + 4*p, ?_⟩
  intro X _ μ _ j u v ε hε
  dsimp only
  intro hu hv
  obtain ⟨hD, hB⟩ := h2 X μ K p j u (fun i => (hu i).2.2)
  have hm := h4 X μ (fun x => errProductEnvelope j (fun i => u i x))
    (fun x => ∏ i, u i x) (fun x => ∏ i, v i x) _ ε
    (Finset.measurable_prod _ fun i _ => (hu i).1)
    (Finset.measurable_prod _ fun i _ => (hu i).2.1)
    hD (hB.trans (h3 K hK p j))
    (hv.mono fun x hx => h1 j (fun i => u i x) (fun i => v i x) ε hε hx)
  exact hm.2.2

theorem errProductCoefficients_of_parts (hr : ErrProductRecurrenceStatement)
    (hs : ErrProductBlockSumStatement) : ErrProductCoefficientsStatement := by
  intro T X _ μ U z h n D hh hblocks
  exact hs h n D (fun i => chainCoefficient μ U i z)
    (fun i k => ∫ x, chainSuffix U i k z x ∂μ) hh rfl
    (fun i k hi hk => (hblocks i k hi hk).2)
    (hr T X μ U z n (fun i k hi hk => (hblocks i k hi hk).1))

theorem errProductSuffixes_of_parts (hp : JointProductStatement)
    (hr : ErrProductRestrictionStatement) : ErrProductSuffixesStatement := by
  intro K hK p
  obtain ⟨C,hC⟩ := hp K hK p
  refine ⟨C, ?_⟩
  intro T X _ μ _ U V z h n ε hh hε hrows
  have row (i k : ℕ) (hi : i < k) (hk : k ≤ n) :
      errProductSquares μ ((2:ℝ)^(C*((h k-h i)+1)^2)) ε
        (chainSuffix U i k z) (chainSuffix V i k z) := by
    obtain ⟨u,v,hu,he,hf⟩ := hrows i k hi hk
    rw [he,hf]
    exact ⟨Finset.measurable_prod _ (fun l _ => (hu.1 l).1),
      Finset.measurable_prod _ (fun l _ => (hu.1 l).2.1),
      hC X μ (h k-h i) u v ε hε hu.1 hu.2⟩
  constructor
  · intro i k hi hk
    obtain ⟨hm,_,hI,hB,_⟩ := row i k hi hk
    obtain ⟨hI',hB',_⟩ := hr X μ _ _ hm.aestronglyMeasurable hI hB
    have hb : h k-h i+1 ≤ 2*(h k-h i) := by have := hh hi; omega
    refine ⟨hI',hB'.trans ((Real.sqrt_le_self_iff.mpr
      (Or.inr (one_le_pow₀ (by norm_num)))).trans ?_)⟩
    apply pow_le_pow_right₀ (by norm_num)
    exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb 2)).trans_eq (by ring)
  · intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · have hB : 1 ≤ (2:ℝ)^(C*(h i+1)^2) := one_le_pow₀ (by norm_num)
      have hε' : 0 ≤ (2:ℝ)^(C*(h i+1)^2)*ε^2 := by positivity
      have empty (W : ℕ → T → X → ℝ) : chainSuffix W i i z = fun _ => 1 := by
        funext x
        simp [chainSuffix]
      simp [errProductSquares, empty, hB, hε', measurable_const]
    · obtain ⟨hm,hg,hI,hB,hI',hB'⟩ := row i n hlt le_rfl
      have hb : (2:ℝ)^(C*(h n-h i+1)^2) ≤ (2:ℝ)^(C*(h n+1)^2) :=
        pow_le_pow_right₀ (by norm_num)
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) 2))
      exact ⟨hm,hg,hI,hB.trans hb,hI',hB'.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

theorem errProductExpansion : ErrProductExpansionStatement := by
  intro T X _ μ U z n
  constructor
  · exact funext fun x => (recenteredChain_expand μ U n z x).symm
  · funext x
    unfold errProductFrozen centeredListTest
    rw [Finset.sum_range_succ, ← recenteredChain_expand]
    simp [chainCoefficient, chainSuffix, sub_eq_add_neg]

theorem errProductChain_of_parts (hb : ErrProductCoefficientsStatement)
    (hs : ErrProductSuffixesStatement) (hw : ErrProductSumSquaresStatement)
    (he : ErrProductExpansionStatement) : ErrProductChainStatement := by
  intro K hK p
  obtain ⟨C,hC⟩ := hs K hK p
  refine ⟨(4*C+1)*2+C, ?_⟩
  intro T X _ μ _ U V z h n ε hh hε hrows
  obtain ⟨hc,hprice⟩ := hC T X μ U V z h (n+1) ε hh hε hrows
  have ha := hb T X μ U z h (n+1) (4*C) hh hc
  have hsum := hw X μ _ ((2:ℝ)^(C*(h (n+1)+1)^2)) ε (n+2)
    (fun i => chainCoefficient μ U i z) (fun i => chainSuffix U i (n+1) z)
    (fun i => chainSuffix V i (n+1) z) (by positivity) ha
    (fun i hi => hprice i (Nat.le_of_lt_succ hi))
  have hpow : ((2:ℝ)^((4*C+1)*(h (n+1)+1)^2))^2 * 2^(C*(h (n+1)+1)^2) =
      (2:ℝ)^(((4*C+1)*2+C)*(h (n+1)+1)^2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow] at hsum
  obtain ⟨hraw,hcenter⟩ := he T X μ U z n
  dsimp only
  rw [← hraw, ← hcenter]
  exact ⟨hsum (n+1) (Nat.le_succ _), hsum (n+2) le_rfl⟩

theorem errProductsDecision_of_parts (h1 : ErrProductPointwiseStatement)
    (h2 : ErrProductEnvelopeStatement) (h3 : ErrProductArithmeticStatement)
    (h4 : ErrProductDominationStatement) (h5 : ErrProductRestrictionStatement)
    (h6 : ErrProductRecurrenceStatement) (h7 : ErrProductBlockSumStatement)
    (h8 : ErrProductSumSquaresStatement) : ErrProductsDecisionStatement := by
  have hp := errProducts_of_parts h1 h2 h3 h4
  have hb := errProductCoefficients_of_parts h6 h7
  have hs := errProductSuffixes_of_parts hp h5
  exact ⟨hp, hb, errProductChain_of_parts hb hs h8 errProductExpansion, h5⟩

end
end SKSharp
