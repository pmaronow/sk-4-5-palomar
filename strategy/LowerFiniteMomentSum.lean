module
public import Mathlib

@[expose] public section

open MeasureTheory Finset

namespace SKSharp.LowerTruncation
noncomputable section

theorem moment_le_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (F : ι → Ω → ℝ) (T : Ω → ℝ) (j : ℕ) (C : ι → ℝ)
    (hT : 0 ≤ᵐ[P] T) (hF : ∀ ω, ∀ i ∈ s, 0 ≤ F i ω)
    (hdom : ∀ᵐ ω ∂P, T ω ≤ ∑ i ∈ s, F i ω)
    (hI : ∀ i ∈ s, Integrable (fun ω => F i ω^(j+1)) P)
    (hC : ∀ i ∈ s, (∫ ω, F i ω^(j+1) ∂P) ≤ C i) :
    (∫ ω, T ω^(j+1) ∂P) ≤ (s.card:ℝ)^j * ∑ i ∈ s, C i := by
  have hstep : ∀ᵐ ω ∂P, T ω^(j+1) ≤ (s.card:ℝ)^j * ∑ i ∈ s, F i ω^(j+1) := by
    filter_upwards [hT,hdom] with ω hω h
    have hs := pow_sum_le_card_mul_sum_pow (f := fun i => F i ω) (hF ω) j
    exact (pow_le_pow_left₀ hω h _).trans hs
  have hI' := (integrable_finsetSum s hI).const_mul ((s.card:ℝ)^j)
  calc
    _ ≤ ∫ ω, (s.card:ℝ)^j * ∑ i ∈ s, F i ω^(j+1) ∂P :=
      integral_mono_of_nonneg (hT.mono fun ω hω => pow_nonneg hω _) hI' hstep
    _ = (s.card:ℝ)^j*(∑ i ∈ s, ∫ ω, F i ω^(j+1) ∂P) := by
      rw [integral_const_mul,integral_finsetSum s hI]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hC) (by positivity)

end
end SKSharp.LowerTruncation
