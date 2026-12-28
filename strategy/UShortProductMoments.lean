module
public import UShortChainExpansion
public import PathLp
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SKSharp.UpperFlank
noncomputable section

theorem product_abs_pow_le_mean {I : Type*} {s : Finset I} (hs : s.Nonempty)
    (X : I → ℝ) (k : ℕ) :
    |∏ i ∈ s,X i|^k ≤ (s.card:ℝ)⁻¹*(∑ i ∈ s,|X i|^(k*s.card)) := by
  let d := (s.card:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr hs.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => d⁻¹) (fun i => |X i|^(k*s.card))
    (fun _ _ => inv_nonneg.mpr hd.le) (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hd.ne')
    (fun _ _ => by positivity)
  have hpow (i : I) : (|X i|^(k*s.card))^d⁻¹ = |X i|^k := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _),Nat.cast_mul]
    change |X i|^((k:ℝ)*d*d⁻¹) = |X i|^k
    rw [mul_assoc,mul_inv_cancel₀ hd.ne',mul_one,Real.rpow_natCast]
  simpa only [hpow,Finset.abs_prod,← Finset.prod_pow,Finset.mul_sum] using h

theorem product_moment_bound {I Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {s : Finset I} {X : I → Ω → ℝ} (k : ℕ) {B : ℝ}
    (hX : ∀ i∈s, MomentBound P (k*s.card) (X i) B) :
    (∫ p,|∏ i ∈ s,X i p|^k ∂P) ≤ B^(k*s.card) := by
  by_cases h : s.Nonempty
  · let d := (s.card:ℝ)
    have hd : 0 < d := Nat.cast_pos.mpr h.card_pos
    have hi (i : I) (hi : i∈s) : Integrable (fun p => |X i p|^(k*s.card)) P :=
      (Power.boundedPow (hX i hi).bounded.abs _).integrable le_top
    have hBound := (integrable_finsetSum s hi).const_mul d⁻¹
    calc
      _ ≤ ∫ p,d⁻¹*(∑ i ∈ s,|X i p|^(k*s.card)) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity) hBound
          (.of_forall fun p => product_abs_pow_le_mean h (fun i => X i p) k)
      _ = d⁻¹*(∑ i ∈ s,∫ p,|X i p|^(k*s.card) ∂P) := by
        rw [integral_const_mul,integral_finsetSum s hi]
      _ ≤ d⁻¹*(∑ _i ∈ s,B^(k*s.card)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => (hX i hi).bound) (inv_nonneg.mpr hd.le)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,← mul_assoc]; rw [inv_mul_cancel₀ hd.ne',one_mul]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]

theorem test_centering_second_moment {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : T → Ω → ℝ} (z : T) (hF : Measurable (F z)) :
    (∫ p,(centeredListTest P F z p)^2 ∂P) ≤ ∫ p,(F z p)^2 ∂P := by
  have h := variance_le_expectation_sq (μ:=P) hF.aestronglyMeasurable
  rw [variance_eq_integral hF.aemeasurable] at h
  exact h

theorem chain_suffix_moment {T Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → T → Ω → ℝ} (z : T) (m i j p : ℕ) {B : ℝ}
    (h : ∀ l < m, MomentBound P (p*m) (X l z) B) (hj : j ≤ m) :
    (∫ ω,|chainSuffix X i j z ω|^p ∂P) ≤ B^(p*(j-i)) := by
  have hm : ∀ l ∈ Finset.Ico i j, MomentBound P (p*(Finset.Ico i j).card) (X l z) B := by
    intro l hl
    have hlm := (Finset.mem_Ico.mp hl).2.trans_le hj
    apply (h l hlm).lower
    rw [Nat.card_Ico]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hj)
  simpa only [chainSuffix,Nat.card_Ico] using product_moment_bound P p hm

end
end SKSharp.UpperFlank
