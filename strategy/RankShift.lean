module
public import Mathlib

@[expose] public section

open MeasureTheory Set

namespace SKSharp
noncomputable section

theorem integratedShift {Q : ℝ → ℝ} (hQ : Monotone Q)
    {lo hi : ℝ} (hr : ∀ x, Q x ∈ Icc lo hi) {a b d : ℝ} (hd : 0 ≤ d) :
    (∫ x in a..b, Q (x+d) - Q x) ≤ d * (hi-lo) := by
  have htr : Monotone (fun x => Q (x+d)) :=
    fun _ _ h => hQ (add_le_add_left h d)
  rw [intervalIntegral.integral_sub htr.intervalIntegrable hQ.intervalIntegrable,
      intervalIntegral.integral_comp_add_right Q]
  have he₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hQ.intervalIntegrable (a := a) (b := a+d)) (hQ.intervalIntegrable (b := b+d))
  have he₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hQ.intervalIntegrable (a := a) (b := b)) (hQ.intervalIntegrable (b := b+d))
  have hup := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right hd : b ≤ b+d)
    hQ.intervalIntegrable (intervalIntegrable_const (c := hi)) (fun x _ => (hr x).2)
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right hd : a ≤ a+d)
    (intervalIntegrable_const (c := lo)) hQ.intervalIntegrable (fun x _ => (hr x).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hup hlo
  linarith only [he₁, he₂, hup, hlo]

def badShift (Q : ℝ → ℝ) (d P : ℝ) : Set ℝ :=
  {x | P*d ≤ Q (x+d) - Q x}

theorem badShiftSize {Q : ℝ → ℝ} (hQ : Monotone Q)
    {lo hi : ℝ} (hr : ∀ x, Q x ∈ Icc lo hi) {a b : ℝ} (hab : a ≤ b)
    {d P : ℝ} (hd : 0 < d) (hp : 0 < P) :
    (volume.restrict (Ioc a b)).real (badShift Q d P) ≤ (hi-lo)/P := by
  have hn : Monotone (fun x => Q (x+d)) := fun _ _ h => hQ (add_le_add_left h d)
  have h := integratedShift hQ hr (a := a) (b := b) hd.le
  rw [intervalIntegral.integral_of_le hab] at h
  have hi' : IntegrableOn (fun x => Q (x+d) - Q x) (Ioc a b) :=
    (hn.intervalIntegrable.sub hQ.intervalIntegrable).1
  have h0 : ∀ x, 0 ≤ Q (x+d) - Q x :=
    fun _ => sub_nonneg.mpr (hQ (le_add_of_nonneg_right hd.le))
  have hbound := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall h0) hi' (P*d)).trans h
  rw [le_div_iff₀ hp, ← mul_le_mul_iff_right₀ hd]
  unfold badShift
  linarith only [hbound]

theorem allShifts {Q : ℝ → ℝ} (hQ : Monotone Q)
    {lo hi : ℝ} (hr : ∀ x, Q x ∈ Icc lo hi) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (d : ℕ → ℝ) (hd : ∀ j, 0 < d j) {P : ℝ} (hp : 0 < P) :
    (volume.restrict (Ioc a b)).real (⋃ j ∈ Finset.range n, badShift Q (d j) (P*2^j))
      ≤ 2 * ((hi-lo)/P) := by
  let μ := volume.restrict (Ioc a b)
  let f (j : ℕ) := badShift Q (d j) (P*2^j)
  calc
    _ ≤ ∑ j ∈ Finset.range n, μ.real (f j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range n, (hi-lo)/P*((1/2:ℝ)^j) := by
      refine Finset.sum_le_sum (fun j _ => (badShiftSize hQ hr hab (hd j)
        (show 0 < P*2^j by positivity)).trans ?_)
      rw [div_pow, one_pow]
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
      have hpos := div_nonneg (sub_nonneg.mpr ((hr 0).1.trans (hr 0).2)) hp.le
      rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num, div_neg, div_div_eq_mul_div, div_one]
      linarith only [mul_nonneg hpos (show 0 ≤ (1/2:ℝ)^n by positivity)]

theorem bracket {Q V : ℝ → ℝ} (hQ : Monotone Q) {x s l P F G H h : ℝ}
    (hs : 0 ≤ s) (hl : s ≤ l/2) (hh : 2*h ≤ l) (hG : 0 < G) (ha : G*(h+H) ≤ l)
    (hfine : l-s ≤ F*(Q (x+l) - Q (x+s)))
    (hcoarse : l ≤ G*(V (x+2*l) - V (x+l) + H))
    (hgood : x ∉ badShift Q (2*l) P) :
    h ≤ F*(Q (x+l) - Q (x+s)) ∧ h ≤ V (x+2*l) - V (x+l) ∧
    Q (x+2*l) - Q (x+s) ≤ 2*P*l := by
  refine ⟨by linarith only [hfine,hh,hl],?_,?_⟩
  · exact le_of_add_le_add_right (le_of_mul_le_mul_left (ha.trans hcoarse) hG)
  · have : Q (x+2*l) - Q x < P*(2*l) := lt_of_not_ge hgood
    linarith only [this,hQ (le_add_of_nonneg_right hs : x ≤ x+s)]

theorem nextBlock (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    2 * (c * 2^(32*m^2)) ≤ (c * 2^(32*(m+1)^2))/2 := by
  have h : (2:ℝ)^(32*m^2+2) ≤ 2^(32*(m+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le m])
  rw [pow_add] at h
  linarith only [mul_le_mul_of_nonneg_left h hc]

end
end SKSharp
