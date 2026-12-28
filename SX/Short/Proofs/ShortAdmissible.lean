module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKUpper

private theorem sp_nonneg (j : ℕ) : 0 ≤ SKSharp.UpperFlank.shortPolynomial j := by
  unfold SKSharp.UpperFlank.shortPolynomial
  positivity

private theorem sp_pos (j : ℕ) : 0 < SKSharp.UpperFlank.shortPolynomial j := by
  unfold SKSharp.UpperFlank.shortPolynomial
  positivity

private theorem env_nonneg {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ SKSharp.UpperFlank.shortEnvelope A j := by
  unfold SKSharp.UpperFlank.shortEnvelope
  exact mul_nonneg (pow_nonneg hA _) (sp_nonneg j)

private theorem env_pos {A : ℝ} (hA : 0 < A) (j : ℕ) :
    0 < SKSharp.UpperFlank.shortEnvelope A j := by
  unfold SKSharp.UpperFlank.shortEnvelope
  exact mul_pos (pow_pos hA _) (sp_pos j)

private theorem dy_pos (j : ℕ) : 0 < SKSharp.UpperFlank.shortDyadic j := by
  unfold SKSharp.UpperFlank.shortDyadic
  positivity

private theorem H_pos {r A : ℝ} (hr : 0 < r) (hA : 0 < A) : 0 < SKSharp.rankWidth r A := by
  unfold SKSharp.rankWidth
  exact mul_pos hr (Real.rpow_pos_of_pos hA _)

private theorem W_pos {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    0 < SKSharp.UpperFlank.width r A := by
  unfold SKSharp.UpperFlank.width
  exact mul_pos hr (Real.rpow_pos_of_pos hA _)

private theorem r_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.r :=
  SKSharp.radius_pos x.D.positiveSize

private theorem A_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.A :=
  lt_of_lt_of_le one_pos x.one

private theorem var_measurable {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    Measurable (varianceMap x.D) :=
  (x.geometry.2.1.2.2.2.2.1).monotone.measurable

private theorem gap_measurable {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    {Z : Type} [MeasurableSpace Z] (ζ : Measure Level) (o : Z → ℝ) (m : ℕ)
    (h0 : Measurable (fun z => SKSharp.UpperFlank.rankMark ζ
      (SKSharp.UpperFlank.upperRankShift x.r x.A m) (o z)))
    (h1 : Measurable (fun z => SKSharp.UpperFlank.rankMark ζ
      (2 * SKSharp.UpperFlank.upperRankShift x.r x.A m) (o z))) :
    Measurable (SKSharp.shortClockGap x.D ζ o x.r x.A m) := by
  have hc : Measurable (fun q : Level => (varianceMap x.D q : ℝ)) :=
    measurable_subtype_coe.comp (var_measurable x)
  exact (hc.comp h1).sub (hc.comp h0)

private theorem scaled_nonneg {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (k m : ℕ)
    (hr : 0 < x.r) (hA : 0 < x.A) : 0 ≤ u.scaled k m := by
  have hH := H_pos hr hA
  have hW := W_pos hr hA
  have hS : 0 < u.S := by
    unfold SKSharp.ShortRun.S
    split_ifs
    · exact mul_pos hH hW
    · exact hH
    · exact hW
  have hΘ : 0 ≤ u.Θ := by
    unfold SKSharp.ShortRun.Θ
    split_ifs
    · exact hH.le
    · exact zero_le_one
  have hD : 0 ≤ u.Dm k m := by
    unfold SKSharp.ShortRun.Dm
    exact mul_nonneg (by positivity) (env_nonneg hA.le u.j)
  unfold SKSharp.ShortRun.scaled
  split_ifs
  · refine div_nonneg ?_ hS.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
      (sp_nonneg u.j)) hΘ) (pow_nonneg hr.le 3)) (Real.rpow_nonneg hA.le _)
  · exact div_nonneg (mul_nonneg hD (pow_nonneg hr.le 2)) (by norm_num)

private theorem unscaled_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (k m : ℕ)
    (hr : 0 < x.r) (hA : 0 < x.A) : 0 < u.unscaled k m := by
  have hD : 0 < u.Dm k m := by
    unfold SKSharp.ShortRun.Dm
    exact mul_pos (by positivity) (env_pos hA u.j)
  have hE : 0 < u.E := by
    unfold SKSharp.ShortRun.E
    exact mul_pos (mul_pos (pow_pos hr 3) hA) (pow_pos (dy_pos u.j) 2)
  unfold SKSharp.ShortRun.unscaled
  exact div_pos (mul_pos hD hE) (by norm_num)

public theorem ShortAdmissible : SKSharp.ShortAdmissibleStatement := by
  intro s n x Z _ u _hu k w hS
  have hr := r_pos x
  have hA := A_pos x
  simp only [SKSharp.ShortRun.Stage] at hS
  obtain ⟨hprob, -, hae⟩ := hS
  have hl0 : SKSharp.UpperFlank.upperChoiceShift x.r x.A w.length false =
      SKSharp.UpperFlank.upperRankShift x.r x.A w.length := by
    simp [SKSharp.UpperFlank.upperChoiceShift]
  have hl1 : SKSharp.UpperFlank.upperChoiceShift x.r x.A w.length true =
      2 * SKSharp.UpperFlank.upperRankShift x.r x.A w.length := by
    simp [SKSharp.UpperFlank.upperChoiceShift]
  have h0 : Measurable (fun z => SKSharp.UpperFlank.rankMark u.ζ
      (SKSharp.UpperFlank.upperRankShift x.r x.A w.length) (u.o z)) := by
    rw [← hl0]
    exact (hprob false).1
  have h1 : Measurable (fun z => SKSharp.UpperFlank.rankMark u.ζ
      (2 * SKSharp.UpperFlank.upperRankShift x.r x.A w.length) (u.o z)) := by
    rw [← hl1]
    exact (hprob true).1
  have hδm : Measurable (u.δ w.length) := gap_measurable x u.ζ u.o w.length h0 h1
  have hδpos : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z := by
    filter_upwards [hae] with z hz
    exact lt_of_lt_of_le (SKSharp.UpperFlank.upperShift_pos hr hA w.length) hz.1
  unfold SKSharp.ShortRun.Admissible
  refine ⟨?_, scaled_nonneg x u k w.length hr hA, unscaled_pos x u k w.length hr hA, ?_⟩
  · unfold SKSharp.ShortRun.allowance
    exact measurable_const.add (hδm.mul measurable_const)
  · filter_upwards [hδpos] with z hz
    refine ⟨hz, ?_⟩
    unfold SKSharp.ShortRun.allowance
    have hs := mul_nonneg hz.le (scaled_nonneg x u k w.length hr hA)
    have hU := unscaled_pos x u k w.length hr hA
    linarith

end SKSharp.Short.Proofs
