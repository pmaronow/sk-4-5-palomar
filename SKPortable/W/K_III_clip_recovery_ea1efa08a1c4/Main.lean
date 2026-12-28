module

public import SKPortable.Clipping

@[expose] public section

namespace SKPortable.W.K_III_clip_recovery_ea1efa08a1c4

private lemma clip_eq_upper {b z : ℝ} (hb : 0 ≤ b) (hz : b ≤ z) :
    SKPortable.clip b z = b := by
  unfold SKPortable.clip
  rw [min_eq_left hz, max_eq_right (by linarith)]

private lemma clip_eq_lower {b z : ℝ} (hb : 0 ≤ b) (hz : z ≤ -b) :
    SKPortable.clip b z = -b := by
  unfold SKPortable.clip
  rw [min_eq_right (by linarith), max_eq_left hz]

private lemma clip_eq_inside {b z : ℝ} (hz₁ : -b ≤ z) (hz₂ : z ≤ b) :
    SKPortable.clip b z = z := by
  unfold SKPortable.clip
  rw [min_eq_right hz₂, max_eq_right hz₁]

private lemma clip_error_le_abs {b z : ℝ} (hb : 0 ≤ b) :
    |SKPortable.clip b z - z| ≤ |z| := by
  by_cases hu : b ≤ z
  · rw [clip_eq_upper hb hu]
    have hz : 0 ≤ z := le_trans hb hu
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hz]
    linarith
  · by_cases hl : z ≤ -b
    · rw [clip_eq_lower hb hl]
      have hz : z ≤ 0 := le_trans hl (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos hz]
      linarith
    · have hz₁ : -b ≤ z := le_of_not_ge hl
      have hz₂ : z ≤ b := le_of_lt (lt_of_not_ge hu)
      rw [clip_eq_inside hz₁ hz₂]
      simp

private lemma clip_error_mul_le_sq {b x r : ℝ} (hb : 0 ≤ b)
    (hx : |x| ≤ b / 2) :
    |x| * |SKPortable.clip b (x + r) - (x + r)| ≤ r ^ 2 := by
  by_cases hu : b ≤ x + r
  · rw [clip_eq_upper hb hu]
    have hxupper : x ≤ b := le_trans (le_abs_self x) (by linarith)
    have hrlarge : |x| ≤ r := by nlinarith [le_abs_self x]
    have hr : 0 ≤ r := le_trans (abs_nonneg x) hrlarge
    have herr : |b - (x + r)| ≤ r := by
      rw [abs_of_nonpos (by linarith [hu])]
      linarith
    calc
      |x| * |b - (x + r)| ≤ r * |b - (x + r)| :=
        mul_le_mul_of_nonneg_right hrlarge (abs_nonneg _)
      _ ≤ r * r := mul_le_mul_of_nonneg_left herr hr
      _ = r ^ 2 := by ring
  · by_cases hl : x + r ≤ -b
    · rw [clip_eq_lower hb hl]
      have hxlower : -b ≤ x := by
        have hle : -|x| ≤ x := neg_abs_le x
        linarith
      have hrlarge : |x| ≤ -r := by nlinarith [neg_abs_le x]
      have hr : 0 ≤ -r := le_trans (abs_nonneg x) hrlarge
      have herr : |-b - (x + r)| ≤ -r := by
        rw [abs_of_nonneg (by linarith [hl])]
        linarith
      calc
        |x| * |-b - (x + r)| ≤ (-r) * |-b - (x + r)| :=
          mul_le_mul_of_nonneg_right hrlarge (abs_nonneg _)
        _ ≤ (-r) * (-r) := mul_le_mul_of_nonneg_left herr hr
        _ = r ^ 2 := by ring
    · have hz₁ : -b ≤ x + r := le_of_not_ge hl
      have hz₂ : x + r ≤ b := le_of_lt (lt_of_not_ge hu)
      rw [clip_eq_inside hz₁ hz₂]
      simp
      positivity

end SKPortable.W.K_III_clip_recovery_ea1efa08a1c4

theorem SKPortable.W.K_III_clip_recovery_ea1efa08a1c4.main :
    SKPortable.ClipRecoveryStatement := by
  intro b x residual hb
  by_cases hlarge : b / 2 < |x|
  · have herr : |SKPortable.clip b (x + residual) - (x + residual)| ≤
        |x + residual| :=
      clip_error_le_abs (b := b) (z := x + residual) hb
    have htriangle : |x + residual| ≤ |x| + |residual| := abs_add_le _ _
    have hsquare : |x| ^ 2 = x ^ 2 := sq_abs x
    have hrquare : |residual| ^ 2 = residual ^ 2 := sq_abs residual
    calc
      |x * (SKPortable.clip b (x + residual) - (x + residual))| =
          |x| * |SKPortable.clip b (x + residual) - (x + residual)| := abs_mul _ _
      _ ≤ |x| * |x + residual| := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      _ ≤ |x| * (|x| + |residual|) :=
        mul_le_mul_of_nonneg_left htriangle (abs_nonneg _)
      _ ≤ 2 * residual ^ 2 + 2 * x ^ 2 := by
        nlinarith [sq_nonneg (|x| - |residual|), hsquare, hrquare]
      _ = 2 * residual ^ 2 + (if b / 2 < |x| then 2 * x ^ 2 else 0) := by
        simp [hlarge]
  · have hx : |x| ≤ b / 2 := le_of_not_gt hlarge
    have hsmall : |x| *
        |SKPortable.clip b (x + residual) - (x + residual)| ≤ residual ^ 2 :=
      clip_error_mul_le_sq (b := b) (x := x) (r := residual) hb hx
    rw [abs_mul]
    simpa [hlarge] using (le_trans hsmall (by nlinarith [sq_nonneg residual]))
