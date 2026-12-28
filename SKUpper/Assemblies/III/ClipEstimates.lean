module
public import SKUpper.Statements.III.ClipEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace SKUpper

theorem clipEstimates_of_deps : ClipEstimatesStatement := by
  intro T hT x r
  dsimp only
  let c := fun y : ℝ => max (-T) (min T y)
  change |c (x+r)-c x| ≤ |r| ∧ |x| * |c (x+r)-c x| ≤ 4*T*|r|
  have mono : Monotone c := fun _ _ hab => max_le_max_left _ (min_le_min_left _ hab)
  have increment : ∀ a b : ℝ, a ≤ b → c b - c a ≤ b-a := by
    intro a b hab
    dsimp [c]
    rcases le_total b (-T) with hb | hb
    · rw [min_eq_right (by linarith : b ≤ T), min_eq_right (by linarith : a ≤ T),
        max_eq_left hb, max_eq_left (hab.trans hb)]
      linarith
    rcases le_total T a with ha | ha
    · rw [min_eq_left (ha.trans hab), min_eq_left ha, max_eq_right (by linarith : -T ≤ T)]
      linarith
    have hmin : min T b ≤ b := min_le_right _ _
    have hca : a ≤ max (-T) a := le_max_right _ _
    rw [min_eq_right ha, max_eq_right (le_min (by linarith) hb)]
    linarith
  have lip : |c (x+r)-c x| ≤ |r| := by
    rcases le_total (0:ℝ) r with hr | hr
    · have hx : x ≤ x+r := by linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (mono hx)), abs_of_nonneg hr]
      linarith [increment x (x+r) hx]
    · have hx : x+r ≤ x := by linarith
      rw [abs_of_nonpos (sub_nonpos.mpr (mono hx)), abs_of_nonpos hr]
      linarith [increment (x+r) x hx]
  refine ⟨lip, ?_⟩
  have range (y : ℝ) : -T ≤ c y ∧ c y ≤ T :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have diff : |c (x+r)-c x| ≤ 2*T :=
    abs_le.mpr ⟨by linarith [(range (x+r)).1, (range x).2],
      by linarith [(range (x+r)).2, (range x).1]⟩
  by_cases hx : |x| ≤ 2*T
  · calc
      |x| * |c (x+r)-c x| ≤ (2*T) * |c (x+r)-c x| :=
        mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ (2*T) * |r| := mul_le_mul_of_nonneg_left lip (by linarith)
      _ ≤ 4*T*|r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  by_cases hd : c (x+r) = c x
  · rw [hd, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (by linarith) (abs_nonneg _)
  have hr : |x| ≤ 2*|r| := by
    rcases le_total 0 x with hxp | hxn
    · have hbound : T < x := by rw [abs_of_nonneg hxp] at hx; linarith
      have hxr : x+r < T := by
        by_contra h
        apply hd
        have hnonneg : -T ≤ T := by linarith
        simp [c, min_eq_left (le_of_not_gt h), min_eq_left hbound.le, max_eq_right hnonneg]
      rw [abs_of_nonneg hxp, abs_of_nonpos (show r ≤ 0 by linarith)]
      rw [abs_of_nonneg hxp] at hx
      linarith
    · have hbound : x < -T := by rw [abs_of_nonpos hxn] at hx; linarith
      have hxr : -T < x+r := by
        by_contra h
        apply hd
        have hle : x+r ≤ -T := le_of_not_gt h
        rw [show c (x+r) = -T by
          dsimp [c]
          rw [min_eq_right (by linarith : x+r ≤ T), max_eq_left hle]]
        dsimp [c]
        rw [min_eq_right (by linarith : x ≤ T), max_eq_left hbound.le]
      rw [abs_of_nonpos hxn, abs_of_nonneg (show 0 ≤ r by linarith)]
      rw [abs_of_nonpos hxn] at hx
      linarith
  calc
    |x| * |c (x+r)-c x| ≤ (2*|r|) * |c (x+r)-c x| :=
      mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    _ ≤ (2*|r|) * (2*T) := mul_le_mul_of_nonneg_left diff (by linarith [abs_nonneg r])
    _ = 4*T*|r| := by ring

end SKUpper
