module
public import KMovingRectangleAlgebra

@[expose] public section

open Set MeasureTheory SKUpper

namespace SKSharp.Moving
noncomputable section

def clampLevel (l u q : Level) : Level := max l (min u q)

theorem clampLevel_mono (l u : Level) : Monotone (clampLevel l u) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

theorem clampLevel_mem {l u : Level} (h : l≤u) (q : Level) : clampLevel l u q∈Icc l u :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clampLevel_eq {l u q : Level} (h : q∈Icc l u) : clampLevel l u q=q := by
  rw [clampLevel,min_eq_right h.2,max_eq_right h.1]

theorem clampLevel_inc_le (L : StieltjesFunction Level) (l u x y : Level) (hxy : x≤y) :
    L (clampLevel l u y)-L (clampLevel l u x)≤L y-L x := by
  simp only [clampLevel,L.mono.map_max,L.mono.map_min]
  have hq : L x≤L y := L.mono hxy
  have hi : min (L u) (L x)≤ min (L u) (L y) := min_le_min_left _ hq
  have hm (a b t : ℝ) (hab : a≤b) : min t b-min t a≤b-a := by
    rcases le_total b t with h|h
    · simp only [min_eq_right h,min_eq_right (hab.trans h),le_rfl]
    · rw [min_eq_left h]
      rcases le_total a t with h'|h'
      · rw [min_eq_right h']; linarith
      · rw [min_eq_left h']; linarith
  have hh (a b t : ℝ) (hab : a≤b) : max t b-max t a≤b-a := by
    rcases le_total t a with h|h
    · simp only [max_eq_right h,max_eq_right (h.trans hab),le_rfl]
    · rw [max_eq_left h]
      rcases le_total t b with h'|h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
  exact (hh _ _ _ hi).trans (hm _ _ _ hq)

theorem Rectangle.of_local (L R : StieltjesFunction Level) {B : ℝ} (F : Level→Level→ℝ)
    (l r c d : Level) (hlr : l≤r) (hcd : c≤d) (hB : 0≤B)
    (hVal : ∀ x∈Icc l r, ∀ y∈Icc c d, |F x y|≤B)
    (hX : ∀ x∈Icc l r, ∀ z∈Icc l r, x≤z → ∀ y∈Icc c d, |F z y-F x y|≤B*(L z-L x))
    (hY : ∀ y∈Icc c d, ∀ w∈Icc c d, y≤w → ∀ x∈Icc l r, |F x w-F x y|≤B*(R w-R y))
    (hXY : ∀ x∈Icc l r, ∀ z∈Icc l r, x≤z → ∀ y∈Icc c d, ∀ w∈Icc c d, y≤w →
      |F z w-F z y-(F x w-F x y)|≤B*(L z-L x)*(R w-R y)) :
    Rectangle L R B (fun x y => F (clampLevel l r x) (clampLevel c d y)) := by
  refine .of_bounds hB (fun _ _ => hVal _ (clampLevel_mem hlr _) _ (clampLevel_mem hcd _)) ?_ ?_ ?_
  · intro x z h y
    exact (hX _ (clampLevel_mem hlr _) _ (clampLevel_mem hlr _) (clampLevel_mono l r h) _ (clampLevel_mem hcd _)).trans
      (mul_le_mul_of_nonneg_left (clampLevel_inc_le L l r x z h) hB)
  · intro y w h x
    exact (hY _ (clampLevel_mem hcd _) _ (clampLevel_mem hcd _) (clampLevel_mono c d h) _ (clampLevel_mem hlr _)).trans
      (mul_le_mul_of_nonneg_left (clampLevel_inc_le R c d y w h) hB)
  · intro x z h y w h'
    refine (hXY _ (clampLevel_mem hlr _) _ (clampLevel_mem hlr _) (clampLevel_mono l r h)
      _ (clampLevel_mem hcd _) _ (clampLevel_mem hcd _) (clampLevel_mono c d h')).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (clampLevel_inc_le L l r x z h) hB)
      (clampLevel_inc_le R c d y w h')
      (sub_nonneg.mpr (R.mono (clampLevel_mono c d h'))) (mul_nonneg hB (sub_nonneg.mpr (L.mono h)))

theorem Change.clamp {L : StieltjesFunction Level} {B : ℝ} {f : Level→ℝ}
    (h : Change L B f) (l u : Level) : Change L B (fun x => f (clampLevel l u x)) :=
  ⟨h.pos,fun _ => h.size _,fun x y hxy => (h.inc _ _ (clampLevel_mono l u hxy)).trans
    (mul_le_mul_of_nonneg_left (clampLevel_inc_le L l u x y hxy) h.pos)⟩

end
end SKSharp.Moving
