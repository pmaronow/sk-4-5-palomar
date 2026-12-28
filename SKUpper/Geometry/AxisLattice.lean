module
public import SKUpper.Geometry.Extraction

@[expose] public section
noncomputable section

open scoped Classical

namespace SKUpper.Geometry

theorem mem_axisLatticeIndices_iff {lower upper origin width : ℝ} {k : ℤ} (hw : 0 < width) :
    k ∈ axisLatticeIndices lower upper origin width ↔
      lower < origin+(k:ℝ)*width ∧ origin+(k:ℝ)*width < upper := by
  rw [axisLatticeIndices, Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨hl, hu⟩
    refine ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, hl, hu⟩
    · exact (div_le_iff₀ hw).mpr (by linarith)
    · exact (le_div_iff₀ hw).mpr (by linarith)

theorem exists_lattice_between_of_width_lt {lower upper origin width : ℝ} (hw : 0 < width)
    (h : width < upper-lower) :
    ∃ k : ℤ, lower < origin+(k:ℝ)*width ∧ origin+(k:ℝ)*width < upper := by
  let x := (lower-origin)/width
  let k := ⌊x⌋ + 1
  have hlow : x < (k : ℝ) := by simp [k]
  have hu : (k : ℝ) ≤ x + 1 := by
    simp only [k, Int.cast_add, Int.cast_one, add_le_add_iff_right]
    exact Int.floor_le x
  have hl' := (div_lt_iff₀ hw).mp hlow
  have hu' := (le_div_iff₀ hw).mp
    (show (k : ℝ) - 1 ≤ (lower-origin)/width by dsimp [x] at hu; linarith)
  exact ⟨k, by linarith, by linarith⟩

theorem axisLatticeIndices_card_le (lower upper origin width : ℝ) (hw : 0 < width) :
    ((axisLatticeIndices lower upper origin width).card : ℝ) ≤
      1 + max 0 (upper-lower)/width := by
  let a := ⌈(lower-origin)/width⌉
  let b := ⌊(upper-origin)/width⌋
  have hfilter : (axisLatticeIndices lower upper origin width).card ≤ (Finset.Icc a b).card :=
    Finset.card_filter_le _ _
  apply (Nat.cast_le.mpr hfilter).trans
  by_cases hab : a ≤ b+1
  · have hcount : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le a b hab
    rw [hcount]
    have hlo : (lower-origin)/width ≤ (a : ℝ) := Int.le_ceil _
    have hhi : (b : ℝ) ≤ (upper-origin)/width := Int.floor_le _
    have hsub : (upper-origin)/width - (lower-origin)/width = (upper-lower)/width := by ring
    have hbd := div_le_div_of_nonneg_right (le_max_right 0 (upper-lower)) hw.le
    linarith
  · have he : (Finset.Icc a b).card = 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonpos]
      omega
    rw [he, Nat.cast_zero]
    have : 0 ≤ max 0 (upper-lower)/width := div_nonneg (le_max_left _ _) hw.le
    linarith

end SKUpper.Geometry
