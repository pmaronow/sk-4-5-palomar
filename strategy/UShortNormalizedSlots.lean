module
public import UShortProductLipschitz

@[expose] public section

open Set MeasureTheory SKUpper
open scoped NNReal

namespace SKSharp.UpperFlank
noncomputable section

def normalizedSlot (H W : ℝ) (clipped : Bool) (x : ℝ) :=
  if clipped then SKUpper.clip H x/H else SKUpper.clip 4 x/W

def normalizedSlotRate (H W : ℝ) (clipped : Bool) : ℝ≥0 :=
  (if clipped then 1/H else 1/W).toNNReal

def normalizedSlotRange (W : ℝ) (clipped : Bool) : ℝ :=
  if clipped then 1 else 4/W

private theorem clip_abs_le {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |SKUpper.clip H x| ≤ H := by
  rw [SKUpper.clip,abs_le]
  exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hH).trans hH) (min_le_left _ _)⟩

private theorem normalized_clip_lipschitz {H W : ℝ} (hW : 0 < W) :
    LipschitzWith ((1/W).toNNReal) (fun x => SKUpper.clip H x/W) := by
  have h : LipschitzWith 1 (SKUpper.clip H) := (LipschitzWith.id.const_min H).const_max (-H)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hW,Real.coe_toNNReal _ (by positivity)]
  calc
    _ ≤ dist x y/W := div_le_div_of_nonneg_right (by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y) hW.le
    _ = _ := by ring

theorem normalizedSlot_lipschitz {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (c : Bool) :
    LipschitzWith (normalizedSlotRate H W c) (normalizedSlot H W c) := by
  cases c
  · exact normalized_clip_lipschitz hW
  · exact normalized_clip_lipschitz hH

theorem normalizedSlot_rate {H W : ℝ} (hH : 0 < H) (hHW : H ≤ W) (c : Bool) :
    (normalizedSlotRate H W c:ℝ) ≤ 1/H := by
  cases c
  · change ((1/W).toNNReal:ℝ) ≤ 1/H
    have hW := hH.trans_le hHW
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 1/W)]
    exact one_div_le_one_div_of_le hH hHW
  · change ((1/H).toNNReal:ℝ) ≤ 1/H
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 1/H)]

theorem normalizedSlot_range {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (c : Bool) (x : ℝ) :
    |normalizedSlot H W c x| ≤ normalizedSlotRange W c := by
  cases c
  · change |SKUpper.clip 4 x/W| ≤ 4/W
    rw [abs_div,abs_of_pos hW]
    exact div_le_div_of_nonneg_right (clip_abs_le (by norm_num) _) hW.le
  · change |SKUpper.clip H x/H| ≤ 1
    rw [abs_div,abs_of_pos hH,div_le_one hH]
    exact clip_abs_le hH.le x

theorem normalizedSlot_unclipped (H W : ℝ) {x : ℝ} (hx : |x| ≤ 4) :
    normalizedSlot H W false x = x/W := by
  change SKUpper.clip 4 x/W = x/W
  have h := abs_le.mp hx
  rw [SKUpper.clip,min_eq_right h.2,max_eq_right h.1]

theorem normalizedSlot_factor {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (c : Bool) {x : ℝ} (hx : |x| ≤ 4) :
    |normalizedSlot H W c x| ≤ 1+|x/W| := by
  cases c
  · rw [normalizedSlot_unclipped H W hx]
    exact le_add_of_nonneg_left zero_le_one
  · exact (normalizedSlot_range hH hW true x).trans (le_add_of_nonneg_right (abs_nonneg _))

end
end SKSharp.UpperFlank
