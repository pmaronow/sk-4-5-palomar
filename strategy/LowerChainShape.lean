module
public import LowerWindowGeometry
public import FlankClosure

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section

def halfWidth (W : ℝ) (i : ℕ) := 2*W-W/(2:ℝ)^i

def gap (W : ℝ) (i : ℕ) := W/(2:ℝ)^(i+3)

theorem gap_pos {W : ℝ} (hW : 0 < W) (i : ℕ) : 0 < gap W i := by
  unfold gap
  positivity

theorem halfWidth_zero (W : ℝ) : halfWidth W 0 = W := by
  unfold halfWidth
  simp
  ring

theorem halfWidth_bounds {W : ℝ} (hW : 0 ≤ W) (i : ℕ) :
    W ≤ halfWidth W i ∧ halfWidth W i ≤ 2*W := by
  have h : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  unfold halfWidth
  exact ⟨by linarith only [div_le_self hW h],by linarith only [div_nonneg hW (zero_le_one.trans h)]⟩

theorem halfWidth_step (W : ℝ) (i : ℕ) :
    halfWidth W (i+1)-halfWidth W i = 4*gap W i := by
  unfold halfWidth gap
  rw [pow_succ (2:ℝ) i,show i+3=i+1+2 by omega,pow_add (2:ℝ) (i+1),pow_succ (2:ℝ) i]
  ring

theorem gap_step (W : ℝ) (i : ℕ) : gap W (i+1) = gap W i/2 := by
  unfold gap
  rw [show i+1+3=i+3+1 by omega,pow_succ (2:ℝ) (i+3),div_div]

def leftLevel (u W : ℝ) (i : ℕ) : Level :=
  projIcc 0 1 zero_le_one (u-halfWidth W i)

def rightLevel (u W : ℝ) (i : ℕ) : Level :=
  projIcc 0 1 zero_le_one (u+halfWidth W i)

def leftStart (u W : ℝ) (i : ℕ) := u-halfWidth W (i+1)+gap W i

def rightStart (u W : ℝ) (i : ℕ) := u+halfWidth W i+gap W i

def width (W : ℝ) (i : ℕ) := 2*gap W i

theorem width_pos {W : ℝ} (hW : 0 < W) (i : ℕ) : 0 < width W i :=
  mul_pos (by norm_num) (gap_pos hW i)

theorem width_cost (W C : ℝ) (i : ℕ) : C/width W i = (4*C/W)*2^i := by
  unfold width gap
  rw [pow_add (2:ℝ) i 3]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv]
  ring

theorem leftLevel_real {u W : ℝ} (hW : 0 ≤ W)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1) (i : ℕ) :
    (leftLevel u W i:ℝ) = u-halfWidth W i := by
  have h := halfWidth_bounds hW i
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (show u-halfWidth W i ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [hu₀,h.2],by linarith only [hu₁,h.1,hW]⟩))

theorem rightLevel_real {u W : ℝ} (hW : 0 ≤ W)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1) (i : ℕ) :
    (rightLevel u W i:ℝ) = u+halfWidth W i := by
  have h := halfWidth_bounds hW i
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (show u+halfWidth W i ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [hu₀,h.1,hW],by linarith only [hu₁,h.2]⟩))

theorem chain_interval {u W : ℝ} (hW : 0 < W)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1) (i : ℕ) :
    (leftLevel u W i:ℝ) ∈ Icc (u-2*W) (u-W) ∧
    (rightLevel u W i:ℝ) ∈ Icc (u+W) (u+2*W) ∧
    (rightLevel u W i:ℝ)-(leftLevel u W i:ℝ) ≤ 4*W := by
  rw [leftLevel_real hW.le hu₀ hu₁,rightLevel_real hW.le hu₀ hu₁]
  have h := halfWidth_bounds hW.le i
  exact ⟨⟨by linarith only [h.2],by linarith only [h.1]⟩,
    ⟨by linarith only [h.1],by linarith only [h.2]⟩,by linarith only [h.2]⟩

theorem flanks_between {u W : ℝ} (hW : 0 < W)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1) (i : ℕ) :
    Icc (leftStart u W i) (leftStart u W i+width W i) ⊆
        Icc ((leftLevel u W (i+1):ℝ)+gap W i) ((leftLevel u W i:ℝ)-gap W i) ∧
    Icc (rightStart u W i) (rightStart u W i+width W i) ⊆
        Icc ((rightLevel u W i:ℝ)+gap W i) ((rightLevel u W (i+1):ℝ)-gap W i) := by
  simp only [leftLevel_real hW.le hu₀ hu₁,rightLevel_real hW.le hu₀ hu₁]
  have hp := halfWidth_step W i
  unfold leftStart rightStart width
  exact ⟨Icc_subset_Icc le_rfl (by linarith only [hp]),
    Icc_subset_Icc le_rfl (by linarith only [hp])⟩

theorem rightLevel_gap {u W : ℝ} (hW : 0 < W)
    (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1) (i : ℕ) :
    (rightLevel u W (i+2):ℝ)-(rightLevel u W (i+1):ℝ) = 2*gap W i := by
  rw [rightLevel_real hW.le hu₀ hu₁,rightLevel_real hW.le hu₀ hu₁]
  have h := halfWidth_step W (i+1)
  rw [gap_step] at h
  linarith only [h]

end
end SKSharp.LowerChain
