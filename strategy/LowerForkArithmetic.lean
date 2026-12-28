module
public import Mathlib

@[expose] public section

open scoped InnerProductSpace

namespace SKSharp.LowerTruncation
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_displacement_le {x z : E} {H : ℝ}
    (hD : ‖z-x‖^2 ≤ H) (hS : |‖z‖^2-‖x‖^2| ≤ H) :
    |⟪x,z-x⟫_ℝ| ≤ H := by
  have h := norm_add_sq_real x (z-x)
  rw [show x+(z-x)=z by abel] at h
  rw [abs_le] at hS ⊢
  constructor <;> linarith only [h,hD,hS.1,hS.2,sq_nonneg ‖z-x‖]

theorem overlap_replacement {x z₁ z₂ y₁ y₂ : E} {g H : ℝ}
    (hcenter : |‖x‖^2-g| ≤ H)
    (hD₁ : ‖z₁-x‖^2 ≤ H) (hD₂ : ‖z₂-x‖^2 ≤ H)
    (hS₁ : |‖z₁‖^2-‖x‖^2| ≤ H) (hS₂ : |‖z₂‖^2-‖x‖^2| ≤ H)
    (hE₁ : |⟪y₂,y₁-z₁⟫_ℝ| ≤ H) (hE₂ : |⟪z₁,y₂-z₂⟫_ℝ| ≤ H) :
    |⟪y₁,y₂⟫_ℝ-g| ≤ 6*H := by
  let d₁ := z₁-x
  let d₂ := z₂-x
  have h1 := abs_le.mp (inner_displacement_le hD₁ hS₁)
  have h2 := abs_le.mp (inner_displacement_le hD₂ hS₂)
  have hcross : |⟪d₁,d₂⟫_ℝ| ≤ H :=
    (abs_real_inner_le_norm _ _).trans (by
      nlinarith only [hD₁,hD₂,sq_nonneg (‖d₁‖-‖d₂‖)])
  have he : ⟪y₁,y₂⟫_ℝ-g =
      (‖x‖^2-g)+⟪x,d₁⟫_ℝ+⟪x,d₂⟫_ℝ+⟪d₁,d₂⟫_ℝ+
        ⟪y₂,y₁-z₁⟫_ℝ+⟪z₁,y₂-z₂⟫_ℝ := by
    have hz₁ : z₁ = x+d₁ := by dsimp [d₁]; abel
    have hz₂ : z₂ = x+d₂ := by dsimp [d₂]; abel
    have hw : ⟪z₁,z₂⟫_ℝ = ‖x‖^2+⟪x,d₁⟫_ℝ+⟪x,d₂⟫_ℝ+⟪d₁,d₂⟫_ℝ := by
      conv_lhs => rw [hz₁,hz₂]
      rw [inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
        real_inner_comm d₁ x]
      ring
    rw [inner_sub_right y₂ y₁ z₁,inner_sub_right z₁ y₂ z₂,real_inner_comm y₂ y₁,real_inner_comm y₂ z₁]
    linarith only [hw]
  have h0 := abs_le.mp hcenter
  have h3 := abs_le.mp hcross
  have h4 := abs_le.mp hE₁
  have h5 := abs_le.mp hE₂
  rw [he,abs_le]
  change - (6*H) ≤ _ ∧ _ ≤ 6*H
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2]

end
end SKSharp.LowerTruncation
