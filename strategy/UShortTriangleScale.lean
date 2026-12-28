module
public import UShortCutDepth
public import UWindowScale

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

theorem upperTotalSpan_pos {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (j m : ℕ) :
    0 < upperTotalSpan r A j m := by
  unfold upperTotalSpan upperGrowth
  positivity [upperRankShift_pos hr hA m]

theorem upperTriangleWidth_pos {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (j m : ℕ) :
    0 < upperTriangleWidth r A j m := by unfold upperTriangleWidth; positivity

def upperTriangleTerminal (r A : ℝ) (j m : ℕ) : ℝ :=
  4*r/(A^upperShiftExponent*((j:ℝ)+1)^17*(2:ℝ)^(32*(m+1)^2))

set_option maxHeartbeats 1200000 in
theorem upper_triangle_terminal {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j m : ℕ) :
    upperTriangleWidth r A j m*upperTotalSpan r A j m ≤ (upperTriangleTerminal r A j m)^2 := by
  let J := upperShiftExponent
  let k := (m+1)^2
  let b := (j:ℝ)+1
  have hA₀ := zero_lt_one.trans_le hA
  have hb : 0 < b := by unfold b; positivity
  have hA_exp : A^(J+52)/A^(4*J) ≤ 1/A^(2*J) := by
    calc
      _ ≤ A^(2*J)/A^(4*J) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_right₀ hA
        norm_num [J,upperShiftExponent]
      _ = _ := by rw [show 4*J=2*J+2*J by omega,pow_add]; field_simp
  have h₂_exp : (2:ℝ)^(32*k+m)/(2:ℝ)^(128*k) ≤ 1/(2:ℝ)^(64*k) := by
    calc
      _ ≤ (2:ℝ)^(64*k)/(2:ℝ)^(128*k) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_right₀ (by norm_num)
        have hk : m ≤ k := by unfold k; nlinarith only [sq_nonneg (m:ℤ)]
        omega
      _ = _ := by rw [show 128*k=64*k+64*k by omega,pow_add]; field_simp
  have hLeft : upperTriangleWidth r A j m*upperTotalSpan r A j m =
      (16*r^2/b^34)*(A^(J+52)/A^(4*J))*((2:ℝ)^(32*k+m)/(2:ℝ)^(128*k)) := by
    unfold upperTriangleWidth upperTotalSpan upperGrowth upperRankShift upperShift
    change (r/(A^(4*J)*b^40*(2:ℝ)^(128*k)))*
        (16*A*(A^50*b^6)*(2:ℝ)^m*(A*(r*A^J*(2:ℝ)^(32*k)))) = _
    rw [pow_add A J 52,pow_add (2:ℝ) (32*k) m,show (52:ℕ)=50+1+1 by rfl,
      pow_add A (50+1) 1,pow_add A 50 1,pow_one,
      show (40:ℕ)=34+6 by rfl,pow_add b 34 6]
    field_simp
  rw [hLeft]
  calc
    _ ≤ (16*r^2/b^34)*(1/A^(2*J))*(1/(2:ℝ)^(64*k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_exp (by positivity)) h₂_exp (by positivity) (by positivity)
    _ = _ := by
      unfold upperTriangleTerminal
      change (16*r^2/b^34)*(1/A^(2*J))*(1/(2:ℝ)^(64*k)) =
        (4*r/(A^J*b^17*(2:ℝ)^(32*k)))^2
      simp only [div_pow,mul_pow,← pow_mul,show J*2=2*J by omega,show 32*k*2=64*k by omega]
      field_simp
      ring

theorem upper_triangle_mesh_tail {r A c d K : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hc : 0 ≤ c) (j m : ℕ) :
    let R := upperTotalSpan r A j m
    let τ := upperTriangleWidth r A j m
    Real.sqrt (cutMesh (2*R) (cutDepth R τ)*c)*Real.sqrt ((2*K*R)*d) ≤
      upperTriangleTerminal r A j m*Real.sqrt (2*K*c*d) := by
  dsimp only
  let R := upperTotalSpan r A j m
  let τ := upperTriangleWidth r A j m
  have hR := upperTotalSpan_pos hr (zero_lt_one.trans_le hA) j m
  have hτ := upperTriangleWidth_pos hr (zero_lt_one.trans_le hA) j m
  have hMesh := cutDepth_mesh hR hτ
  have hNonneg : 0 ≤ cutMesh (2*R) (cutDepth R τ)*c := by unfold cutMesh; positivity
  have hTerm : 0 ≤ upperTriangleTerminal r A j m := by unfold upperTriangleTerminal; positivity
  rw [← Real.sqrt_mul hNonneg,show cutMesh (2*R) (cutDepth R τ)*c*(2*K*R*d) =
    (cutMesh (2*R) (cutDepth R τ)*R)*(2*K*c*d) by ring,Real.sqrt_mul (by unfold cutMesh; positivity)]
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hMesh hR.le).trans
      (upper_triangle_terminal hr hA j m))).trans_eq (Real.sqrt_sq hTerm)) (Real.sqrt_nonneg _)

end
end SKSharp.UpperFlank
