module
public import UShortScheduleBudget

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

def shortDerivativePrice (β r A v C B C₀ c s K X Y D₀ : ℝ) (j m : ℕ) :=
  let M := β^2*A/r^3
  let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
  C₀*Real.sqrt (16/(M*v)*(B^2*Y))*X+
    C*(16*(J:ℝ)*Real.sqrt c*s/M+
      2*C₀*upperTriangleTerminal r A j m*Real.sqrt (2*K*X*D₀))

set_option maxHeartbeats 1350000 in
theorem shortDerivativePrice_simple {β r A v C B C₀ c s K X Y D₀ D : ℝ}
    (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (_hK : 0 ≤ K) (hK' : K ≤ 2)
    (hX : 0 ≤ X) (hX' : X ≤ 2) (hY : Y ≤ 2*v)
    (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D) (hCol : D₀ ≤ 2*(D*width r A)^2) (j m : ℕ) :
    shortDerivativePrice β r A v C B C₀ c s K X Y D₀ j m ≤
      16*C₀*B*Real.sqrt (1/(β^2*A/r^3))+
      C*(16*(cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m):ℝ)*Real.sqrt c*s/(β^2*A/r^3)+
        8*C₀*D*upperTriangleTerminal r A j m*width r A) := by
  let M := β^2*A/r^3
  have hM : 0 < M := by unfold M; positivity
  have hW : 0 < width r A := by unfold width; positivity
  have hτ : 0 ≤ upperTriangleTerminal r A j m := by unfold upperTriangleTerminal; positivity
  have hFirst : Real.sqrt (16/(M*v)*(B^2*Y)) ≤ 8*B*Real.sqrt (1/M) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hY' := mul_le_mul_of_nonneg_left hY (show 0 ≤ 16/(M*v)*B^2 by positivity)
    have h := mul_le_mul_of_nonneg_right (show (32:ℝ) ≤ 64 by norm_num) (show 0 ≤ B^2/M by positivity)
    have he : 16/(M*v)*(B^2*(2*v)) = 32*(B^2/M) := by field_simp; ring
    have hY'' : 16/(M*v)*(B^2*Y) ≤ 16/(M*v)*(B^2*(2*v)) := by
      simpa only [mul_assoc] using hY'
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1/M)]
    exact (hY''.trans (he.le.trans h)).trans_eq (by ring)
  have hLast : Real.sqrt (2*K*X*D₀) ≤ 4*(D*width r A) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h₁ : 2*K*X ≤ 8 := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hK' (by norm_num : (0:ℝ) ≤ 2)) hX' hX (by positivity)
      norm_num at h
      exact h
    exact (mul_le_mul h₁ hCol hD₀ (by norm_num)).trans_eq (by ring)
  unfold shortDerivativePrice
  change C₀*Real.sqrt (16/(M*v)*(B^2*Y))*X + _ ≤ _
  apply add_le_add
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hFirst hC₀) hX' hX (by positivity)).trans_eq (by ring)
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC
    exact (mul_le_mul_of_nonneg_left hLast (by positivity)).trans_eq (by ring)

theorem short_seed_derivative_schedule {β r A v C R C₀ F D c s K X Y D₀ Θ : ℝ}
    (hβ : 1 ≤ β) (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 1 ≤ A) (hv : 0 < v)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hF : 0 ≤ F)
    (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hK' : K ≤ 2) (hX : 0 ≤ X) (hX' : X ≤ 2) (hY : Y ≤ 2*v)
    (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D) (hCol : D₀ ≤ 2*(D*width r A)^2)
    (hΘ : 0 ≤ Θ) (hSmall : r^(3/10:ℝ)*A^2 ≤ 1) (j m : ℕ)
    (hW : upperTotalSpan r A j m ≤ r^(199/200:ℝ))
    (hRow : C₀ ≤ F*Θ*width r A)
    (hClock : s/(β^2*A/r^3) ≤ Θ*r^3*A^(-(1/10:ℝ))) :
    shortDerivativePrice β r A v C (R*upperTotalSpan r A j m) C₀ c s K X Y D₀ j m ≤
      (16*F*R+336*C*triangleDepthConstant*Real.sqrt c+32*C*F*D)*
        ((j:ℝ)+1)*((m:ℝ)+1)^2*Θ*r^3*A^(-(1/50:ℝ)) := by
  let M := β^2*A/r^3
  let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
  let z := ((j:ℝ)+1)*((m:ℝ)+1)^2
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hU := upperTotalSpan_pos hr (zero_lt_one.trans_le hA) j m
  have hτ : 0 ≤ upperTriangleTerminal r A j m := by unfold upperTriangleTerminal; positivity
  have hS := shortDerivativePrice_simple (c:=c) (s:=s) hβ hr hA hv hC
    (mul_nonneg hR hU.le) hC₀ hK hK' hX hX' hY hD₀ hD hCol j m
  have hSmooth := short_smooth_clock_scale hβ hr hr₁ hA hW
  have hFirst : 16*C₀*(R*upperTotalSpan r A j m)*Real.sqrt (1/M) ≤
      16*F*R*Θ*r^3*A^(-(1/50:ℝ)) := by
    have h1 : C₀*r^(23/10:ℝ) ≤ F*(Θ*r^3/A) := by
      have h := mul_le_mul_of_nonneg_right hRow (Real.rpow_nonneg hr.le (23/10:ℝ))
      exact h.trans ((by ring : F*Θ*width r A*r^(23/10:ℝ) =
        F*(Θ*width r A*r^(23/10:ℝ))).le.trans
        (mul_le_mul_of_nonneg_left (short_seed_smooth_scale hΘ hr hA hSmall) hF))
    have h2 : Θ*r^3/A ≤ Θ*r^3*A^(-(1/50:ℝ)) := by
      rw [div_eq_mul_inv,← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
    calc
      _ = (16*R)*C₀*(upperTotalSpan r A j m*Real.sqrt (1/M)) := by ring
      _ ≤ (16*R)*C₀*r^(23/10:ℝ) := mul_le_mul_of_nonneg_left hSmooth (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hF)) (by positivity)).trans_eq (by ring)
  have hMid : 16*(J:ℝ)*Real.sqrt c*s/M ≤
      336*triangleDepthConstant*Real.sqrt c*z*Θ*r^3*A^(-(1/50:ℝ)) := by
    have hh := short_seed_main hr hA hΘ hs hβ j m hClock
    convert mul_le_mul_of_nonneg_left hh (show 0 ≤ 16*Real.sqrt c by positivity) using 1 <;>
      dsimp only [z,J,M] <;> ring
  have hEnd : 8*C₀*D*upperTriangleTerminal r A j m*width r A ≤
      32*F*D*Θ*r^3*A^(-(1/50:ℝ)) := by
    calc
      _ ≤ 8*(F*Θ*width r A)*D*upperTriangleTerminal r A j m*width r A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRow (by norm_num)) hD) hτ) (by unfold width; positivity)
      _ = (8*F*D)*(Θ*width r A*upperTriangleTerminal r A j m*width r A) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (short_seed_terminal hβ hr hA hΘ j m) (by positivity)).trans_eq (by ring)
  refine hS.trans ((add_le_add hFirst (mul_le_mul_of_nonneg_left (add_le_add hMid hEnd) hC)).trans ?_)
  have hp : 0 ≤ Θ*r^3*A^(-(1/50:ℝ)) := by positivity
  calc
    _ ≤ (16*F*R+336*C*triangleDepthConstant*Real.sqrt c+32*C*F*D)*z*(Θ*r^3*A^(-(1/50:ℝ))) := by
      nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ 16*F*R by positivity) (sub_nonneg.mpr hz)) hp,
        mul_nonneg (mul_nonneg (show 0 ≤ 32*C*F*D by positivity) (sub_nonneg.mpr hz)) hp]
    _ = _ := by unfold z; ring

end
end SKSharp.UpperFlank
