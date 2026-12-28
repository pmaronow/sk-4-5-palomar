module
public import UShortDerivativeReceipt
public import UShortActualWeightedHistory

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

theorem short_normalized_derivative_schedule {β r A v C R C₀ D c K X Y D₀ : ℝ}
    (hβ : 1 ≤ β) (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 1 ≤ A) (hv : 0 < v)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀)
    (hK : 0 ≤ K) (hK' : K ≤ 2) (hX : 0 ≤ X) (hX' : X ≤ 2) (hY : Y ≤ 2*v)
    (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D) (hCol : D₀ ≤ 2*(D*width r A)^2) (j m : ℕ)
    (hSpan : upperTotalSpan r A j m ≤ r^(199/200:ℝ)) :
    shortDerivativePrice β r A v C (R*upperTotalSpan r A j m) C₀ c (A^4/width r A) K X Y D₀ j m ≤
      (16*C₀*R+16*C*triangleDepthConstant*Real.sqrt c+32*C*C₀*D)*
        ((j:ℝ)+1)*((m:ℝ)+1)^2*r^2*A^4 := by
  let M := β^2*A/r^3
  let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
  let z := ((j:ℝ)+1)*((m:ℝ)+1)^2
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hU := upperTotalSpan_pos hr (zero_lt_one.trans_le hA) j m
  have hτ : 0 ≤ upperTriangleTerminal r A j m := by unfold upperTriangleTerminal; positivity
  have hS := shortDerivativePrice_simple (c:=c) (s:=A^4/width r A) hβ hr hA hv hC
    (mul_nonneg hR hU.le) hC₀ hK hK' hX hX' hY hD₀ hD hCol j m
  have hSmooth := (short_smooth_clock_scale hβ hr hr₁ hA hSpan).trans
    ((Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num : (2:ℝ) ≤ 23/10)).trans_eq (Real.rpow_natCast r 2))
  have hFirst : 16*C₀*(R*upperTotalSpan r A j m)*Real.sqrt (1/M) ≤ 16*C₀*R*r^2 := by
    calc
      _ = (16*C₀*R)*(upperTotalSpan r A j m*Real.sqrt (1/M)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSmooth (by positivity)
  have hMid : 16*(J:ℝ)*Real.sqrt c*(A^4/width r A)/M ≤
      16*triangleDepthConstant*Real.sqrt c*z*r^2*A^4 := by
    have hLog : 1+Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hA)]
    have hConst : 0 ≤ triangleDepthConstant := by unfold triangleDepthConstant; positivity
    have hDepth : (J:ℝ) ≤ triangleDepthConstant*A*z := by
      calc
        _ ≤ triangleDepthConstant*(1+Real.log A)*((j:ℝ)+1)*((m:ℝ)+1)^2 :=
          triangle_depth_scale hr hA j m
        _ = (triangleDepthConstant*(1+Real.log A))*z := by unfold z; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hConst) (by unfold z; positivity)
    have hK := normalized_main_clock_scale hβ hr hA
    have hW : 0 < width r A := by unfold width; positivity
    have h := mul_le_mul hDepth hK (show 0 ≤ (A^4/width r A)/M by unfold M; positivity)
      (show 0 ≤ triangleDepthConstant*A*z by positivity)
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ 16*Real.sqrt c by positivity) using 1 <;> ring
  have hEnd : 8*C₀*D*upperTriangleTerminal r A j m*width r A ≤ 32*C₀*D*r^2 := by
    rw [mul_assoc (8*C₀*D)]
    exact (mul_le_mul_of_nonneg_left (terminal_normalized_scale hr hA j m) (by positivity)).trans_eq (by ring)
  refine hS.trans ((add_le_add hFirst (mul_le_mul_of_nonneg_left (add_le_add hMid hEnd) hC)).trans ?_)
  have hA₄ := one_le_pow₀ (n:=4) hA
  have hZ : 1 ≤ z*A^4 := one_le_mul_of_one_le_of_one_le hz hA₄
  calc
    _ ≤ (16*C₀*R+16*C*triangleDepthConstant*Real.sqrt c+32*C*C₀*D)*z*r^2*A^4 := by
      nlinarith only [mul_nonneg (show 0 ≤ 16*C₀*R*r^2 by positivity) (sub_nonneg.mpr hZ),
        mul_nonneg (show 0 ≤ 32*C*C₀*D*r^2 by positivity) (sub_nonneg.mpr hZ)]
    _ = _ := by unfold z; ring

theorem natSucc_le_two_pow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) n]

theorem history_coeff_exponential {I : Type*} [Fintype I] (m K L : ℕ) {S : ℝ} {P : I → ℝ}
    (hS : 1 ≤ S) (hScale : S ≤ (2:ℝ)^L*((m:ℝ)+1)^7)
    (hCard : Fintype.card I ≤ m+1) (hP : ∀ i, 0 ≤ P i ∧ P i ≤ (2*S)^m) :
    (Fintype.card I:ℝ)*(∑ i,(P i)^2)*(2:ℝ)^(K*(m+1)^2) ≤
      (2:ℝ)^((K+2*L+18)*(m+1)^2) := by
  let B := (Fintype.card I:ℝ)
  let e := (L+1+7*m)*m
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hB₀ : (Fintype.card I:ℝ) ≤ (m:ℝ)+1 := by
    exact_mod_cast hCard
  have hB' : B ≤ (2:ℝ)^m := hB₀.trans (natSucc_le_two_pow m)
  have hPower : (2*S)^m ≤ (2:ℝ)^e := by
    calc
      _ ≤ (2*((2:ℝ)^L*((m:ℝ)+1)^7))^m :=
        pow_le_pow_left₀ (by positivity [zero_le_one.trans hS]) (mul_le_mul_of_nonneg_left hScale (by norm_num)) _
      _ ≤ (2*((2:ℝ)^L*((2:ℝ)^m)^7))^m := by
        apply pow_le_pow_left₀ (by positivity)
        gcongr
        exact natSucc_le_two_pow m
      _ = _ := by
        unfold e
        rw [← pow_mul,← mul_assoc,← pow_succ',← pow_add,← pow_mul]
        rw [Nat.mul_comm m 7]
  have hSum : (∑ i,(P i)^2) ≤ B*((2:ℝ)^e)^2 := by
    calc
      _ ≤ ∑ _i : I,((2:ℝ)^e)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (hP i).1 ((hP i).2.trans hPower) _
      _ = _ := by simp only [B,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ ((2:ℝ)^m*((2:ℝ)^m*((2:ℝ)^e)^2))*(2:ℝ)^(K*(m+1)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hB' (hSum.trans (mul_le_mul_of_nonneg_right hB' (sq_nonneg _)))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)
    _ = (2:ℝ)^(m+m+2*e+K*(m+1)^2) := by
      rw [← pow_mul,Nat.mul_comm e 2,← pow_add,← pow_add,← pow_add]
      ring_nf
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have h : m+m+2*e+K*(m+1)^2 ≤ (K+2*L+18)*(m+1)^2 := by
        unfold e
        nlinarith [Nat.zero_le (L*m^2),Nat.zero_le (m^2),Nat.zero_le (L*m)]
      exact h

end
end SKSharp.UpperFlank
