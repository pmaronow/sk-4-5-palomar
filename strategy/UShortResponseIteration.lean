module
public import UShortResponseRows

@[expose] public section

open MeasureTheory Filter

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.History

set_option maxHeartbeats 1700000 in
theorem short_response_iteration {T : Type*} [MeasurableSpace T] (χ : Measure T)
    (R : ShortResponseValues T) (δ : ℕ → T → ℝ) {κ r A Θ S E C₀ : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 1 ≤ A) (hΘ : 0 ≤ Θ)
    (hS : 0 ≤ S) (hSW : S ≤ Θ*width r A) (hE₀ : 0 ≤ E) (hC₀ : 0 ≤ C₀)
    (hκ : |κ| ≤ 2) (b K d : ℕ)
    (e : ShortResponseEquation χ R δ κ (width r A) d)
    (hδ : ∀ j ≤ d, ∀ᵐ z ∂χ, upperShift r A j ≤ δ j z)
    (hDepth : 1/(2:ℝ)^(d^3) ≤ r^9)
    (hE : E ≤ 3*r^3*A*(shortDyadic b)^2)
    (hInt : ∀ w : Word, w.length ≤ d+1 → Integrable (R.value w) χ)
    (L₁ L₂ E₀ E₁ E₂ E₃ E₄ : ℕ → ℝ)
    (price : ∀ w : Word, w.length ≤ d →
      ShortResponsePrice χ R w (L₁ w.length) (L₂ w.length) (E₀ w.length) (E₁ w.length)
        (E₂ w.length) (E₃ w.length) (E₄ w.length))
    (firstScaled : S*(L₁ 0+L₂ 0) ≤ C₀*shortPolynomial b*Θ*r^3*A^(-(1/50:ℝ)))
    (laterScaled : ∀ j, 1 ≤ j → j ≤ d →
      L₁ j+L₂ j ≤ (2:ℝ)^(K*(j+1)^2)*shortEnvelope A b*r^2)
    (unscaled : ∀ j ≤ d, 2*E₀ j+E₁ j+2*E₂ j+2*E₃ j+2*E₄ j ≤
      (2:ℝ)^(K*(j+1)^2)*shortEnvelope A b*E)
    (terminal : ∀ w : Word, w.length=d+1 → listAbs χ (R.value w) ≤ (2:ℝ)^(K*(d+2)^2)) :
    let C := C₀+3*(2:ℝ)^(K+1)+9*(2:ℝ)^((5*(4*(K+1))+1)^3)
    S*listAbs χ (R.value []) ≤
      C*shortPolynomial b*Θ*r^3*(A^(-(1/100:ℝ))+A^(-(10:ℝ))*(shortDyadic b)^2) := by
  let W := width r A
  let U (j : ℕ) := listAbs χ (combine j R.value)
  let G := shortEnvelope A b
  let err (j : ℕ) := 2*E₀ j+E₁ j+2*E₂ j+2*E₃ j+2*E₄ j
  have hA₀ := zero_lt_one.trans_le hA
  have hW : 0 ≤ W := by unfold W width; positivity
  have hG : 0 ≤ G := by unfold G shortEnvelope shortPolynomial; positivity
  have hU (j : ℕ) : 0 ≤ U j := listAbs_nonneg χ _
  have hComb (j : ℕ) (hj : j ≤ d+1) : Integrable (combine j R.value) χ := by
    have h := History.preserve (Q:=fun f => Integrable f χ)
      (fun _ _ h₁ h₂ => h₁.sub h₂) (fun w hw => hInt w (hw ▸ hj))
    exact h
  have hStep (j : ℕ) (hj : j ≤ d) : U j ≤
      (2:ℝ)^j*(L₁ j+L₂ j+err j/upperShift r A j)+(2*W/upperShift r A j)*U (j+1) :=
    e.step (upperShift_pos hr hA₀ j) hW hκ j hj (hδ j hj) (hComb (j+1) (by omega))
      (fun w hw => by simpa only [hw] using price w (hw ▸ hj))
  have hEnd : U (d+1) ≤ (2:ℝ)^((K+1)*(d+2)^2) :=
    ((signed_history_abs χ R.value (d+1) (fun w hw => ⟨hInt w hw.le,terminal w hw⟩)).2.trans
      (History.absorb (d+1) K))
  have hLater (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ d) : U j ≤
      (2:ℝ)^((K+1)*(j+1)^2)*G*(r^2+E/upperShift r A j)+(2*W/upperShift r A j)*U (j+1) := by
    have hH := upperShift_pos hr hA₀ j
    have h₁ := (add_le_add (laterScaled j h1 hj) (div_le_div_of_nonneg_right (unscaled j hj) hH.le)).trans_eq
      (by unfold G; ring : _ = (2:ℝ)^(K*(j+1)^2)*G*(r^2+E/upperShift r A j))
    refine (hStep j hj).trans (add_le_add ?_ le_rfl)
    calc
      _ ≤ (2:ℝ)^j*((2:ℝ)^(K*(j+1)^2)*G*(r^2+E/upperShift r A j)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = ((2:ℝ)^j*(2:ℝ)^(K*(j+1)^2))*G*(r^2+E/upperShift r A j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (History.absorb j K) hG) (by positivity)
  have hFirst : S*U 0 ≤
      C₀*shortPolynomial b*Θ*r^3*A^(-(1/50:ℝ))+
      (2:ℝ)^(K+1)*G*S*(E/upperShift r A 0)+(2*W/upperShift r A 0)*S*U 1 := by
    have h0 := mul_le_mul_of_nonneg_left (hStep 0 (Nat.zero_le d)) hS
    simp only [pow_zero,one_mul,zero_add] at h0
    have hShift := upperShift_pos hr hA₀ 0
    have hE' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (unscaled 0 (Nat.zero_le d)) hShift.le) hS
    have hD' : (2:ℝ)^(K*(0+1)^2) ≤ (2:ℝ)^(K+1) :=
      pow_le_pow_right₀ (by norm_num) (by simp)
    calc
      _ ≤ S*(L₁ 0+L₂ 0)+S*(err 0/upperShift r A 0)+(2*W/upperShift r A 0)*S*U 1 :=
        h0.trans_eq (by ring)
      _ ≤ _ := add_le_add (add_le_add firstScaled (hE'.trans ?_)) le_rfl
    calc
      _ = (2:ℝ)^(K*(0+1)^2)*G*S*(E/upperShift r A 0) := by unfold G; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD' hG) hS) (div_nonneg hE₀ hShift.le)
  exact upper_short_iteration hr hr₁ hA hΘ hS hSW hE₀ hC₀ b (K+1) d U hE hU hDepth hFirst hLater hEnd

end
end SKSharp.UpperFlank
