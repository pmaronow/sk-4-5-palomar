module
public import URankSchedule
public import Iteration

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

def shortPolynomial (j : ℕ) : ℝ := ((j:ℝ)+1)^200

def shortDyadic (j : ℕ) : ℝ := 2^j

def shortEnvelope (A : ℝ) (j : ℕ) : ℝ := A^2000*shortPolynomial j

private theorem upper_width_le {r A : ℝ} (hr : 0 ≤ r) (hA : 1 ≤ A) : width r A ≤ r*A := by
  unfold width
  apply mul_le_mul_of_nonneg_left _ hr
  exact (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (89/100:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one A)

private theorem upper_shift_lower {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (i : ℕ) :
    r*A^upperShiftExponent ≤ upperShift r A i := by
  unfold upperShift
  exact le_mul_of_one_le_right (by positivity [zero_le_one.trans hA]) (one_le_pow₀ (by norm_num))

private theorem upper_ratio {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (i : ℕ) :
    2*width r A/upperShift r A i ≤ (A/A^upperShiftExponent)/(2:ℝ)^(16*(i+1)^2) := by
  let J := upperShiftExponent
  have h0 := zero_lt_one.trans_le hA
  have hPow : (2:ℝ)*2^(16*(i+1)^2) ≤ 2^(32*(i+1)^2) := by
    rw [← pow_succ']
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith only [show 1 ≤ (i+1)^2 by exact Nat.one_le_pow _ _ (by omega)]
  have hTwo : (2:ℝ)/2^(32*(i+1)^2) ≤ 1/2^(16*(i+1)^2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hPow)
  calc
    _ ≤ 2*(r*A)/upperShift r A i := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (upper_width_le hr.le hA) (by norm_num))
        (upperShift_pos hr h0 i).le
    _ = (A/A^J)*(2/2^(32*(i+1)^2)) := by
      unfold upperShift J
      field_simp
    _ ≤ (A/A^J)*(1/2^(16*(i+1)^2)) := mul_le_mul_of_nonneg_left hTwo (by positivity)
    _ = _ := by ring

private theorem upper_gain {A : ℝ} (hA : 1 ≤ A) :
    A^2002/A^upperShiftExponent ≤ A^(-(100:ℝ)) := by
  rw [← Real.rpow_natCast A 2002,← Real.rpow_natCast A upperShiftExponent,
    ← Real.rpow_sub (zero_lt_one.trans_le hA)]
  exact Real.rpow_le_rpow_of_exponent_le hA (by unfold upperShiftExponent; norm_num)

private theorem upper_division {r A E : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j i : ℕ)
    (hE : E ≤ 3*r^3*A*(shortDyadic j)^2) :
    E/upperShift r A i ≤ 3*r^2*(shortDyadic j)^2*(A/A^upperShiftExponent) := by
  have hA₀ := zero_lt_one.trans_le hA
  calc
    _ ≤ (3*r^3*A*(shortDyadic j)^2)/(r*A^upperShiftExponent) :=
      div_le_div₀ (by positivity) hE (by positivity) (upper_shift_lower hr hA i)
    _ = _ := by field_simp

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2400000 in
theorem upper_short_iteration {r A Θ S E C₀ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hA : 1 ≤ A) (hΘ : 0 ≤ Θ) (hS : 0 ≤ S) (hSW : S ≤ Θ*width r A)
    (hE₀ : 0 ≤ E) (hC₀ : 0 ≤ C₀) (j K d : ℕ) (U : ℕ → ℝ)
    (hE : E ≤ 3*r^3*A*(shortDyadic j)^2)
    (hU : ∀ i, 0 ≤ U i)
    (hDepth : 1/(2:ℝ)^(d^3) ≤ r^9)
    (hFirst : S*U 0 ≤
      C₀*shortPolynomial j*Θ*r^3*A^(-(1/50:ℝ)) +
      (2:ℝ)^K*shortEnvelope A j*S*(E/upperShift r A 0) +
      (2*width r A/upperShift r A 0)*S*U 1)
    (hStep : ∀ i, 1 ≤ i → i ≤ d → U i ≤
      (2:ℝ)^(K*(i+1)^2)*shortEnvelope A j*(r^2+E/upperShift r A i) +
      (2*width r A/upperShift r A i)*U (i+1))
    (hTerminal : U (d+1) ≤ (2:ℝ)^(K*(d+2)^2)) :
    let C := C₀+3*(2:ℝ)^K+9*(2:ℝ)^((5*(4*K)+1)^3)
    S*U 0 ≤ C*shortPolynomial j*Θ*r^3*(A^(-(1/100:ℝ))+A^(-(10:ℝ))*(shortDyadic j)^2) := by
  let W := width r A
  let J := upperShiftExponent
  let Z := shortDyadic j
  let P := shortPolynomial j
  let G := shortEnvelope A j
  let B := (2:ℝ)^((5*(4*K)+1)^3)
  let Q := G*r^2*(1+3*Z^2)
  let a := A/A^J
  have hA₀ := zero_lt_one.trans_le hA
  have hZ : 0 < Z := by unfold Z shortDyadic; positivity
  have hP : 1 ≤ P := by
    unfold P shortPolynomial
    exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) j))
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hP
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hB : 0 ≤ B := by unfold B; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have ha₁ : a ≤ 1 := by
    apply (div_le_one (pow_pos hA₀ _)).mpr
    exact le_self_pow₀ hA (by unfold J upperShiftExponent; decide)
  have hSumCost (i : ℕ) : E/upperShift r A i ≤ 3*r^2*Z^2 :=
    (upper_division hr hA j i hE).trans (mul_le_of_le_one_right (by positivity) ha₁)
  have hRatio (i : ℕ) : 2*W/upperShift r A i ≤ a/(2:ℝ)^(16*(i+1)^2) := upper_ratio hr hA i
  have hRatio₀ : 2*W/upperShift r A 0 ≤ a := (hRatio 0).trans
    (div_le_self ha (one_le_pow₀ (by norm_num)))
  have hDepth' : 1/(2:ℝ)^(d^3) ≤ Q := by
    have h9 : r^9 ≤ r^2 := pow_le_pow_of_le_one hr.le hr₁ (by decide)
    have hQ' : r^2 ≤ Q := by
      calc
        _ ≤ G*r^2 := le_mul_of_one_le_left (sq_nonneg r) hG
        _ ≤ Q := le_mul_of_one_le_right (mul_nonneg hG₀ (sq_nonneg r))
          (le_add_of_nonneg_right (by positivity))
    exact hDepth.trans (h9.trans hQ')
  have hKidx (i : ℕ) : K*(i+2)^2 ≤ (4*K)*(i+1)^2 := by
    have h : i+2 ≤ 2*(i+1) := by omega
    have hh := Nat.mul_le_mul_left K (Nat.pow_le_pow_left h 2)
    exact hh.trans_eq (by ring)
  have hLater : U 1 ≤ 3*B*Q := by
    have hb := finiteIteration (4*K) d Q hQ (fun i => U (i+1)) ?_
      (hTerminal.trans (pow_le_pow_right₀ (by norm_num) (hKidx d)))
    · refine hb.trans ?_
      change B*(2*Q+1/(2:ℝ)^(d^3)) ≤ 3*B*Q
      exact (mul_le_mul_of_nonneg_left (add_le_add_right hDepth' (2*Q)) (by unfold B; positivity)).trans_eq (by ring)
    intro i hi
    have hi' : i+1 ≤ d := by omega
    have hConst : (2:ℝ)^(K*(i+2)^2) ≤ (2:ℝ)^((4*K)*(i+1)^2) :=
      pow_le_pow_right₀ (by norm_num) (hKidx i)
    have hPrice : G*(r^2+E/upperShift r A (i+1)) ≤ Q := by
      refine (mul_le_mul_of_nonneg_left (add_le_add_right (hSumCost (i+1)) (r^2))
        (zero_le_one.trans hG)).trans_eq ?_
      unfold Q
      ring
    have hCarry : 2*W/upperShift r A (i+1) ≤ (2:ℝ)^(4*K)/2^(16*(i+1)^2) := by
      refine (hRatio (i+1)).trans ?_
      exact div_le_div₀ (by positivity) (ha₁.trans (one_le_pow₀ (by norm_num)))
        (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
    refine (hStep (i+1) (by omega) hi').trans ?_
    rw [mul_assoc ((2:ℝ)^(K*(i+2)^2))]
    apply add_le_add
    · exact mul_le_mul hConst hPrice
        (mul_nonneg hG₀ (add_nonneg (sq_nonneg r) (div_nonneg hE₀ (upperShift_pos hr hA₀ _).le)))
        (by positivity)
    · exact mul_le_mul_of_nonneg_right hCarry (hU _)
  have hSW' : S ≤ Θ*(r*A) := hSW.trans (mul_le_mul_of_nonneg_left (upper_width_le hr.le hA) hΘ)
  have hGain : A^2002/A^J ≤ A^(-(100:ℝ)) := upper_gain hA
  have hTail : (2*W/upperShift r A 0)*S*U 1 ≤
      3*B*P*Θ*r^3*(1+3*Z^2)*A^(-(100:ℝ)) := by
    calc
      _ ≤ a*(Θ*(r*A))*(3*B*Q) := by
        have hratio₀ : 0 ≤ 2*W/upperShift r A 0 := by unfold W width; positivity [upperShift_pos hr hA₀ 0]
        exact mul_le_mul (mul_le_mul hRatio₀ hSW' hS ha) hLater (hU 1) (by positivity)
      _ = (3*B*P*Θ*r^3*(1+3*Z^2))*(A^2002/A^J) := by
        unfold a Q G shortEnvelope B J
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGain (by positivity)
  have hDiv : (2:ℝ)^K*G*S*(E/upperShift r A 0) ≤
      3*(2:ℝ)^K*P*Θ*r^3*Z^2*A^(-(100:ℝ)) := by
    calc
      _ ≤ (2:ℝ)^K*G*(Θ*(r*A))*(3*r^2*Z^2*a) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSW' (mul_nonneg (by positivity) hG₀))
          (upper_division hr hA j 0 hE) (div_nonneg hE₀ (upperShift_pos hr hA₀ 0).le)
          (mul_nonneg (mul_nonneg (by positivity) hG₀) (mul_nonneg hΘ (mul_nonneg hr.le hA₀.le)))
      _ = (3*(2:ℝ)^K*P*Θ*r^3*Z^2)*(A^2002/A^J) := by
        unfold G shortEnvelope a J
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGain (by positivity)
  have hpow₁ : A^(-(100:ℝ)) ≤ A^(-(1/100:ℝ)) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hpow₂ : A^(-(100:ℝ)) ≤ A^(-(10:ℝ)) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hpow₀ : A^(-(1/50:ℝ)) ≤ A^(-(1/100:ℝ)) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  change S*U 0 ≤ (C₀+3*(2:ℝ)^K+9*B)*P*Θ*r^3*(A^(-(1/100:ℝ))+A^(-(10:ℝ))*Z^2)
  refine hFirst.trans ((add_le_add (add_le_add le_rfl hDiv) hTail).trans ?_)
  calc
    _ = (C₀*P*Θ*r^3)*A^(-(1/50:ℝ)) +
        (3*B*P*Θ*r^3)*A^(-(100:ℝ)) +
        ((3*(2:ℝ)^K+9*B)*P*Θ*r^3*Z^2)*A^(-(100:ℝ)) := by ring
    _ ≤ (C₀*P*Θ*r^3)*A^(-(1/100:ℝ)) +
        (3*B*P*Θ*r^3)*A^(-(1/100:ℝ)) +
        ((3*(2:ℝ)^K+9*B)*P*Θ*r^3*Z^2)*A^(-(10:ℝ)) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpow₀ (by positivity [zero_le_one.trans hP]))
        (mul_le_mul_of_nonneg_left hpow₁ (by positivity [zero_le_one.trans hP])))
        (mul_le_mul_of_nonneg_left hpow₂ (by positivity [zero_le_one.trans hP]))
    _ ≤ _ := by
      have h1 : 0 ≤ (3*(2:ℝ)^K+6*B)*P*Θ*r^3*A^(-(1/100:ℝ)) := by positivity [zero_le_one.trans hP]
      have h2 : 0 ≤ C₀*P*Θ*r^3*A^(-(10:ℝ))*Z^2 := by positivity [zero_le_one.trans hP]
      linarith only [h1,h2]

end
end SKSharp.UpperFlank
