module
public import ULongCone
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private farClockMass from UFarActual

private theorem span_div_clock {r A M e : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hM : r^(-(3:ℝ))*A ≤ M) :
    (r*A^e)/M ≤ r^4*A^(e-1) := by
  have hM₀ : 0 < r^(-(3:ℝ))*A := mul_pos (Real.rpow_pos_of_pos hr _) hA
  calc
    _ ≤ (r*A^e)/(r^(-(3:ℝ))*A) :=
      div_le_div_of_nonneg_left (by positivity) hM₀ hM
    _ = r^4*(A^e/A) := by
      rw [Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
      field_simp
    _ = _ := by
      have h := Real.rpow_sub hA e 1
      rw [Real.rpow_one] at h
      rw [h]

set_option maxHeartbeats 1300000 in
theorem late_cone_scale {r A M v J K L : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hLate : r^(-(7/20:ℝ)) ≤ A) (hM : r^(-(3:ℝ))*A ≤ M)
    (hv : 0 < v) (hv₁ : v ≤ 1) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    let H := rankWidth r A
    let b := r*A^(49/50:ℝ)
    J ≤ K*L^2*(1/(M*v)+1/(M*b)) →
    b/M+H*Real.sqrt (v*J/M) ≤ (1+Real.sqrt (2*K)*L)*(r^4*A^(-(1/100:ℝ))) := by
  intro H b hTail
  let P := r^4
  let Y := P*A^(-(1/100:ℝ))
  let X := H/M
  have hA₀ := zero_lt_one.trans_le hA
  have hM₀ := (mul_pos (Real.rpow_pos_of_pos hr (-(3:ℝ))) hA₀).trans_le hM
  have hB : 0 < b := by unfold b; positivity
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hY : 0 < Y := by unfold Y P; positivity
  have hX : 0 ≤ X := div_nonneg hH.le hM₀.le
  have hBase : X ≤ P*A^(-(249/250:ℝ)) := by
    have h := span_div_clock (e:=1/250) hr hA₀ hM
    norm_num at h
    exact h
  have hBprice : b/M ≤ Y := by
    refine (span_div_clock hr hA₀ hM).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (pow_nonneg hr.le _)
  have hXprice : X ≤ Y := hBase.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (pow_nonneg hr.le _))
  have hXsqrt : X/Real.sqrt b ≤ Y := by
    have hFactor : r^(-(1/2:ℝ)) ≤ A^(10/7:ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hLate (by norm_num : 0 ≤ (10/7:ℝ))
      rwa [← Real.rpow_mul hr.le,show (-(7/20:ℝ))*(10/7) = -(1/2) by norm_num] at h
    have hS : Real.sqrt b = r^(1/2:ℝ)*A^(49/100:ℝ) := by
      unfold b
      rw [Real.sqrt_eq_rpow,Real.mul_rpow hr.le (Real.rpow_nonneg hA₀.le _),← Real.rpow_mul hA₀.le]
      norm_num
    calc
      _ ≤ (P*A^(-(249/250:ℝ)))/Real.sqrt b := div_le_div_of_nonneg_right hBase (Real.sqrt_nonneg _)
      _ = P*(r^(-(1/2:ℝ))*A^(-(743/500:ℝ))) := by
        rw [hS,Real.rpow_neg hr.le,div_eq_mul_inv,mul_inv_rev]
        have he : A^(-(249/250:ℝ))*(A^(49/100:ℝ))⁻¹ = A^(-(743/500:ℝ)) := by
          rw [← Real.rpow_neg hA₀.le,← Real.rpow_add hA₀]
          norm_num
        linear_combination P*(r^(1/2:ℝ))⁻¹*he
      _ ≤ P*(A^(10/7:ℝ)*A^(-(743/500:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg hA₀.le _))
          (pow_nonneg hr.le _)
      _ ≤ _ := by
        rw [← Real.rpow_add hA₀]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (pow_nonneg hr.le _)
  have hSquare : X^2+X^2/b ≤ 2*Y^2 := by
    have h₁ := pow_le_pow_left₀ hX hXprice 2
    have h₂ := pow_le_pow_left₀ (div_nonneg hX (Real.sqrt_nonneg _)) hXsqrt 2
    rw [div_pow,Real.sq_sqrt hB.le] at h₂
    linarith only [h₁,h₂]
  have hCone : H*Real.sqrt (v*J/M) ≤ (Real.sqrt (2*K)*L)*Y := by
    have hLeft : 0 ≤ H*Real.sqrt (v*J/M) := mul_nonneg hH.le (Real.sqrt_nonneg _)
    have hRight : 0 ≤ (Real.sqrt (2*K)*L)*Y := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL) hY.le
    apply (sq_le_sq₀ hLeft hRight).1
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ v*J/M)]
    have hV : H^2*(v/M*J) ≤ K*L^2*(X^2+X^2/b) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTail (by positivity : 0 ≤ v/M))
        (sq_nonneg H)).trans ?_
      have he : H^2*(v/M*(K*L^2*(1/(M*v)+1/(M*b)))) = K*L^2*(X^2+v*(X^2/b)) := by
        unfold X
        field_simp [hM₀.ne',hv.ne',hB.ne']
      rw [he]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hv₁)) (by positivity)
    rw [show v*J/M = v/M*J by ring]
    refine hV.trans ((mul_le_mul_of_nonneg_left hSquare (by positivity)).trans_eq ?_)
    rw [mul_pow (Real.sqrt (2*K)*L) Y, mul_pow (Real.sqrt (2*K)) L,
      Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)*K)]
    ring
  exact (add_le_add hBprice hCone).trans_eq (by unfold Y P; ring)

theorem late_actualCone_price (D : Trial) (hD : MomentTrial D) (hρ : hardStart D.N ≤ D.ρ)
    (ht : D.ρ ≤ 1) (i : ℕ) (hv₁ : bandValue D.s i ≤ 1)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict (cdfBand D i)) {Q : ℝ} (hQ : 0 ≤ Q)
    (hRange : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ Q*bandValue D.s i)
    {π : Measure (Level×Level)} (hπ : π.map Prod.fst ≤ (2:ℝ≥0∞) • η) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let H := rankWidth r A
    let b := r*A^(49/50:ℝ)
    let M := clockMass D.N D.β D.ρ
    let v := bandValue D.s i
    let cβ := 512*(1+Real.log (1+D.β^2))*(5+4*Q)
    r^(-(7/20:ℝ)) ≤ A →
    b/M+H*Real.sqrt (v*actualCone D b π/M) ≤
      (1+Real.sqrt (2*cβ)*logSize D.N)*(pressureBudget D.N*A^(-(1/100:ℝ))) := by
  intro r A H b M v cβ hLate
  have hr := radius_pos D.positiveSize
  have hA := (centerScales D hρ).1
  have hb : r ≤ b := le_mul_of_one_le_right hr.le (Real.one_le_rpow hA (by norm_num))
  have hLog : 0 ≤ Real.log (1+D.β^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hcβ : 0 ≤ cβ := by unfold cβ; positivity
  exact late_cone_scale hr hA hLate (farClockMass D.positiveSize hD.2.1 hD.2.2.1)
    (Geometry.bandValue_pos D i) hv₁ (integral_nonneg (actualConeAt_nonneg D b)) hcβ
    (zero_le_one.trans (upperLogSize_ge_one D.N))
    (actualCone_uniform_shell_price D hD i hη hπ hb hQ ht hv₁ hRange)

end
end SKSharp.UpperFlank
