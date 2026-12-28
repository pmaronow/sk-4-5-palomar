module
public import LowerLagSquare

@[expose] public section

open MeasureTheory Finset SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

def dyadicLag (d : ℝ) (i : ℕ) : ℝ := d/(4*2^i)

theorem dyadicLag_pos {d : ℝ} (hd : 0 < d) (i : ℕ) : 0 < dyadicLag d i := by
  unfold dyadicLag
  positivity

theorem dyadicLag_le {d : ℝ} (hd : 0 ≤ d) (i : ℕ) : dyadicLag d i ≤ d/4 := by
  unfold dyadicLag
  apply div_le_div_of_nonneg_left hd (by norm_num : (0:ℝ) < 4)
  have h : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)

theorem dyadicLag_succ (d : ℝ) (i : ℕ) : 2*dyadicLag d (i+1) = dyadicLag d i := by
  unfold dyadicLag
  rw [pow_succ]
  ring

def lagStep (D : Trial) (u z : ℝ) (ω : Point D) : Field D.N :=
  realPath D (z-u) ω-realPath D (z-2*u) ω

theorem lagStep_square (D : Trial) (u z : ℝ) (ω : Point D) :
    ‖lagStep D u z ω‖^2 = lagSquare D u z ω := rfl

theorem lagStep_norm (D : Trial) (u z : ℝ) (ω : Point D) :
    ‖lagStep D u z ω‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (realPath_norm D _ _) (realPath_norm D _ _)).trans_eq (by norm_num))

theorem dyadicLag_decompose (D : Trial) (d z : ℝ) (j : ℕ) (ω : Point D) :
    realPath D z ω = realPath D (z-d/2) ω +
      (∑ i ∈ range j, lagStep D (dyadicLag d i) z ω) +
      (realPath D z ω-realPath D (z-2*dyadicLag d j) ω) := by
  have he (i : ℕ) :
      lagStep D (dyadicLag d i) z ω = realPath D (z-2*dyadicLag d (i+1)) ω -
        realPath D (z-2*dyadicLag d i) ω := by rw [dyadicLag_succ]; rfl
  have h0 : 2*dyadicLag d 0 = d/2 := by unfold dyadicLag; ring
  simp_rw [he, Finset.sum_range_sub (fun i => realPath D (z-2*dyadicLag d i) ω),h0]
  abel

theorem dyadicLag_inner_sq_le (D : Trial) (d z : ℝ) (j : ℕ) (ω : Point D) (y : Field D.N) :
    ⟪realPath D z ω,y⟫_ℝ^2 ≤ 3*⟪realPath D (z-d/2) ω,y⟫_ℝ^2 +
      3*(j:ℝ)*(∑ i ∈ range j, ⟪lagStep D (dyadicLag d i) z ω,y⟫_ℝ^2) +
      3*⟪realPath D z ω-realPath D (z-2*dyadicLag d j) ω,y⟫_ℝ^2 := by
  let f := fun i => ⟪lagStep D (dyadicLag d i) z ω,y⟫_ℝ
  let A := ⟪realPath D (z-d/2) ω,y⟫_ℝ
  let B := ∑ i ∈ range j, f i
  let C := ⟪realPath D z ω-realPath D (z-2*dyadicLag d j) ω,y⟫_ℝ
  have h₁ : B^2 ≤ (j:ℝ)*(∑ i ∈ range j, f i ^ 2) := by
    simpa only [B,one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      using sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) f
  have he : ⟪realPath D z ω,y⟫_ℝ = A+B+C := by
    rw [dyadicLag_decompose D d z j ω]
    simp only [inner_add_left, sum_inner, A, B, C, f]
  rw [he]
  change (A+B+C)^2 ≤ 3*A^2 + 3*(j:ℝ)*(∑ i ∈ range j,f i^2) + 3*C^2
  nlinarith only [h₁,sq_nonneg (A-B),sq_nonneg (C-B),sq_nonneg (A-C)]

end
end SKSharp.Path
