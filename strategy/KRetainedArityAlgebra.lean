module
public import KRetainedScalarPolynomial

@[expose] public section

open scoped Classical BigOperators

namespace SKSharp.Scalar
noncomputable section

variable {n : ℕ}

theorem productExcept_mul (V : Fin n → ℝ) (i : Fin n) :
    V i*productExcept V i = ∏ i, V i :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

theorem productExceptTwo_mul (V : Fin n → ℝ) (i j : Fin n) (hji : j ≠ i) :
    V j*productExceptTwo V i j = productExcept V i :=
  Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)

theorem productExceptTwo_comm (V : Fin n → ℝ) (i j : Fin n) :
    productExceptTwo V i j = productExceptTwo V j i := by
  unfold productExceptTwo
  congr 1
  ext k
  simp [and_comm]

private theorem sum_except_const (i : Fin n) (c : ℝ) :
    (∑ j : Fin n, if j = i then 0 else c) = ((n:ℝ)-1)*c := by
  have he (j : Fin n) : (if j = i then 0 else c) = c-(if j = i then c else 0) := by split <;> ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

def retainedCrossing {n : ℕ} (V D E : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if j = i then 0 else D i*E j*productExceptTwo V i j

theorem retainedScalarPolynomial_twoFeatures (A m₁ m₂ : ℝ) (V D E : Fin n → ℝ) :
    let U (i : Fin n) := D i+A*m₁*V i
    let W (j : Fin n) := E j+A*m₂*V j
    let a := A-(n:ℝ)*A
    let b := A-((n:ℝ)+1)*A
    (∑ i, U i*((∑ j, if j=i then 0 else W j*productExceptTwo V i j)+a*m₂*productExcept V i))+
      a*((∑ j, W j*(m₁*productExcept V j))+b*(m₁*m₂*(∏ i,V i))) =
      retainedCrossing V D E := by
  intro U W a b
  let P := ∏ i,V i
  let R (i : Fin n) := ∑ j, if j = i then 0 else E j*productExceptTwo V i j
  have hW (i : Fin n) :
      (∑ j, if j=i then 0 else W j*productExceptTwo V i j)+a*m₂*productExcept V i = R i := by
    have he (j : Fin n) : (if j=i then 0 else W j*productExceptTwo V i j) =
        (if j=i then 0 else E j*productExceptTwo V i j)+(if j=i then 0 else A*m₂*productExcept V i) := by
      by_cases hji : j = i
      · simp only [hji,ite_true,add_zero]
      · simp only [hji,ite_false,W,add_mul,mul_assoc,productExceptTwo_mul V i j hji]
    simp only [he,Finset.sum_add_distrib,sum_except_const,R]
    unfold a
    ring
  have hW' : (∑ j, W j*(m₁*productExcept V j))+b*(m₁*m₂*P) =
      ∑ j, E j*(m₁*productExcept V j) := by
    have he (j : Fin n) : W j*(m₁*productExcept V j) = E j*(m₁*productExcept V j)+A*m₁*m₂*P := by
      unfold W
      calc
        (E j+A*m₂*V j)*(m₁*productExcept V j) =
          E j*(m₁*productExcept V j)+A*m₁*m₂*(V j*productExcept V j) := by ring
        _ = _ := by rw [productExcept_mul]
    simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,b]
    ring
  have hRows : (∑ i,U i*R i) = retainedCrossing V D E+
      A*m₁*∑ i, V i*R i := by
    have he (i : Fin n) : U i*R i =
        (∑ j, if j=i then 0 else D i*E j*productExceptTwo V i j)+A*m₁*(V i*R i) := by
      unfold U
      rw [add_mul]
      congr 1
      · unfold R
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp only [mul_zero,mul_assoc]
      · ring
    simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,retainedCrossing]
  have hS : (∑ i, V i*R i) = ((n:ℝ)-1)*∑ j, E j*productExcept V j := by
    simp only [R,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he (i : Fin n) : V i*(if j=i then 0 else E j*productExceptTwo V i j) =
        (if i=j then 0 else E j*productExcept V j) := by
      by_cases hij : i=j
      · simp only [hij,ite_true,mul_zero]
      · simp only [hij,Ne.symm hij,ite_false]
        rw [mul_left_comm,productExceptTwo_comm V i j,productExceptTwo_mul V j i hij]
    simp only [he,sum_except_const]
  simp only [hW]
  change (∑ i,U i*R i)+a*((∑ j,W j*(m₁*productExcept V j))+b*(m₁*m₂*P)) = _
  rw [hW',hRows,hS]
  have he : (∑ j, E j*(m₁*productExcept V j)) = m₁*∑ j,E j*productExcept V j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  unfold a
  ring

theorem retainedScalarPolynomial_crossing (A m : ℝ) (V D E : Fin n → ℝ) :
    retainedScalarPolynomial V (fun i => D i+A*m*V i) (fun j => E j+A*m*V j)
      m (A-(n:ℝ)*A) (A-((n:ℝ)+1)*A) = retainedCrossing V D E := by
  simpa only [retainedScalarPolynomial,pow_two] using retainedScalarPolynomial_twoFeatures A m m V D E

@[simp] theorem retainedCrossing_zero_left (V E : Fin n → ℝ) :
    retainedCrossing V (fun _ => 0) E = 0 := by
  unfold retainedCrossing
  simp only [zero_mul,ite_self,Finset.sum_const_zero]

@[simp] theorem retainedCrossing_zero_right (V D : Fin n → ℝ) :
    retainedCrossing V D (fun _ => 0) = 0 := by
  unfold retainedCrossing
  simp only [mul_zero,zero_mul,ite_self,Finset.sum_const_zero]

end
end SKSharp.Scalar
