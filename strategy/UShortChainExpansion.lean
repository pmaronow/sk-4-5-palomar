module
public import UShortCenteredSquares

@[expose] public section

open MeasureTheory Set

namespace SKSharp.UpperFlank
noncomputable section

def recenteredChain {T Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → T → Ω → ℝ) : ℕ → T → Ω → ℝ
  | 0,z,p => X 0 z p
  | n+1,z,p => centeredListTest P (recenteredChain P X n) z p * X (n+1) z p

def chainCoefficient {T Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → T → Ω → ℝ) : ℕ → T → ℝ
  | 0,_ => 1
  | n+1,z => -(∫ p,recenteredChain P X n z p ∂P)

def chainSuffix {T Ω : Type*} (X : ℕ → T → Ω → ℝ) (i m : ℕ) (z : T) (p : Ω) :=
  ∏ j ∈ Finset.Ico i m,X j z p

theorem recenteredChain_joint {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : ℕ → T → Ω → ℝ}
    (hX : ∀ j, Measurable (Function.uncurry (X j))) (n : ℕ) :
    Measurable (Function.uncurry (recenteredChain P X n)) := by
  induction n with
  | zero => exact hX 0
  | succ n ih => exact (centeredListTest_joint P ih).mul (hX (n+1))

theorem chainCoefficient_measurable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : ℕ → T → Ω → ℝ}
    (hX : ∀ j, Measurable (Function.uncurry (X j))) (i : ℕ) :
    Measurable (chainCoefficient P X i) := by
  cases i with
  | zero => exact measurable_const
  | succ i => exact (recenteredChain_joint P hX i).stronglyMeasurable.integral_prod_right'.measurable.neg

theorem chainSuffix_joint {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] (X : ℕ → T → Ω → ℝ)
    (hX : ∀ j, Measurable (Function.uncurry (X j))) (i m : ℕ) :
    Measurable (Function.uncurry (chainSuffix X i m)) := by
  change Measurable (fun a : T×Ω => ∏ j ∈ Finset.Ico i m,X j a.1 a.2)
  exact Finset.measurable_prod _ fun j _ => hX j

theorem recenteredChain_expand {T Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → T → Ω → ℝ) (n : ℕ) (z : T) (p : Ω) :
    recenteredChain P X n z p =
      ∑ i ∈ Finset.range (n+1),chainCoefficient P X i z*chainSuffix X i (n+1) z p := by
  induction n with
  | zero => simp [recenteredChain,chainCoefficient,chainSuffix,Nat.Ico_succ_singleton]
  | succ n ih =>
    have he : (∑ i ∈ Finset.range (n+1),chainCoefficient P X i z*chainSuffix X i (n+1+1) z p) =
        (∑ i ∈ Finset.range (n+1),chainCoefficient P X i z*chainSuffix X i (n+1) z p)*X (n+1) z p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [chainSuffix,Finset.prod_Ico_succ_top (Finset.mem_range.mp hi).le,← mul_assoc]
      rfl
    rw [recenteredChain,centeredListTest,Finset.sum_range_succ,he,← ih]
    simp only [chainCoefficient,chainSuffix,Nat.Ico_succ_singleton,Finset.prod_singleton]
    ring

set_option maxHeartbeats 1150000 in
theorem chainCoefficient_bound {T Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : ℕ → T → Ω → ℝ} {S : ℝ} (hS : 0 ≤ S) (z : T) (m : ℕ)
    (hInt : ∀ i k, i < k → k ≤ m → Integrable (chainSuffix X i k z) P)
    (hL1 : ∀ i k, i < k → k ≤ m → (∫ p,|chainSuffix X i k z p| ∂P) ≤ S^(k-i)) :
    ∀ i ≤ m, |chainCoefficient P X i z| ≤ (2*S)^i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => simp [chainCoefficient]
    | succ i =>
      have hEq : (∫ p,recenteredChain P X i z p ∂P) =
          ∑ j ∈ Finset.range (i+1),chainCoefficient P X j z*(∫ p,chainSuffix X j (i+1) z p ∂P) := by
        simp_rw [recenteredChain_expand]
        rw [integral_finsetSum _ (fun j hj => (hInt j _ (Finset.mem_range.mp hj) hi).const_mul _)]
        simp_rw [integral_const_mul]
      rw [chainCoefficient,abs_neg,hEq]
      calc
        _ ≤ ∑ j ∈ Finset.range (i+1),|chainCoefficient P X j z| * |∫ p,chainSuffix X j (i+1) z p ∂P| := by
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun j => chainCoefficient P X j z*(∫ p,chainSuffix X j (i+1) z p ∂P)) (Finset.range (i+1))
        _ ≤ ∑ j ∈ Finset.range (i+1),2^j*S^(i+1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          calc
            _ ≤ (2*S)^j*S^(i+1-j) := mul_le_mul (ih j hj' (hj'.le.trans hi))
              ((abs_integral_le_integral_abs).trans (hL1 j _ hj' hi)) (abs_nonneg _) (by positivity)
            _ = _ := by rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hj'.le]
        _ = (∑ j ∈ Finset.range (i+1),(2:ℝ)^j)*S^(i+1) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS _)
          have h (j : ℕ) : (∑ k ∈ Finset.range j,(2:ℝ)^k) + 1 = 2^j := by
            induction j with
            | zero => simp
            | succ j ih => rw [Finset.sum_range_succ,pow_succ]; linarith only [ih]
          linarith only [h (i+1)]

end
end SKSharp.UpperFlank
