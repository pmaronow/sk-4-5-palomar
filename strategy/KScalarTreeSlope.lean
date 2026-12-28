module
public import KScalarForkGate
public import KMovingSpineChart

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def scalarTreeSlopeCap (β : ℝ) (n : ℕ) : ℝ := (n:ℝ)*(Real.exp (β^2))^n

theorem scalarTreeSlopeCap_nonneg (β : ℝ) (n : ℕ) : 0≤ scalarTreeSlopeCap β n := by
  unfold scalarTreeSlopeCap
  positivity

theorem scalarTreeSlopeCap_mono (β : ℝ) : Monotone (scalarTreeSlopeCap β) := by
  intro n m h
  have hE : 1≤Real.exp (β^2) := Real.one_le_exp (sq_nonneg β)
  exact mul_le_mul (Nat.cast_le.mpr h) (pow_le_pow_right₀ hE h) (by positivity) (by positivity)

theorem scalarTreeSlopeCap_add (β : ℝ) (n m : ℕ) :
    scalarTreeSlopeCap β n + scalarTreeSlopeCap β m ≤ scalarTreeSlopeCap β (n+m) := by
  have hE : 1≤Real.exp (β^2) := Real.one_le_exp (sq_nonneg β)
  unfold scalarTreeSlopeCap
  rw [Nat.cast_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (Nat.le_add_right ..)) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (Nat.le_add_left ..)) (by positivity))

theorem scalarTreeSlopeCap_step (β : ℝ) (n : ℕ) :
    scalarTreeSlopeCap β n*Real.exp (β^2) ≤ scalarTreeSlopeCap β (1+n) := by
  unfold scalarTreeSlopeCap
  rw [Nat.add_comm 1 n,pow_succ (Real.exp (β^2)) n,mul_assoc,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

mutual
  theorem scalarTree_spatialSlope_bound (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (a : ClockLevel)
      (T : CompactTree X) (x : ℝ) :
      ‖(scalarTreePayoffJet β hβ μ a T).first x‖ ≤ scalarTreeSlopeCap β T.size := by
    cases T with
    | leaf A =>
      have h : 1≤ scalarTreeSlopeCap β 1 := by
        simpa only [scalarTreeSlopeCap,Nat.cast_one,one_mul,pow_one] using Real.one_le_exp (sq_nonneg β)
      by_cases hp : A.card%2=0
      · rw [scalarTreePayoffJet_first_leaf_even β hβ μ a A hp]
        exact (by norm_num : ‖(0:ℝ)‖≤1).trans h
      · rw [scalarTreePayoffJet_first_leaf_odd β hβ μ a A hp]
        exact (norm_parisiHessian_le_one_all β μ _).trans h
    | fork q cs =>
      let J := scalarForestPayoffJet β hβ μ (max a q) cs
      change ‖transitionFieldDerivative β μ a (max a q) J.first x‖≤ scalarTreeSlopeCap β (1+cs.size)
      exact (transitionFieldDerivative_bound β μ a (max a q)
        (scalarForest_spatialSlope_bound β hβ μ (max a q) cs) x).trans (scalarTreeSlopeCap_step β cs.size)
  termination_by structural T

  theorem scalarForest_spatialSlope_bound (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (a : ClockLevel)
      (cs : CompactForest X) (x : ℝ) :
      ‖(scalarForestPayoffJet β hβ μ a cs).first x‖ ≤ scalarTreeSlopeCap β cs.size := by
    cases cs with
    | nil => simp [scalarForestPayoffJet,BoundedPayoffJet.const,CompactForest.size,scalarTreeSlopeCap]
    | cons T ts =>
      let J := scalarTreePayoffJet β hβ μ a T
      let K := scalarForestPayoffJet β hβ μ a ts
      change ‖J.first x*scalarForestValue β μ a ts x+scalarTreeValue β μ a T x*K.first x‖≤
        scalarTreeSlopeCap β (T.size+ts.size)
      have hA := scalarTree_spatialSlope_bound β hβ μ a T x
      have hB := scalarForest_spatialSlope_bound β hβ μ a ts x
      have hT := (scalarTreeValue_control β μ T a).2 x
      have hts := (scalarForestValue_control β μ ts a).2 x
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (scalarTreeSlopeCap_add β T.size ts.size))
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hts).trans hA
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hT).trans hB
  termination_by structural cs
end

mutual
  @[simp] theorem selectTreeMarks_size (keep : X → Bool) (T : CompactTree X) :
      (selectTreeMarks keep T).size=T.size := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [selectTreeMarks,CompactTree.size,selectForestMarks_size keep cs]
  termination_by structural T

  @[simp] theorem selectForestMarks_size (keep : X → Bool) (cs : CompactForest X) :
      (selectForestMarks keep cs).size=cs.size := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [selectForestMarks,CompactForest.size,selectTreeMarks_size keep T,selectForestMarks_size keep ts]
  termination_by structural cs
end

end
end SKSharp.Scalar
