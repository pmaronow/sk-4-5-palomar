module
public import KScalarTwoArms
public import KMovingRectangleAlgebra

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat SKSharp.Moving

variable {X : Type}

def scalarArmRectangleCap (A B : ℝ) : ℝ := max 1 (max A (max B (A*B)))

theorem one_le_scalarArmRectangleCap (A B : ℝ) : 1≤ scalarArmRectangleCap A B := le_max_left _ _

theorem maskedScalarTree_twoArms_left_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a p : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (hp : S.cut a≤p)
    (L M R : CompactForest X) (T T' U : CompactTree X) {A : ℝ}
    (hA : ∀ y, ‖maskedScalarTree β μ p keep T' y-maskedScalarTree β μ p keep T y‖≤A) (x : ℝ) :
    ‖maskedScalarTree β μ a keep (scalarTwoArms S p L M R T' U) x -
      maskedScalarTree β μ a keep (scalarTwoArms S p L M R T U) x‖≤A := by
  let W := scalarFixedBranches β μ keep p L M R
  let G := maskedScalarTree β μ p keep U
  let F (V : CompactTree X) (y : ℝ) := W y*(maskedScalarTree β μ p keep V y*G y)
  have hf (V : CompactTree X) : Continuous (F V) :=
    (continuous_scalarFixedBranches β μ keep p L M R).mul
      ((continuous_maskedScalarTree_field β μ p keep V).mul (continuous_maskedScalarTree_field β μ p keep U))
  have hb (V : CompactTree X) (y : ℝ) : ‖F V y‖≤1 := by
    unfold F
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_scalarFixedBranches_le_one β μ keep p L M R y)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_maskedScalarTree_le_one β μ p keep U y)).trans
        (norm_maskedScalarTree_le_one β μ p keep V y))
  simp only [maskedScalarTree_twoArms_eq β μ keep a p S hS hp L M R]
  change ‖scalarForkLift β μ keep a S p (F T') x-scalarForkLift β μ keep a S p (F T) x‖≤A
  rw [←scalarForkLift_sub β μ keep a S p (hf T') (hf T) (hb T') (hb T)]
  apply scalarForkLift_bound
  intro y
  rw [show F T' y-F T y=W y*((maskedScalarTree β μ p keep T' y-maskedScalarTree β μ p keep T y)*G y)
    by unfold F; ring,norm_mul,norm_mul]
  exact ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_scalarFixedBranches_le_one β μ keep p L M R y)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_maskedScalarTree_le_one β μ p keep U y))).trans (hA y)

theorem maskedScalarTree_twoArms_right_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a p : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (hp : S.cut a≤p)
    (L M R : CompactForest X) (T U U' : CompactTree X) {A : ℝ}
    (hA : ∀ y, ‖maskedScalarTree β μ p keep U' y-maskedScalarTree β μ p keep U y‖≤A) (x : ℝ) :
    ‖maskedScalarTree β μ a keep (scalarTwoArms S p L M R T U') x -
      maskedScalarTree β μ a keep (scalarTwoArms S p L M R T U) x‖≤A := by
  have hh := maskedScalarTree_twoArms_left_bound β μ keep a p S hS hp L M R U U' T hA x
  simp only [maskedScalarTree_twoArms_eq β μ keep a p S hS hp L M R] at hh ⊢
  simpa only [mul_comm (maskedScalarTree β μ p keep U' _) (maskedScalarTree β μ p keep T _),
    mul_comm (maskedScalarTree β μ p keep U _) (maskedScalarTree β μ p keep T _)] using hh

theorem maskedScalarTree_twoArms_rectangle (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a p : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (hp : S.cut a≤p)
    (F G H : CompactForest X) (L R : StieltjesFunction Level) (T U : Level→ CompactTree X)
    (A B : ℝ)
    (hX : ∀ q r : Level, q≤r → ∀ x, ‖maskedScalarTree β μ p keep (T r) x-
      maskedScalarTree β μ p keep (T q) x‖≤A*(L r-L q))
    (hY : ∀ q r : Level, q≤r → ∀ x, ‖maskedScalarTree β μ p keep (U r) x-
      maskedScalarTree β μ p keep (U q) x‖≤B*(R r-R q))
    (x : ℝ) :
    Rectangle L R (scalarArmRectangleCap A B)
      (fun q r => maskedScalarTree β μ a keep (scalarTwoArms S p F G H (T q) (U r)) x) := by
  let C := scalarArmRectangleCap A B
  have hc₀ : 1≤C := one_le_scalarArmRectangleCap _ _
  have hc₁ : A≤C := (le_max_left A (max B (A*B))).trans (le_max_right 1 _)
  have hc₂ : B≤C := (le_max_left B (A*B)).trans ((le_max_right A (max B (A*B))).trans (le_max_right 1 _))
  have hc₃ : A*B≤C := (le_max_right B (A*B)).trans ((le_max_right A (max B (A*B))).trans (le_max_right 1 _))
  refine Rectangle.of_bounds (zero_le_one.trans hc₀) (fun q r => ?_) ?_ ?_ ?_
  · rw [←Real.norm_eq_abs]
    exact (norm_maskedScalarTree_le_one β μ a keep _ x).trans hc₀
  · intro q r hqr z
    rw [←Real.norm_eq_abs]
    exact (maskedScalarTree_twoArms_left_bound β μ keep a p S hS hp F G H (T q) (T r) (U z) (hX q r hqr) x).trans
      (mul_le_mul_of_nonneg_right hc₁ (sub_nonneg.mpr (L.mono hqr)))
  · intro q r hqr z
    rw [←Real.norm_eq_abs]
    exact (maskedScalarTree_twoArms_right_bound β μ keep a p S hS hp F G H (T z) (U q) (U r) (hY q r hqr) x).trans
      (mul_le_mul_of_nonneg_right hc₂ (sub_nonneg.mpr (R.mono hqr)))
  · intro q r hqr z w hzw
    rw [←Real.norm_eq_abs]
    have hh := maskedScalarTree_twoArms_mixed_bound β μ keep a p S hS hp F G H (T q) (T r) (U z) (U w)
      (A*(L r-L q)) (B*(R w-R z)) (hX q r hqr) (hY z w hzw) x
    have hAB : A*(L r-L q)*(B*(R w-R z)) ≤ C*(L r-L q)*(R w-R z) := by
      rw [show A*(L r-L q)*(B*(R w-R z))=A*B*(L r-L q)*(R w-R z) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₃ (sub_nonneg.mpr (L.mono hqr)))
        (sub_nonneg.mpr (R.mono hzw))
    exact hh.trans hAB

end
end SKSharp.Scalar
