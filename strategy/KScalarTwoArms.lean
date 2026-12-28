module
public import KScalarSpineContraction

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def scalarTwoArms (S : Spine X) (p : ClockLevel) (L M R : CompactForest X)
    (T U : CompactTree X) : CompactTree X :=
  S.plug (.fork p (L.append (.cons T (M.append (.cons U R)))))

def scalarFixedBranches (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (p : ClockLevel)
    (L M R : CompactForest X) (y : ℝ) : ℝ :=
  maskedScalarForest β μ p keep L y * maskedScalarForest β μ p keep M y * maskedScalarForest β μ p keep R y

theorem continuous_scalarFixedBranches (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (p : ClockLevel)
    (L M R : CompactForest X) : Continuous (scalarFixedBranches β μ keep p L M R) :=
  (((continuous_maskedScalarForest_field β μ p keep L).mul (continuous_maskedScalarForest_field β μ p keep M)).mul
    (continuous_maskedScalarForest_field β μ p keep R))

theorem norm_scalarFixedBranches_le_one (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (p : ClockLevel)
    (L M R : CompactForest X) (y : ℝ) : ‖scalarFixedBranches β μ keep p L M R y‖≤1 := by
  unfold scalarFixedBranches
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_maskedScalarForest_le_one β μ p keep R y)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_maskedScalarForest_le_one β μ p keep M y)).trans
      (norm_maskedScalarForest_le_one β μ p keep L y))

theorem maskedScalarTree_twoArms_eq (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a p : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (hp : S.cut a≤p) (L M R : CompactForest X)
    (T U : CompactTree X) (x : ℝ) :
    maskedScalarTree β μ a keep (scalarTwoArms S p L M R T U) x =
      scalarForkLift β μ keep a S p (fun y => scalarFixedBranches β μ keep p L M R y *
        (maskedScalarTree β μ p keep T y * maskedScalarTree β μ p keep U y)) x := by
  unfold scalarTwoArms scalarForkLift
  rw [scalarSpineLift_plug β μ keep a S hS]
  have h (y : ℝ) : maskedScalarTree β μ (S.cut a) keep (.fork p (L.append (.cons T (M.append (.cons U R))))) y =
      compactTransition β μ (S.cut a) p (fun z => scalarFixedBranches β μ keep p L M R z *
        (maskedScalarTree β μ p keep T z * maskedScalarTree β μ p keep U z)) y := by
    change compactTransition β μ (S.cut a) p (maskedScalarForest β μ (max (S.cut a) p) keep
      (L.append (.cons T (M.append (.cons U R))))) y = _
    rw [max_eq_right hp]
    congr 1
    funext z
    rw [maskedScalarForest_append]
    change maskedScalarForest β μ p keep L z * (maskedScalarTree β μ p keep T z *
      maskedScalarForest β μ p keep (M.append (.cons U R)) z) = _
    rw [maskedScalarForest_append]
    change maskedScalarForest β μ p keep L z * (maskedScalarTree β μ p keep T z *
      (maskedScalarForest β μ p keep M z * (maskedScalarTree β μ p keep U z*maskedScalarForest β μ p keep R z))) =
      scalarFixedBranches β μ keep p L M R z *(maskedScalarTree β μ p keep T z*maskedScalarTree β μ p keep U z)
    unfold scalarFixedBranches
    ring
  rw [funext h]

set_option maxHeartbeats 1200000 in
theorem scalarForkLift_twoArms_mixed_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a p : ClockLevel) (S : Spine X) (W F F' G G' : ℝ → ℝ) (hW : Continuous W)
    (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G) (hG' : Continuous G')
    (hWb : ∀ y,‖W y‖≤1) (hFb : ∀ y,‖F y‖≤1) (hFb' : ∀ y,‖F' y‖≤1)
    (hGb : ∀ y,‖G y‖≤1) (hGb' : ∀ y,‖G' y‖≤1)
    (A B : ℝ) (hA : ∀ y,‖F' y-F y‖≤A) (hB : ∀ y,‖G' y-G y‖≤B) (x : ℝ) :
    let H (f g : ℝ → ℝ) := scalarForkLift β μ keep a S p (fun y => W y*(f y*g y)) x
    ‖H F' G' - H F' G - (H F G' - H F G)‖≤A*B := by
  intro H
  let K (f g : ℝ → ℝ) (y : ℝ) := W y*(f y*g y)
  let D (f : ℝ → ℝ) (y : ℝ) := K f G' y-K f G y
  have hb (f g : ℝ → ℝ) (hf : ∀ y,‖f y‖≤1) (hg : ∀ y,‖g y‖≤1) (y : ℝ) : ‖K f g y‖≤1 := by
    rw [show K f g y=W y*(f y*g y) from rfl,norm_mul,norm_mul]
    have hFG := (mul_le_of_le_one_right (norm_nonneg _) (hg y)).trans (hf y)
    exact (mul_le_of_le_one_right (norm_nonneg _) hFG).trans (hWb y)
  have hDb (f : ℝ → ℝ) (hf : ∀ y,‖f y‖≤1) (y : ℝ) : ‖D f y‖≤2 := by
    exact (norm_sub_le _ _).trans ((add_le_add (hb f G' hf hGb' y) (hb f G hf hGb y)).trans_eq (by norm_num))
  have hC (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) : Continuous (K f g) :=
    hW.mul (hf.mul hg)
  have hDc (f : ℝ → ℝ) (hf : Continuous f) : Continuous (D f) :=
    (hC f G' hf hG').sub (hC f G hf hG)
  have he (f : ℝ → ℝ) (hf : Continuous f) (hfB : ∀ y,‖f y‖≤1) :
      H f G'-H f G=scalarForkLift β μ keep a S p (D f) x :=
    (scalarForkLift_sub β μ keep a S p (hC f G' hf hG') (hC f G hf hG)
      (hb f G' hfB hGb') (hb f G hfB hGb) x).symm
  rw [he F' hF' hFb',he F hF hFb,←scalarForkLift_sub β μ keep a S p (hDc F' hF') (hDc F hF)
    (hDb F' hFb') (hDb F hFb)]
  apply scalarForkLift_bound
  intro y
  rw [show D F' y-D F y=W y*((F' y-F y)*(G' y-G y)) by dsimp only [D,K]; ring,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hWb y)).trans
    (mul_le_mul (hA y) (hB y) (norm_nonneg _) ((norm_nonneg _).trans (hA y)))

theorem maskedScalarTree_twoArms_mixed_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a p : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (hp : S.cut a≤p) (L M R : CompactForest X)
    (T T' U U' : CompactTree X) (A B : ℝ)
    (hA : ∀ y, ‖maskedScalarTree β μ p keep T' y-maskedScalarTree β μ p keep T y‖≤A)
    (hB : ∀ y, ‖maskedScalarTree β μ p keep U' y-maskedScalarTree β μ p keep U y‖≤B) (x : ℝ) :
    let C (V W : CompactTree X) := maskedScalarTree β μ a keep (scalarTwoArms S p L M R V W) x
    ‖C T' U' - C T' U - (C T U' - C T U)‖≤A*B := by
  dsimp only
  simp only [maskedScalarTree_twoArms_eq β μ keep a p S hS hp L M R]
  exact scalarForkLift_twoArms_mixed_bound β μ keep a p S (scalarFixedBranches β μ keep p L M R)
    (maskedScalarTree β μ p keep T) (maskedScalarTree β μ p keep T')
    (maskedScalarTree β μ p keep U) (maskedScalarTree β μ p keep U')
    (continuous_scalarFixedBranches β μ keep p L M R)
    (continuous_maskedScalarTree_field β μ p keep T) (continuous_maskedScalarTree_field β μ p keep T')
    (continuous_maskedScalarTree_field β μ p keep U) (continuous_maskedScalarTree_field β μ p keep U')
    (norm_scalarFixedBranches_le_one β μ keep p L M R)
    (norm_maskedScalarTree_le_one β μ p keep T) (norm_maskedScalarTree_le_one β μ p keep T')
    (norm_maskedScalarTree_le_one β μ p keep U) (norm_maskedScalarTree_le_one β μ p keep U') A B hA hB x

end
end SKSharp.Scalar
