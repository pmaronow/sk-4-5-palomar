module
public import KScalarMovingSlope

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem continuous_maskedScalarTree_field (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (keep : X → Bool) (T : CompactTree X) :
    Continuous (maskedScalarTree β μ a keep T) :=
  (scalarTreeValue_control β μ (selectTreeMarks keep T) a).1

theorem norm_maskedScalarTree_le_one (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (keep : X → Bool) (T : CompactTree X) (x : ℝ) :
    ‖maskedScalarTree β μ a keep T x‖≤1 :=
  (scalarTreeValue_control β μ (selectTreeMarks keep T) a).2 x

theorem continuous_maskedScalarForest_field (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (keep : X → Bool) (T : CompactForest X) :
    Continuous (maskedScalarForest β μ a keep T) :=
  (scalarForestValue_control β μ (selectForestMarks keep T) a).1

theorem norm_maskedScalarForest_le_one (β : ℝ) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (keep : X → Bool) (T : CompactForest X) (x : ℝ) :
    ‖maskedScalarForest β μ a keep T x‖≤1 :=
  (scalarForestValue_control β μ (selectForestMarks keep T) a).2 x

theorem scalarSpineLift_sub (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    {B C : ℝ} (hB : ∀ y, ‖F y‖≤B) (hC : ∀ y, ‖G y‖≤C) (x : ℝ) :
    scalarSpineLift β μ keep a S (fun y => F y-G y) x =
      scalarSpineLift β μ keep a S F x-scalarSpineLift β μ keep a S G x := by
  induction S generalizing a x with
  | hole => rfl
  | fork q L S R ih =>
    let P := maskedScalarForest β μ q keep L
    let Q := maskedScalarForest β μ q keep R
    let A (z : ℝ) := P z*scalarSpineLift β μ keep q S F z*Q z
    let D (z : ℝ) := P z*scalarSpineLift β μ keep q S G z*Q z
    have hP : Continuous P := continuous_maskedScalarForest_field β μ q keep L
    have hQ : Continuous Q := continuous_maskedScalarForest_field β μ q keep R
    have hA : Continuous A := (hP.mul (continuous_scalarSpineLift_field β μ keep q S hF hB)).mul hQ
    have hD : Continuous D := (hP.mul (continuous_scalarSpineLift_field β μ keep q S hG hC)).mul hQ
    have hM (H : ℝ → ℝ) {M : ℝ} (hH : ∀ z, ‖H z‖≤M) (z : ℝ) :
        ‖P z*scalarSpineLift β μ keep q S H z*Q z‖≤M := by
      rw [norm_mul,norm_mul]
      exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_maskedScalarForest_le_one β μ q keep R z)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_maskedScalarForest_le_one β μ q keep L z))).trans
        (scalarSpineLift_bound β μ keep q S hH z)
    change compactTransition β μ a q (fun z => P z*scalarSpineLift β μ keep q S (fun y => F y-G y) z*Q z) x =
      compactTransition β μ a q A x-compactTransition β μ a q D x
    rw [←compactTransition_sub β μ a q hA.measurable hD.measurable (hM F hB) (hM G hC)]
    congr 1
    funext y
    rw [ih q y]
    dsimp only [A,D]
    ring

theorem scalarSpineLift_sub_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    {B C H : ℝ} (hB : ∀ y, ‖F y‖≤B) (hC : ∀ y, ‖G y‖≤C)
    (hH : ∀ y, ‖F y-G y‖≤H) (x : ℝ) :
    ‖scalarSpineLift β μ keep a S F x-scalarSpineLift β μ keep a S G x‖≤H := by
  rw [←scalarSpineLift_sub β μ keep a S hF hG hB hC x]
  exact scalarSpineLift_bound β μ keep a S hH x

def scalarForkLift (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (p : ClockLevel) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  scalarSpineLift β μ keep a S (compactTransition β μ (S.cut a) p F) x

theorem scalarForkLift_sub (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (p : ClockLevel) {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    {B C : ℝ} (hB : ∀ y, ‖F y‖≤B) (hC : ∀ y, ‖G y‖≤C) (x : ℝ) :
    scalarForkLift β μ keep a S p (fun y => F y-G y) x =
      scalarForkLift β μ keep a S p F x-scalarForkLift β μ keep a S p G x := by
  let q := S.cut a
  unfold scalarForkLift
  rw [funext (compactTransition_sub β μ q p hF.measurable hG.measurable hB hC)]
  exact scalarSpineLift_sub β μ keep a S
    (continuous_compactTransition β μ q p hF hB) (continuous_compactTransition β μ q p hG hC)
    (compactTransition_bound β μ q p hB) (compactTransition_bound β μ q p hC) x

theorem scalarForkLift_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (p : ClockLevel) {F : ℝ → ℝ} {B : ℝ}
    (hB : ∀ y, ‖F y‖≤B) (x : ℝ) :
    ‖scalarForkLift β μ keep a S p F x‖≤B :=
  scalarSpineLift_bound β μ keep a S (compactTransition_bound β μ (S.cut a) p hB) x

theorem maskedSpineIndexedFork_clock_lipschitz (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a c : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (hac : S.cut a≤c)
    (keep : X → Bool) {n : ℕ} (T : Fin n → CompactTree X)
    (hT : ∀ i r cs,T i=.fork r cs→c≤r) (m : ℕ) (hM : ∀ i,(T i).size ≤ m)
    (x : ℝ) {q p : ClockLevel} (hq : q∈Icc (S.cut a) c) (hp : p∈Icc (S.cut a) c) :
    ‖maskedScalarTree β μ a keep (S.plug (indexedFork p T)) x-
      maskedScalarTree β μ a keep (S.plug (indexedFork q T)) x‖≤ scalarMovingSlopeCap β n m*‖(p:ℝ)-q‖ := by
  rw [scalarSpineLift_plug β μ keep a S hS,scalarSpineLift_plug β μ keep a S hS]
  exact scalarSpineLift_sub_bound β μ keep a S
    (continuous_maskedScalarTree_field β μ (S.cut a) keep _)
    (continuous_maskedScalarTree_field β μ (S.cut a) keep _)
    (norm_maskedScalarTree_le_one β μ _ keep _) (norm_maskedScalarTree_le_one β μ _ keep _)
    (fun y => maskedIndexedFork_clock_lipschitz β hβ μ (S.cut a) c hac keep T hT m hM y hq hp) x

end
end SKSharp.Scalar
