module

public import SKUpper.Assemblies.VI.ReservedAddressChartsV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SKUpper

abbrev ReservedMoveIndexV4 (v k : ℕ) := (Fin k × Fin k) ⊕
  ((Fin k × ReservedAddressIndexV4 v) ⊕ ((ReservedAddressIndexV4 v × ReservedAddressIndexV4 v) ⊕
    (ReservedAddressIndexV4 v ⊕ ReservedAddressIndexV4 v)))

def reservedMoveShapeV4 {v k : ℕ} : ReservedMoveIndexV4 v k → ReservedMoveShape
  | .inl (i,j) => .oldPair i.val j.val
  | .inr (.inl (i,b)) => .oldFresh i.val (reservedAddressShapeV4 b)
  | .inr (.inr (.inl (b,c))) => .separate (reservedAddressShapeV4 b) (reservedAddressShapeV4 c)
  | .inr (.inr (.inr (.inl b))) => .same (reservedAddressShapeV4 b)
  | .inr (.inr (.inr (.inr b))) => .branch (reservedAddressShapeV4 b)

def reservedMoveChartV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (shape : ReservedMoveShape) (w : Fin shape.rankCount → ℝ) : ℝ :=
  match shape.read (List.ofFn w) with
  | none => 0
  | some u => u.coefficient D T * F u

private theorem read_oldPairV4 {v k : ℕ} (i j : Fin k) (w : List ℝ) :
    (ReservedMoveShape.oldPair i.val j.val).read (v := v) (k := k) w =
      if h : i ≠ j then some (.oldPair i j h) else none := by
  by_cases h : i = j <;> simp [ReservedMoveShape.read, i.isLt, j.isLt, h]

theorem reservedMoveChart_oldPairV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (i j : Fin k) (w : Fin 0 → ℝ) :
    reservedMoveChartV4 D T F (.oldPair i.val j.val) w =
      if h : i ≠ j then F (.oldPair i j h) else 0 := by
  unfold reservedMoveChartV4
  rw [read_oldPairV4]
  by_cases h : i = j <;> simp [h, WithinMove.coefficient]

theorem reservedMoveChart_oldFreshV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (i : Fin k) (b : ReservedAddressIndexV4 v)
    (w : Fin (reservedAddressShapeV4 b).rankCount → ℝ) :
    reservedMoveChartV4 D T F (.oldFresh i.val (reservedAddressShapeV4 b)) w =
      -2 * reservedAddressChartV4 D T b (fun a => F (.oldFresh i a)) w := by
  change (match (ReservedMoveShape.oldFresh i.val (reservedAddressShapeV4 b)).read (List.ofFn w) with
    | none => 0
    | some u => u.coefficient D T * F u) = _
  have hr := reservedAddressShapeV4_read b w []
  rw [List.append_nil] at hr
  simp [ReservedMoveShape.read, i.isLt, hr, WithinMove.coefficient, reservedAddressChartV4]
  ring

theorem reservedMoveChart_sameV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (b : ReservedAddressIndexV4 v)
    (w : Fin (reservedAddressShapeV4 b).rankCount → ℝ) :
    reservedMoveChartV4 D T F (.same (reservedAddressShapeV4 b)) w =
      reservedAddressChartV4 D T b (fun a => cdf D (choiceAddress D T a).2 * F (.same a)) w := by
  change (match (ReservedMoveShape.same (reservedAddressShapeV4 b)).read (List.ofFn w) with
    | none => 0
    | some u => u.coefficient D T * F u) = _
  have hr := reservedAddressShapeV4_read b w []
  rw [List.append_nil] at hr
  simp [ReservedMoveShape.read, hr, WithinMove.coefficient, reservedAddressChartV4]
  ring

theorem reservedMoveChart_separateV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (b c : ReservedAddressIndexV4 v)
    (w : Fin (reservedAddressShapeV4 b).rankCount → ℝ) (r : Fin (reservedAddressShapeV4 c).rankCount → ℝ) :
    reservedMoveChartV4 D T F (.separate (reservedAddressShapeV4 b) (reservedAddressShapeV4 c))
      (Fin.append w r) = addressCoefficient D T (reservedAddressReadV4 b w) *
        addressCoefficient D T (reservedAddressReadV4 c r) *
        F (.separate (reservedAddressReadV4 b w) (reservedAddressReadV4 c r)) := by
  change (match (ReservedMoveShape.separate (reservedAddressShapeV4 b) (reservedAddressShapeV4 c)).read
      (List.ofFn (Fin.append w r)) with
    | none => 0
    | some u => u.coefficient D T * F u) = _
  rw [List.ofFn_fin_append]
  have hd : (List.ofFn w ++ List.ofFn r).drop (reservedAddressShapeV4 b).rankCount = List.ofFn r := by
    simpa only [List.length_ofFn] using
      (show (List.ofFn w ++ List.ofFn r).drop (List.ofFn w).length = List.ofFn r from List.drop_left)
  have hr := reservedAddressShapeV4_read c r []
  rw [List.append_nil] at hr
  simp [ReservedMoveShape.read, reservedAddressShapeV4_read, hd, hr, WithinMove.coefficient]

theorem reservedMoveChart_branchV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (b : ReservedAddressIndexV4 v)
    (w : Fin (reservedAddressShapeV4 b).rankCount → ℝ) (r : Fin 1 → ℝ) :
    reservedMoveChartV4 D T F (.branch (reservedAddressShapeV4 b)) (Fin.append w r) =
      if r 0 ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T (reservedAddressReadV4 b w)).2 < freeQuantile D (r 0)
      then addressCoefficient D T (reservedAddressReadV4 b w) * F (.branch (reservedAddressReadV4 b w) (r 0))
      else 0 := by
  change (match (ReservedMoveShape.branch (reservedAddressShapeV4 b)).read (List.ofFn (Fin.append w r)) with
    | none => 0
    | some u => u.coefficient D T * F u) = _
  rw [List.ofFn_fin_append]
  simp [ReservedMoveShape.read, reservedAddressShapeV4_read, WithinMove.coefficient, ite_mul]

end SKUpper
