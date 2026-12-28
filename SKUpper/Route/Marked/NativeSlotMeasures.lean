module
public import SKUpper.Route.Marked.NativeSlotShapes

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (AddressSlot MoveSlot rankSlotLaw rankPairLaw)

def addressUsage : ReservedAddressShape → Bool
  | .structural _ => false
  | .free _ => true

def shapeUsage : ReservedMoveShape → Bool × Bool
  | .oldPair _ _ => (false,false)
  | .oldFresh _ a | .same a => (addressUsage a,false)
  | .separate a b => (addressUsage a,addressUsage b)
  | .branch a => (addressUsage a,true)

theorem addressUsage_rankShape {v : ℕ} (a : AddressSlot v) : addressUsage a.rankShape = a.usesRank := by
  cases a <;> rfl

theorem shapeUsage_rankShape {v k : ℕ} (s : MoveSlot v k) : shapeUsage s.rankShape = s.usage := by
  cases s with
  | oldPair => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

def shapeParams (s : ReservedMoveShape) (w : Fin s.rankCount → ℝ) : ℝ × ℝ :=
  s.slotParams (List.ofFn w)

theorem addressParams_append (a : ReservedAddressShape)
    (w : Fin a.rankCount → ℝ) (ys : List ℝ) :
    a.slotParams (List.ofFn w ++ ys) = a.slotParams (List.ofFn w) := by
  cases a with
  | structural => rfl
  | free i =>
    change (Fin 1 → ℝ) at w
    change ((List.ofFn w ++ ys).head?).getD 0 = (List.ofFn w).head?.getD 0
    simp only [List.ofFn_succ, List.cons_append, List.head?_cons, Option.getD_some]

theorem addressParams_preserving (D : Trial) (a : ReservedAddressShape) :
    MeasurePreserving (fun w : Fin a.rankCount → ℝ => a.slotParams (List.ofFn w))
      (reservedRankLawV4 D a.rankCount) (rankSlotLaw D (addressUsage a)) := by
  cases a with
  | structural => exact rankCoordinate_preserving D false
  | free =>
    change MeasurePreserving (fun w : Fin 1 → ℝ => (List.ofFn w).head?.getD 0)
      (reservedRankLawV4 D 1) (rankSlotLaw D true)
    simp only [List.ofFn_succ, List.head?_cons, Option.getD_some]
    exact measurePreserving_funUnique (freeRanks D.s) (Fin 1)

theorem params_of_pair_preserving {D : Trial} {n m : ℕ} {u v : Bool}
    (A : (Fin n → ℝ) → ℝ) (B : (Fin m → ℝ) → ℝ)
    (hA : MeasurePreserving A (reservedRankLawV4 D n) (rankSlotLaw D u))
    (hB : MeasurePreserving B (reservedRankLawV4 D m) (rankSlotLaw D v))
    (f : (Fin (n+m) → ℝ) → ℝ × ℝ)
    (hf : ∀ x y, f (reservedRankAppendV4 n m (x,y)) = (A x,B y)) :
    MeasurePreserving f (reservedRankLawV4 D (n+m)) (rankPairLaw D (u,v)) := by
  let _ := Marked.freeRanks_finite D
  have he : f = Prod.map A B ∘ (reservedRankAppendV4 n m).symm := by
    funext w
    obtain ⟨⟨x,y⟩,rfl⟩ := (reservedRankAppendV4 n m).surjective w
    rw [hf]
    simp [Prod.map]
  rw [he]
  exact (hA.prod hB).comp ((reservedRankAppendV4_preserving D _ _).symm (reservedRankAppendV4 _ _))

theorem shapeParams_preserving (D : Trial) (s : ReservedMoveShape) :
    MeasurePreserving (shapeParams s) (reservedRankLawV4 D s.rankCount) (rankPairLaw D (shapeUsage s)) := by
  cases s with
  | oldPair i j =>
    exact params_of_pair_preserving _ _ (rankCoordinate_preserving D false)
      (rankCoordinate_preserving D false) _ (fun _ _ => rfl)
  | oldFresh i a =>
    refine params_of_pair_preserving _ _ (addressParams_preserving D a)
      (rankCoordinate_preserving D false) _ (fun x y => ?_)
    change (a.slotParams (List.ofFn (reservedRankAppendV4 a.rankCount 0 (x,y))), 0) = _
    rw [reservedRankAppendV4_list]
    exact congrArg (fun t => (t,0)) (addressParams_append a x (List.ofFn y))
  | separate a b =>
    refine params_of_pair_preserving _ _ (addressParams_preserving D a)
      (addressParams_preserving D b) _ (fun x y => ?_)
    change (a.slotParams (List.ofFn (reservedRankAppendV4 a.rankCount b.rankCount (x,y))),
      b.slotParams ((List.ofFn (reservedRankAppendV4 a.rankCount b.rankCount (x,y))).drop a.rankCount)) = _
    rw [reservedRankAppendV4_list]
    have he : (List.ofFn x ++ List.ofFn y).drop a.rankCount = List.ofFn y := by
      simpa only [List.length_ofFn] using
        (show (List.ofFn x ++ List.ofFn y).drop (List.ofFn x).length = List.ofFn y from List.drop_left)
    rw [he, addressParams_append]
  | same a =>
    refine params_of_pair_preserving _ _ (addressParams_preserving D a)
      (rankCoordinate_preserving D false) _ (fun x y => ?_)
    change (a.slotParams (List.ofFn (reservedRankAppendV4 a.rankCount 0 (x,y))), 0) = _
    rw [reservedRankAppendV4_list]
    exact congrArg (fun t => (t,0)) (addressParams_append a x (List.ofFn y))
  | branch a =>
    refine params_of_pair_preserving _ _ (addressParams_preserving D a)
      (rankCoordinate_preserving D true) _ (fun x y => ?_)
    change (a.slotParams (List.ofFn (reservedRankAppendV4 a.rankCount 1 (x,y))),
      ((List.ofFn (reservedRankAppendV4 a.rankCount 1 (x,y))).drop a.rankCount).head?.getD 0) = _
    rw [reservedRankAppendV4_list]
    have he : (List.ofFn x ++ List.ofFn y).drop a.rankCount = List.ofFn y := by
      simpa only [List.length_ofFn] using
        (show (List.ofFn x ++ List.ofFn y).drop (List.ofFn x).length = List.ofFn y from List.drop_left)
    rw [he, addressParams_append]
    simp [rankCoordinate, List.ofFn_succ]

theorem canonical_shapeParams {v k : ℕ} (s : MoveSlot v k) (xs : List ℝ) :
    s.canonical (s.rankShape.slotParams xs) = s.rankShape.slotParams xs := by
  cases s with
  | oldPair => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

end SKUpper.Marked.NativeSchedule
