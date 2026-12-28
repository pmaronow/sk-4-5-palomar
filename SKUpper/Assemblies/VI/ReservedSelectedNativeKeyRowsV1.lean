module
public import SKUpper.Assemblies.VI.ReservedSelectedScheduledPacketV1
public import SKUpper.Route.Marked.NativeShapePartition
public import SKUpper.Assemblies.VI.ReservedSelectedNativeOutputV1

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option backward.isDefEq.respectTransparency false

private theorem keyChartWeight_of_moves {D : Trial} {exterior : Set (Level × Level)}
    (A : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2} {y : key.Labels}
    (hy : y.1 ∈ exterior) {M : Marked.SourceMoves D 4} (hM : A.moves key y = some M) :
    reservedConnectedRankChartV4 (A.appends key.tied ⟨y.1,hy⟩) (fun _ _ => 1) key.first key.second y.2 =
      M.coefficient := by
  let C := A.appends key.tied ⟨y.1,hy⟩
  let rs := List.ofFn y.2
  unfold ReservedPairedAppendsV3.moves at hM
  rw [dite_eq_left hy] at hM
  change (do
    let u ← key.first.read (v := C.base.vertices) (k := 4) rs
    let v ← key.second.read (v := (u.apply C.first).after.vertices) (k := (u.apply C.first).arity)
      (rs.drop key.first.rankCount)
    pure ⟨C.base,C.first,u,C.second u,v⟩) = some M at hM
  cases h₁ : key.first.read (v := C.base.vertices) (k := 4) rs with
  | none => simp [h₁] at hM
  | some u =>
    cases h₂ : key.second.read (v := (u.apply C.first).after.vertices) (k := (u.apply C.first).arity)
        (rs.drop key.first.rankCount) with
    | none => simp [h₁,h₂] at hM
    | some v =>
      simp [h₁,h₂] at hM
      subst M
      change reservedConnectedRankChartV4 C (fun _ _ => 1) key.first key.second y.2 = _
      unfold reservedConnectedRankChartV4
      have hr : List.ofFn (n := key.first.rankCount + key.second.rankCount) y.2 = rs := rfl
      simp only [hr,h₁,h₂,mul_one, Marked.SourceMoves.coefficient]

abbrev protectedScheduledFamilyV1 (tied : Bool) : HistoryFamily ProtectedExterior 4 :=
  if tied then tiedFamily else strictFamily

private theorem selectedProtectedMoves_eq_connectedV1 {D : Trial} {exterior : Set (Level × Level)}
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (tied : Bool) (z : exterior) :
    (ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered).appends tied z =
      connectedAt choices g (protectedScheduledFamilyV1 tied) ⟨z.val,ordered z z.property⟩ := by
  rw [selectedProtectedMoves_eq_scheduledV1]
  let x : ProtectedExterior := ⟨z.val,ordered z z.property⟩
  have align (F : HistoryFamily ProtectedExterior 4) :
      connectedScheduledAtV1 (pipeline choices g F) x = connectedAt choices g F x := rfl
  cases tied
  · simpa only [Bool.false_eq_true, ite_false, strictAppends, protectedScheduledFamilyV1] using align strictFamily
  · simpa only [ite_true, tiedAppends, protectedScheduledFamilyV1] using align tiedFamily

theorem selectedOccupiedKey_uniqueNativeRowV1 {D : Trial} {exterior : Set (Level × Level)}
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices)
    (key : ReservedSourceKeyV2) (y : key.Labels)
    (hy : y.1 ∈ exterior)
    (hOcc : y ∈ (ReservedPairedAppendsV3.ofSelection
      (protectedReuseSelectionOfScheduledV1 choices g) ordered).occupied key) :
    let F := protectedScheduledFamilyV1 key.tied
    let point := shapePoint (⟨y.1,ordered y.1 hy⟩ : ProtectedExterior) key.first key.second y.2
    ∃! J : RowIndex choices F, J.shapeKey = (key.first,key.second) ∧ point ∈ J.occupied := by
  let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
  let F := protectedScheduledFamilyV1 key.tied
  let x : ProtectedExterior := ⟨y.1,ordered y.1 hy⟩
  obtain ⟨_, M, hMoves, hNonzero, _⟩ := hOcc
  have hM : M.coefficient ≠ 0 := right_ne_zero_of_mul hNonzero
  have hChart : reservedConnectedRankChartV4 (connectedAt choices g F x) (fun _ _ => 1)
      key.first key.second y.2 ≠ 0 := by
    rw [← selectedProtectedMoves_eq_connectedV1 ordered choices g key.tied ⟨y.1,hy⟩,
      keyChartWeight_of_moves A hy hMoves]
    exact hM
  obtain ⟨J,hKey,hJ⟩ := exists_occupied_of_chart_nonzero g F (fun _ _ _ => 1)
    x key.first key.second y.2 hChart
  refine ⟨J,⟨hKey,hJ⟩,?_⟩
  intro K hK
  exact K.eq_of_occupied_shapes J _ hK.2 hJ (hK.1.trans hKey.symm)

def scheduledRowMovesV1 {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : ScheduledAppends D I k} (C : ScheduledRowCell F) (p : (I × (ℝ × ℝ)) × (ℝ × ℝ)) :
    Marked.SourceMoves D k :=
  ⟨F.base p.1.1, F.first p.1.1, C.firstMove p.1.1 p.1.2,
    F.second p.1.1 (C.firstMove p.1.1 p.1.2), C.secondMove p.1.1 p.1.2 p.2⟩

theorem selectedKeyMoves_eq_nativeRowV1 {D : Trial} {exterior : Set (Level × Level)}
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices)
    (key : ReservedSourceKeyV2) (y : key.Labels) (hy : y.1 ∈ exterior)
    (J : RowIndex choices (protectedScheduledFamilyV1 key.tied))
    (hKey : J.shapeKey = (key.first,key.second))
    (hPoint : shapePoint (⟨y.1,ordered y.1 hy⟩ : ProtectedExterior) key.first key.second y.2 ∈ J.occupied) :
    (ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered).moves key y =
      some (scheduledRowMovesV1 (J.row g)
        (shapePoint (⟨y.1,ordered y.1 hy⟩ : ProtectedExterior) key.first key.second y.2)) := by
  let F := protectedScheduledFamilyV1 key.tied
  let x : ProtectedExterior := ⟨y.1,ordered y.1 hy⟩
  let p := shapePoint x key.first key.second y.2
  let C := connectedAt choices g F x
  let rs := List.ofFn (n := key.first.rankCount + key.second.rankCount) y.2
  have hLeft : J.left.rankShape = key.first := congrArg Prod.fst hKey
  have hLen₁ : key.first.rankCount ≤ rs.length := by simp [rs]
  have hLen₂ : key.second.rankCount ≤ (rs.drop key.first.rankCount).length := by simp [rs]
  have hRight : (J.secondSlot g p.1.1 p.1.2).rankShape = key.second := by
    obtain ⟨q,hq,hqp⟩ := hPoint
    have hFirstEq := congrArg Prod.fst hqp
    have he := J.secondSlot_rankShape g q.val.1 hq.1
    change (J.secondSlot g q.val.1.val.1 q.val.1.val.2).rankShape = J.right.rankShape at he
    change q.val.1.val = p.1 at hFirstEq
    rw [hFirstEq] at he
    exact he.trans (congrArg Prod.snd hKey)
  unfold ReservedPairedAppendsV3.moves
  rw [dite_eq_left hy, selectedProtectedMoves_eq_connectedV1]
  let u : C.FirstChoice := J.left.sample p.1.2
  let U := u.apply C.first
  let v : C.SecondChoice u := (J.secondSlot g p.1.1 p.1.2).sample p.2
  change (do
    let a ← key.first.read (v := C.base.vertices) (k := 4) rs
    let b ← key.second.read (v := (a.apply C.first).after.vertices) (k := (a.apply C.first).arity)
      (rs.drop key.first.rankCount)
    pure (⟨C.base,C.first,a,C.second a,b⟩ : Marked.SourceMoves D 4)) =
    some (⟨C.base,C.first,u,C.second u,v⟩ : Marked.SourceMoves D 4)
  have hread₁ : key.first.read (v := C.base.vertices) (k := 4) rs = some u :=
    read_slotShape J.left hLeft rs hLen₁
  rw [hread₁]
  have hread₂ : key.second.read (v := U.after.vertices) (k := U.arity)
      (rs.drop key.first.rankCount) = some v :=
    read_slotShape (J.secondSlot g p.1.1 p.1.2) hRight (rs.drop key.first.rankCount) hLen₂
  change (key.second.read (v := U.after.vertices) (k := U.arity)
    (rs.drop key.first.rankCount)).bind
    (fun b => some (⟨C.base,C.first,u,C.second u,b⟩ : Marked.SourceMoves D 4)) = _
  rw [hread₂]
  rfl

end SKUpper.Route
