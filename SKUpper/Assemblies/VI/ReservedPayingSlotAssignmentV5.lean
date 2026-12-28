module
public import SKUpper.Assemblies.VI.ReservedOccupiedPayingSlotV5

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

private theorem moveSlotNames_shapeV5 (shape : ReservedMoveShape) (n : ℕ) :
    (shape.names n).Nodup ∧ (shape.names n).length = shape.rankCount ∧
      ∀ i ∈ shape.names n, n ≤ i ∧ i < n + 2 := by
  cases shape with
  | oldPair => simp [ReservedMoveShape.names, ReservedMoveShape.rankCount]
  | oldFresh _ a | same a | branch a =>
    cases a <;> simp [ReservedMoveShape.names, ReservedMoveShape.rankCount,
      ReservedAddressShape.names, ReservedAddressShape.rankCount]
  | separate a b =>
    cases a <;> cases b <;> simp [ReservedMoveShape.names, ReservedMoveShape.rankCount,
      ReservedAddressShape.names, ReservedAddressShape.rankCount]

private theorem reservedPayingSlotNames_lengthV5 (key : ReservedSourceKeyV2) :
    (reservedPayingSlotNamesV5 key).length = key.rankCount := by
  unfold reservedPayingSlotNamesV5 ReservedSourceKeyV2.rankCount
  rw [List.length_append, (moveSlotNames_shapeV5 key.first 2).2.1, (moveSlotNames_shapeV5 key.second 4).2.1]

private theorem reservedPayingSlotNames_nodupV5 (key : ReservedSourceKeyV2) :
    (reservedPayingSlotNamesV5 key).Nodup := by
  have h₁ := moveSlotNames_shapeV5 key.first 2
  have h₂ := moveSlotNames_shapeV5 key.second 4
  refine List.nodup_append.mpr ⟨h₁.1, h₂.1, ?_⟩
  intro i hi j hj
  have hu := (h₁.2.2 i hi).2
  have hl := (h₂.2.2 j hj).1
  omega

def reservedFreshOriginNameV5 {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) : Option ℕ :=
  let X := M.reservedSummand
  match X.history.testedOrigin (if key.originalFirst then X.second else X.first) with
  | TestedOrigin.drawn name _ => some name
  | _ => none

theorem reservedOccupied_paysAt_iff_nameV5 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2} {y : key.Labels}
    {M : Marked.SourceMoves D 4} (hy : y ∈ paired.occupied key)
    (hm : paired.moves key y = some M) (slot : Fin key.rankCount) :
    key.paysAt D y M slot ↔
      (reservedPayingSlotNamesV5 key)[slot.val]? = reservedFreshOriginNameV5 key M := by
  obtain ⟨M', hm', _, hnames, actual, ⟨name, hName, hOrigin⟩, _⟩ :=
    reservedOccupied_payingSlot_detailsV5 paired hy
  have hM : M' = M := Option.some.inj (hm'.symm.trans hm)
  subst M'
  have hRead : reservedFreshOriginNameV5 key M = some name := by
    unfold reservedFreshOriginNameV5
    dsimp only
    rw [hOrigin]
  rw [hRead, ← hnames]
  constructor
  · rintro ⟨name', hName', hOrigin'⟩
    have hn : name' = name := by
      rw [hOrigin] at hOrigin'
      exact (TestedOrigin.drawn.inj hOrigin').1.symm
    simpa only [hn] using hName'
  · intro hs
    have e :
        (reservedPayingSlotNamesV5 key)[slot.val]? = (reservedPayingSlotNamesV5 key)[actual.val]? := by
      rw [← hnames, hs, hName]
    have hlt : slot.val < (reservedPayingSlotNamesV5 key).length := by
      rw [reservedPayingSlotNames_lengthV5]
      exact slot.isLt
    have hs' : slot = actual :=
      Fin.ext ((reservedPayingSlotNames_nodupV5 key).eq_of_getElem?_eq hlt e)
    exact hs' ▸ ⟨name, hName, hOrigin⟩

theorem reservedPayingSlotAssignmentV5 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (key : ReservedSourceKeyV2)
    {S : Set key.Labels} (hS : MeasurableSet S) (occupied : S ⊆ paired.occupied key)
    (source : S → Marked.SourceMoves D 4)
    (actual : ∀ y : S, paired.moves key y.val = some (source y))
    (named : ∀ n : Option ℕ, MeasurableSet {y : S | reservedFreshOriginNameV5 key (source y) = n}) :
    ∃ P : Marked.CreationPartition S key.rankCount,
      ∀ slot y (hy : y ∈ S), y ∈ P.piece slot ↔ key.paysAt D y (source ⟨y, hy⟩) slot := by
  have witness (y : S) : ∃ slot, key.paysAt D y.val (source y) slot := by
    obtain ⟨M, hm, _, slot, hslot⟩ := reservedOccupied_payingSlotV5 paired (occupied y.property)
    have hM := Option.some.inj (hm.symm.trans (actual y))
    exact ⟨slot, hM ▸ hslot⟩
  have unique (y : S) (i j : Fin key.rankCount) :
      key.paysAt D y.val (source y) i → key.paysAt D y.val (source y) j → i = j := by
    rw [reservedOccupied_paysAt_iff_nameV5 paired (occupied y.property) (actual y) i,
      reservedOccupied_paysAt_iff_nameV5 paired (occupied y.property) (actual y) j]
    intro hi hj
    have hlt : i.val < (reservedPayingSlotNamesV5 key).length := by
      rw [reservedPayingSlotNames_lengthV5]
      exact i.isLt
    exact Fin.ext ((reservedPayingSlotNames_nodupV5 key).eq_of_getElem?_eq hlt (hi.trans hj.symm))
  let picked : S → Fin key.rankCount := fun y => (witness y).choose
  have pays (y : S) : key.paysAt D y.val (source y) (picked y) := (witness y).choose_spec
  have hPick (y : S) (i : Fin key.rankCount) :
      picked y = i ↔ key.paysAt D y.val (source y) i :=
    ⟨fun h => h ▸ pays y, fun h => unique y _ _ (pays y) h⟩
  have hMeas (i : Fin key.rankCount) : MeasurableSet {y : S | picked y = i} := by
    have he : {y : S | picked y = i} =
        {y : S | (reservedPayingSlotNamesV5 key)[i.val]? = reservedFreshOriginNameV5 key (source y)} := by
      ext y
      exact (hPick y i).trans (reservedOccupied_paysAt_iff_nameV5 paired (occupied y.property) (actual y) i)
    rw [he]
    simpa only [eq_comm] using named (reservedPayingSlotNamesV5 key)[i.val]?
  let assign (y : key.Labels) : Option (Fin key.rankCount) :=
    if hy : y ∈ S then some (picked ⟨y, hy⟩) else none
  have hfiber (i : Fin key.rankCount) :
      {y | assign y = some i} = Subtype.val '' {y : S | picked y = i} := by
    ext y
    constructor
    · intro hy
      by_cases h : y ∈ S
      · exact ⟨⟨y,h⟩, by simpa [assign, h] using hy, rfl⟩
      · simp [assign, h] at hy
    · rintro ⟨y, hy, rfl⟩
      simpa [assign, y.property] using hy
  let P : Marked.CreationPartition S key.rankCount :=
    ⟨assign, fun i => by
      rw [hfiber i]
      exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hMeas i),
      fun y => by
        by_cases hy : y ∈ S
        · simp [assign, hy]
        · simp [assign, hy]⟩
  refine ⟨P, fun i y hy => ?_⟩
  change assign y = some i ↔ _
  simpa [assign, hy] using hPick ⟨y, hy⟩ i

def reservedOutputMarkCodesV5 {D : Trial} (M : Marked.SourceMoves D 4) :
    List (ℕ × ℕ × Bool) :=
  M.reservedSummand.history.marks.map (fun m => (m.vertex.val, m.name, m.rank.isSome))

def reservedFreshTestedVertexV5 {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) : ℕ :=
  let X := M.reservedSummand
  (X.history.testedVertex (if key.originalFirst then X.second else X.first)).val

private def readOriginNameV5 (vertex : ℕ) (codes : List (ℕ × ℕ × Bool)) : Option ℕ :=
  (codes.find? (fun code => decide (code.1 = vertex))).bind
    (fun code => if code.2.2 then some code.2.1 else none)

private theorem reservedFreshOriginName_eq_readV5 {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) :
    reservedFreshOriginNameV5 key M =
      readOriginNameV5 (reservedFreshTestedVertexV5 key M) (reservedOutputMarkCodesV5 M) := by
  let H := M.reservedSummand.history
  let ab := if key.originalFirst then M.reservedSummand.second else M.reservedSummand.first
  let v := H.testedVertex ab
  let code := fun m : HistoryMark H.vertices => (m.vertex.val, m.name, m.rank.isSome)
  let hit := fun m : HistoryMark H.vertices => decide (m.vertex = v)
  have pred : ((fun c : ℕ × ℕ × Bool => decide (c.1 = v.val)) ∘ code) = hit := by
    funext m
    simp [code, hit, Fin.ext_iff]
  unfold reservedFreshOriginNameV5
  change (match H.testedOrigin ab with
      | TestedOrigin.drawn name _ => some name
      | _ => none) = readOriginNameV5 v.val (H.marks.map code)
  unfold readOriginNameV5
  rw [List.find?_map, pred]
  simp only [HistoryTree.testedOrigin]
  have hp : (fun m : HistoryMark H.vertices => decide (m.vertex = H.testedVertex ab)) = hit := by
    funext m
    by_cases h : m.vertex = H.testedVertex ab <;> simp [hit, v, h]
  simp only [hp]
  cases h : H.marks.find? hit with
  | none => rfl
  | some m =>
    cases hr : m.rank with
    | none => by_cases hn : m.name = 0 <;> simp [hr, hn, code]
    | some w => simp [hr, code]

theorem reservedPayingSlotAssignment_of_fixedOutputV5 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (key : ReservedSourceKeyV2)
    {S : Set key.Labels} (hS : MeasurableSet S) (occupied : S ⊆ paired.occupied key)
    (source : S → Marked.SourceMoves D 4)
    (actual : ∀ y : S, paired.moves key y.val = some (source y))
    (vertex : ℕ) (codes : List (ℕ × ℕ × Bool))
    (fixed : ∀ y : S, reservedFreshTestedVertexV5 key (source y) = vertex ∧
      reservedOutputMarkCodesV5 (source y) = codes) :
    ∃ P : Marked.CreationPartition S key.rankCount,
      ∀ slot y (hy : y ∈ S), y ∈ P.piece slot ↔ key.paysAt D y (source ⟨y, hy⟩) slot := by
  apply reservedPayingSlotAssignmentV5 paired key hS occupied source actual
  intro name
  have h (y : S) : reservedFreshOriginNameV5 key (source y) = readOriginNameV5 vertex codes := by
    rw [reservedFreshOriginName_eq_readV5, (fixed y).1, (fixed y).2]
  simp_rw [h]
  exact MeasurableSet.const _

theorem reservedPayingSlotAssignment_of_fixedSelectedOutputV5 {D : Trial}
    {exterior : Set (Level × Level)} (selection : ProtectedReuseSelectionV2 D)
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (key : ReservedSourceKeyV2) {S : Set key.Labels} (hS : MeasurableSet S)
    (occupied : S ⊆ (ReservedPairedAppendsV3.ofSelection selection ordered).occupied key)
    (source : S → Marked.SourceMoves D 4)
    (actual : ∀ y : S,
      (ReservedPairedAppendsV3.ofSelection selection ordered).moves key y.val = some (source y))
    (vertex : ℕ) (codes : List (ℕ × ℕ × Bool))
    (fixed : ∀ y : S, reservedFreshTestedVertexV5 key (source y) = vertex ∧
      reservedOutputMarkCodesV5 (source y) = codes) :
    ∃ P : Marked.CreationPartition S key.rankCount,
      ∀ slot (y : S), y.val ∈ P.piece slot →
        let M := source y
        let X := M.reservedSummand
        (ReservedPairedAppendsV3.ofSelection selection ordered).moves key y.val = some M ∧
        M.ranks = List.ofFn y.val.2 ∧
        key.paysAt D y.val M slot ∧
        pairMeet X.history.original (if key.originalFirst then X.second else X.first) =
          freeQuantile D (y.val.2 slot) := by
  let paired := ReservedPairedAppendsV3.ofSelection selection ordered
  obtain ⟨P, pays⟩ := reservedPayingSlotAssignment_of_fixedOutputV5
    paired key hS occupied source actual vertex codes fixed
  refine ⟨P, fun slot y hy => ?_⟩
  dsimp only
  obtain ⟨M, hMoves, hRanks, _, j, hPay, hLevel⟩ :=
    reservedOccupied_payingSlot_detailsV5 paired (occupied y.property)
  have he : M = source y := Option.some.inj (hMoves.symm.trans (actual y))
  subst M
  have hp : key.paysAt D y.val (source y) slot := (pays slot y.val y.property).mp hy
  have hSlot := (reservedOccupied_paysAt_iff_nameV5 paired (occupied y.property) (actual y) slot).mp hp
  have hj := (reservedOccupied_paysAt_iff_nameV5 paired (occupied y.property) (actual y) j).mp hPay
  have hlt : slot.val < (reservedPayingSlotNamesV5 key).length := by
    rw [reservedPayingSlotNames_lengthV5]
    exact slot.isLt
  have hEq : slot = j :=
    Fin.ext ((reservedPayingSlotNames_nodupV5 key).eq_of_getElem?_eq hlt (hSlot.trans hj.symm))
  exact ⟨actual y, hRanks, hp, hEq.symm ▸ hLevel⟩

end SKUpper
