module
public import SKUpper.Definitions.Local.VI.ReservedPairedSourceV3
public import SKUpper.Assemblies.Infrastructure.SelectedReservedReadout
import all SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
import SKUpper.Assemblies.VI.ReservedMoveShapeReadV4
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

private theorem address_read_ranks {v : ℕ} {s : ReservedAddressShape} {rs : List ℝ}
    {u : AddressChoice v} (h : s.read rs = some u) :
    Marked.SourceMoves.choiceRanks u = rs.take s.rankCount := by
  cases s with
  | structural i =>
    by_cases hi : i < v + 1
    · simp only [ReservedAddressShape.read, dite_eq_left hi, Option.some.injEq] at h
      subst u
      rfl
    · simp [ReservedAddressShape.read, hi] at h
  | free i =>
    by_cases hi : i < v + 1
    · cases rs with
      | nil => simp [ReservedAddressShape.read, hi] at h
      | cons w ws =>
        simp only [ReservedAddressShape.read, dite_eq_left hi, List.head?_cons,
          Option.map_some, Option.some.injEq] at h
        subst u
        rfl
    · simp [ReservedAddressShape.read, hi] at h

private theorem move_read_ranks {v k : ℕ} {s : ReservedMoveShape} {rs : List ℝ}
    {u : WithinMove v k} (h : s.read rs = some u) :
    Marked.SourceMoves.moveRanks u = rs.take s.rankCount := by
  cases s with
  | oldPair i j =>
    by_cases hi : i < k
    · by_cases hj : j < k
      · by_cases hij : i = j
        · simp [ReservedMoveShape.read, hj, hij] at h
        · simp [ReservedMoveShape.read, hi, hj, hij] at h
          subst u
          rfl
      · simp [ReservedMoveShape.read, hi, hj] at h
    · simp [ReservedMoveShape.read, hi] at h
  | oldFresh i s =>
    by_cases hi : i < k
    · cases hs : s.read (v := v) rs with
      | none => simp [ReservedMoveShape.read, hi, hs] at h
      | some a =>
        simp [ReservedMoveShape.read, hi, hs] at h
        subst u
        exact address_read_ranks hs
    · simp [ReservedMoveShape.read, hi] at h
  | separate s t =>
    cases hs : s.read (v := v) rs with
    | none => simp [ReservedMoveShape.read, hs] at h
    | some a =>
      cases ht : t.read (v := v) (rs.drop s.rankCount) with
      | none => simp [ReservedMoveShape.read, hs, ht] at h
      | some b =>
        simp [ReservedMoveShape.read, hs, ht] at h
        subst u
        simp only [Marked.SourceMoves.moveRanks, ReservedMoveShape.rankCount, address_read_ranks hs,
          address_read_ranks ht, List.take_add]
  | same s =>
    cases hs : s.read (v := v) rs with
    | none => simp [ReservedMoveShape.read, hs] at h
    | some a =>
      simp [ReservedMoveShape.read, hs] at h
      subst u
      exact address_read_ranks hs
  | branch s =>
    cases hs : s.read (v := v) rs with
    | none => simp [ReservedMoveShape.read, hs] at h
    | some a =>
      cases ht : rs.drop s.rankCount with
      | nil => simp [ReservedMoveShape.read, hs, ht] at h
      | cons w ws =>
        simp [ReservedMoveShape.read, hs, ht] at h
        subst u
        simp only [Marked.SourceMoves.moveRanks, ReservedMoveShape.rankCount, address_read_ranks hs,
          List.take_add, ht]
        rfl

private def markCode {v : ℕ} (m : HistoryMark v) : ℕ × Option ℝ := (m.name, m.rank)

private theorem markCodes_of_append {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {extra : List (HistoryMark A.after.vertices)} (h : AppendMarks A extra) :
    A.after.marks.map markCode = H.marks.map markCode ++ extra.map markCode := by
  rw [h.2, List.map_append, List.map_map]
  rfl

private theorem move_markCodes {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (geometry : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (legal : ReservedMoveLegalV4 D H u) :
    (u.apply A).after.marks.map markCode = H.marks.map markCode ++
      ((ReservedMoveShape.ofNative u).names H.nextMark).zip ((Marked.SourceMoves.moveRanks u).map some) ∧
    (u.apply A).after.nextMark = H.nextMark + 2 := by
  cases u with
  | oldPair i j h =>
    have hm := (geometry.1 i j h).2.2.2
    exact ⟨markCodes_of_append hm, hm.1⟩
  | oldFresh i a =>
    obtain ⟨x, _, _, _, _, hm⟩ := geometry.2.1 i a legal
    refine ⟨?_, hm.1⟩
    change (A.oldFresh i a).after.marks.map markCode = _
    rw [markCodes_of_append hm]
    cases a <;> rfl
  | separate a b =>
    obtain ⟨x, y, _, _, _, _, _, _, hm⟩ := geometry.2.2.1 a b legal.1 legal.2
    refine ⟨?_, hm.1⟩
    change (A.separate a b).after.marks.map markCode = _
    rw [markCodes_of_append hm]
    cases a <;> cases b <;> rfl
  | same a =>
    obtain ⟨x, _, _, _, _, _, hm⟩ := geometry.2.2.2.1 a legal
    refine ⟨?_, hm.1⟩
    change (A.same a).after.marks.map markCode = _
    rw [markCodes_of_append hm]
    cases a <;> rfl
  | branch a w =>
    obtain ⟨x, y, _, _, _, _, _, _, _, _, _, hm⟩ :=
      geometry.2.2.2.2.1 a w legal.1 legal.2.1 legal.2.2
    refine ⟨?_, hm.1⟩
    change (A.branch a w).after.marks.map markCode = _
    rw [markCodes_of_append hm]
    cases a <;> rfl

private theorem moved_names_length {v k : ℕ} (u : WithinMove v k) (n : ℕ) :
    ((ReservedMoveShape.ofNative u).names n).length = (Marked.SourceMoves.moveRanks u).length := by
  have address (a : AddressChoice v) (m : ℕ) :
      ((ReservedAddressShape.ofNative a).names m).length = (Marked.SourceMoves.choiceRanks a).length := by
    cases a <;> rfl
  cases u <;> simp [ReservedMoveShape.ofNative, ReservedMoveShape.names,
    Marked.SourceMoves.moveRanks, address]

private theorem drawn_mem_markCodes {k : ℕ} {H : HistoryTree k} {pair : Fin k × Fin k}
    {label : ℕ} {w : ℝ} (h : H.testedOrigin pair = .drawn label w) :
    (label, some w) ∈ H.marks.map markCode := by
  cases hm : H.marks.find? (fun m => decide (m.vertex = H.testedVertex pair)) with
  | none => simp [HistoryTree.testedOrigin, hm] at h
  | some m =>
    cases hr : m.rank with
    | none =>
      by_cases he : m.name = 0 <;> simp [HistoryTree.testedOrigin, hm, hr, he] at h
    | some r =>
      have he : m.name = label ∧ r = w := by
        simpa [HistoryTree.testedOrigin, hm, hr] using h
      exact List.mem_map.mpr ⟨m, List.mem_of_find?_eq_some hm, by simp [markCode, hr, he.1, he.2]⟩

private theorem legalMove_of_reservedV5 {D : Trial} {k : ℕ} {H : HistoryTree k}
    {u : WithinMove H.vertices k} (h : ReservedMoveLegalV4 D H u) :
    legalMove D H.skeleton u := by
  cases u <;> exact h

def reservedPayingSlotNamesV5 (key : ReservedSourceKeyV2) : List ℕ :=
  key.first.names 2 ++ key.second.names 4

theorem reservedOccupied_payingSlot_detailsV5 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2} {y : key.Labels}
    (hy : y ∈ paired.occupied key) :
    ∃ M : Marked.SourceMoves D 4, paired.moves key y = some M ∧
      M.ranks = List.ofFn y.2 ∧
      (key.first.names M.base.nextMark ++ key.second.names M.first.after.nextMark =
        reservedPayingSlotNamesV5 key) ∧
      ∃ slot : Fin key.rankCount, key.paysAt D y M slot ∧
        pairMeet M.reservedSummand.history.original
          (if key.originalFirst then M.reservedSummand.second else M.reservedSummand.first) =
            freeQuantile D (y.2 slot) := by
  obtain ⟨hz, M, hm, hnz, hclass, horient⟩ := hy
  refine ⟨M, hm, ?_⟩
  let z : exterior := ⟨y.1, hz⟩
  let A := paired.appends key.tied z
  let rs := List.ofFn y.2
  have hp : ∃ p, Nonempty {B : protectedAppendsChoice D p y.1.2 // B.val = A} := by
    cases ht : key.tied
    · exact ⟨y.1.1, ⟨⟨paired.strict z, by simp [A, ReservedPairedAppendsV3.appends, ht]⟩⟩⟩
    · exact ⟨y.1.2, ⟨⟨paired.tied z, by simp [A, ReservedPairedAppendsV3.appends, ht]⟩⟩⟩
  obtain ⟨p, ⟨B, hB⟩⟩ := hp
  have hbaseNext : A.base.nextMark = 2 := hB ▸ B.property.2.2.2
  have hbase : ∀ m ∈ A.base.marks, m.rank = none := by
    rw [← hB]
    intro m hmem
    have hl := B.val.base.marksBelow m hmem
    rw [B.property.2.2.2] at hl
    have hname : m.name = 0 ∨ m.name = 1 := by omega
    obtain ⟨early, hem, hen, her, _⟩ := B.property.2.1
    obtain ⟨late, hlm, hln, hlr, _⟩ := B.property.2.2.1
    rcases hname with he | hl
    · rw [B.val.base.marksNamed m hmem early hem (he.trans hen.symm), her]
    · rw [B.val.base.marksNamed m hmem late hlm (hl.trans hln.symm), hlr]
  have hold (label : ℕ) (w : ℝ) : (label, some w) ∉ A.base.marks.map markCode := by
    intro h
    obtain ⟨m, hmem, eq⟩ := List.mem_map.mp h
    have hmrank : m.rank = some w := congrArg Prod.snd eq
    rw [hbase m hmem] at hmrank
    contradiction
  unfold ReservedPairedAppendsV3.moves at hm
  rw [dite_eq_left hz] at hm
  change (do
    let u ← key.first.read (v := A.base.vertices) (k := 4) rs
    let v ← key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
      (rs.drop key.first.rankCount)
    return ⟨A.base,A.first,u,A.second u,v⟩) = some M at hm
  cases hFirst : key.first.read (v := A.base.vertices) (k := 4) rs with
  | none => simp [hFirst] at hm
  | some u =>
    cases hSecond : key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
        (rs.drop key.first.rankCount) with
    | none => simp [hFirst, hSecond] at hm
    | some v =>
      simp [hFirst, hSecond] at hm
      subst M
      have ranks_eq : Marked.SourceMoves.moveRanks u ++ Marked.SourceMoves.moveRanks v = rs := by
        rw [move_read_ranks hFirst, move_read_ranks hSecond, ← List.take_add]
        exact List.take_of_length_le (by simp [rs, ReservedSourceKeyV2.rankCount])
      refine ⟨ranks_eq, ?_⟩
      let M : Marked.SourceMoves D 4 := ⟨A.base, A.first, u, A.second u, v⟩
      let X := M.reservedSummand
      let fresh := if key.originalFirst then X.second else X.first
      have hc : componentClass true (X.history.testedOrigin X.first)
          (X.history.testedOrigin X.second) .prefix .prefix .whole = some 6 := hclass
      have ho : (if key.originalFirst then !isDrawn (X.history.testedOrigin X.first) else
          isDrawn (X.history.testedOrigin X.first) && !isDrawn (X.history.testedOrigin X.second)) = true :=
        horient
      have hdrawn : ∃ label w, X.history.testedOrigin fresh = .drawn label w := by
        unfold fresh
        cases eq : key.originalFirst <;>
          cases e₁ : X.history.testedOrigin X.first <;>
          cases e₂ : X.history.testedOrigin X.second <;>
          simp_all [componentClass, isDrawn]
      obtain ⟨label, w, hw⟩ := hdrawn
      have hCoef : M.coefficient ≠ 0 := fun h => hnz (by rw [show _ = M.coefficient from rfl, h, mul_zero])
      have hCoef' : u.coefficient D A.base.skeleton *
          v.coefficient D (u.apply A.first).after.skeleton ≠ 0 := hCoef
      have hu := legal_of_moveWeight_ne A.base u (fun h => hCoef' (by rw [h, zero_mul]))
      have hv := legal_of_moveWeight_ne (u.apply A.first).after v (fun h => hCoef' (by rw [h, mul_zero]))
      have hnames : key.first.names M.base.nextMark ++ key.second.names M.first.after.nextMark =
          reservedPayingSlotNamesV5 key := by
        change key.first.names A.base.nextMark ++ key.second.names (u.apply A.first).after.nextMark = _
        rw [(move_markCodes A.firstGeometry u hu).2, hbaseNext]
        rfl
      refine ⟨hnames, ?_⟩
      have hMeet : pairMeet X.history.original fresh = freeQuantile D w :=
        (Route.drawnOrigin_creation A hbase u v (legalMove_of_reservedV5 hu)
          (legalMove_of_reservedV5 hv) fresh hw).2
      have hborn := drawn_mem_markCodes hw
      change (label, some w) ∈ (v.apply (A.second u)).after.marks.map markCode at hborn
      rw [(move_markCodes (A.secondGeometry u) v hv).1, (move_markCodes A.firstGeometry u hu).1,
        List.append_assoc, ← List.zip_append (by simpa using moved_names_length u A.base.nextMark),
        ← List.map_append, ranks_eq, ReservedMoveShape.ofNative_of_read hFirst,
        ReservedMoveShape.ofNative_of_read hSecond] at hborn
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((List.mem_append.mp hborn).resolve_left (hold label w))
      have hj' : j < key.rankCount := by
        simp only [List.length_zip, List.length_map, rs, List.length_ofFn] at hj
        exact (lt_min_iff.mp hj).2
      have hz : _ := List.getElem?_eq_getElem hj
      rw [he, List.getElem?_zip_eq_some] at hz
      have hRank : y.2 ⟨j, hj'⟩ = w := by
        simpa [rs, List.getElem?_map, List.getElem?_ofFn, hj'] using hz.2
      refine ⟨⟨j, hj'⟩, ⟨label, hz.1, by rw [hRank]; exact hw⟩, ?_⟩
      rw [hRank]
      exact hMeet

theorem reservedOccupied_payingSlotV5 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2} {y : key.Labels}
    (hy : y ∈ paired.occupied key) :
    ∃ M : Marked.SourceMoves D 4, paired.moves key y = some M ∧
      M.ranks = List.ofFn y.2 ∧ ∃ slot : Fin key.rankCount, key.paysAt D y M slot := by
  obtain ⟨M, hm, hr, _, slot, hpays, _⟩ := reservedOccupied_payingSlot_detailsV5 paired hy
  exact ⟨M, hm, hr, slot, hpays⟩

theorem reservedOccupied_payingSlot_ofSelectionV5 {D : Trial} {exterior : Set (Level × Level)}
    (selection : ProtectedReuseSelectionV2 D)
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    {key : ReservedSourceKeyV2} {y : key.Labels}
    (hy : y ∈ (ReservedPairedAppendsV3.ofSelection selection ordered).occupied key) :
    let paired := ReservedPairedAppendsV3.ofSelection selection ordered
    ∃ M : Marked.SourceMoves D 4, paired.moves key y = some M ∧
      M.ranks = List.ofFn y.2 ∧ ∃ slot : Fin key.rankCount, key.paysAt D y M slot :=
  reservedOccupied_payingSlotV5 _ hy

end SKUpper
