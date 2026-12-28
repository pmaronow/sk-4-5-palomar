module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeKeyRowsV1
public import SKUpper.Assemblies.VI.ReservedFixedNativeDeparturesV1
import all SKUpper.Assemblies.VI.ReservedClassSevenOverrunGeometryV4
import all SKUpper.Assemblies.VI.ReservedClassFourMeetV5
import all SKUpper.Assemblies.III.ReservedPrivateForkGeometryV6
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.NativeSchedule
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

def strictEarlyBranchFirstMoveV1 {D : Trial} (A : ConnectedAppends D 4) : A.FirstChoice :=
  .oldPair 0 1 (by decide)

def strictEarlyBranchAddressV1 {D : Trial} (A : ConnectedAppends D 4) :
    Fin (((strictEarlyBranchFirstMoveV1 A).apply A.first).after.vertices + 1) :=
  ((strictEarlyBranchFirstMoveV1 A).apply A.first).keep.vertex (A.base.contraction.point [.advance]).1

def strictEarlyBranchMovesV1 {D : Trial} (A : ConnectedAppends D 4) (w : ℝ) :
    Marked.SourceMoves D 4 :=
  ⟨A.base, A.first, strictEarlyBranchFirstMoveV1 A, A.second (strictEarlyBranchFirstMoveV1 A),
    .branch (.inl (strictEarlyBranchAddressV1 A)) w⟩

def strictEarlyBranchKeyV1 {D : Trial} (A : ConnectedAppends D 4) : ReservedSourceKeyV2 :=
  ⟨false, .oldPair 0 1, .branch (.structural (strictEarlyBranchAddressV1 A).val), true, .prefix⟩

private theorem strictOriginalEarly_ancestry {k : ℕ} {H : HistoryTree k} {i : Fin (H.vertices+1)}
    {j : Fin k} (ha : onAncestry H.skeleton i (H.skeleton.terminal j)) :
    addressMeet H.skeleton (i, H.skeleton.level i) (H.skeleton.terminal j, 1) =
      H.skeleton.level i := by
  rw [← H.skeleton.ends j]
  exact (SKUpper.meet_vertex H.skeleton i (a := SKUpper.atVertex H.skeleton (H.skeleton.terminal j))
    (Or.inl rfl)).mpr ((SKUpper.through_vertex H.skeleton).mpr ha)

private theorem originalEarlyPoint {p q : Level} {H : HistoryTree 4}
    (hOriginal : IsProtectedOriginal p q H.original)
    (hNamed : NamedOriginalFork H 0 [.advance]) :
    let pt := H.contraction.point [.advance]
    H.skeleton.level pt.1 = q ∧
      (∀ j : Fin 4, onAncestry H.skeleton pt.1 (H.skeleton.terminal j)) := by
  intro pt
  obtain ⟨_, _, _, _, hAt⟩ := hNamed
  have hBase (j : Fin 4) (hj : j = 2 ∨ j = 3) :
      commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels j) = [.advance] ∧
        pairMeet H.original (0,j) = q := by
    obtain ⟨_, hOriginal⟩ := hOriginal
    rcases hj with rfl | rfl <;> rw [hOriginal] <;> exact ⟨rfl,rfl⟩
  have h10 : commonFieldPath H.original.tree (H.original.labels 1) (H.original.labels 2) =
      [.advance] := by rw [hOriginal.2]; rfl
  obtain ⟨hPath,hMeet⟩ := hBase 2 (Or.inl rfl)
  have hTime := SKUpper.commonPoint_time H 0 2
  change (H.contraction.point (commonFieldPath H.original.tree (H.original.labels 0)
    (H.original.labels 2))).2 = _ at hTime
  rw [hPath, hMeet] at hTime
  refine ⟨?_,?_⟩
  · change pt = _ at hAt
    change pt.2 = _ at hTime
    rw [hAt] at hTime ⊢
    exact hTime
  · intro j
    have h₀ := SKUpper.commonPoint_ancestry H 0 2
    have h₁ := SKUpper.commonPoint_ancestry H 1 2
    have h₃ := SKUpper.commonPoint_ancestry H 0 3
    unfold SKUpper.commonPoint at h₀ h₁ h₃
    rw [hPath] at h₀
    rw [h10] at h₁
    rw [(hBase 3 (Or.inr rfl)).1] at h₃
    fin_cases j
    · exact h₀.1
    · exact h₁.1
    · exact h₀.2
    · exact h₃.2

theorem strictEarlyBranch_nativeGeometryV1 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hFuture : q < freeQuantile D w) :
    let M := strictEarlyBranchMovesV1 A.val w
    let key := strictEarlyBranchKeyV1 A.val
    let X := M.reservedSummand
    let G := X.history.original
    X.first = (X.original 0, X.original 1) ∧
      pairMeet G X.second = freeQuantile D w ∧
      (∀ i : Fin 4, pairMeet G (X.second.1, X.original i) = q) ∧
      (∀ i : Fin 4, pairMeet G (X.second.2, X.original i) = q) ∧
      reservedSourceMark M 0 = q ∧ reservedSourceMark M 1 = p ∧
      reservedSourceMark M 2 = freeQuantile D w ∧
      key.meet M = q ∧ reservedFixedDepartureV2 key true M = q ∧
      reservedFixedDepartureV2 key false M = q := by
  intro M key X G
  let B := A.val
  let H := B.base
  let u := strictEarlyBranchFirstMoveV1 B
  let U := u.apply B.first
  let e := (H.contraction.point [.advance]).1
  let i := strictEarlyBranchAddressV1 B
  let b : AddressChoice U.after.vertices := .inl i
  let V := (B.second u).branch b w
  have hFirst : X.first = (X.original 0, X.original 1) := by
    have g := B.firstGeometry.1 0 1 (by decide)
    change U.first = U.keep.spin 0 ∧ U.second = U.keep.spin 1 ∧ _ at g
    change (V.keep.spin U.first, V.keep.spin U.second) =
      (V.keep.spin (U.keep.spin 0), V.keep.spin (U.keep.spin 1))
    rw [g.1,g.2.1]
  obtain ⟨hEarly, hAncestry⟩ := originalEarlyPoint A.property.1 A.property.2.1
  change H.skeleton.level e = q at hEarly
  have hLevel : U.after.skeleton.level i = q := by
    change U.after.skeleton.level (U.keep.vertex e) = q
    rw [PrivateForkGeometry.keep_vertex_level, hEarly]
  have hContact (j : Fin 4) :
      addressMeet U.after.skeleton (choiceAddress D U.after.skeleton b)
        (U.after.skeleton.terminal (U.keep.spin j), 1) = q := by
    have anc := SKUpper.keep_ancestryV4 U.keep (hAncestry j)
    rw [U.keep.terminals] at anc
    change onAncestry U.after.skeleton i _ at anc
    change addressMeet U.after.skeleton (i, U.after.skeleton.level i)
      (U.after.skeleton.terminal (U.keep.spin j), 1) = q
    rw [strictOriginalEarly_ancestry anc, hLevel]
  have hEnter : (choiceAddress D U.after.skeleton b).2 < freeQuantile D w := by
    change U.after.skeleton.level i < freeQuantile D w
    rwa [hLevel]
  obtain ⟨entry, above, hAt, hOut, hClock, _, hParent, hExit₁, hExit₂, hDistinct, _, _⟩ :=
    (B.secondGeometry u).2.2.2.2.1 b w trivial hw hEnter
  have hPaid : pairMeet G X.second = freeQuantile D w := by
    change pairMeet V.after.original (V.first,V.second) = _
    rw [pairMeet, nativeMeet_eq_vertexMeet, twoFresh_vertexMeet V hExit₁ hExit₂ hDistinct]
    simpa only [vertexAddress, addressMeet, ite_true, min_self] using hClock
  have hFreshContact (j : Fin 4) :
      pairMeet G (X.second.1, X.original j) = q ∧
        pairMeet G (X.second.2, X.original j) = q := by
    constructor
    · change pairMeet V.after.original (V.first, V.keep.spin (U.keep.spin j)) = q
      rw [pairMeet, nativeMeet_eq_vertexMeet]
      exact (futureExit_contacts V (Or.inl rfl) hAt hOut hParent hExit₁ (U.keep.spin j)).2.trans
        (hContact j)
    · change pairMeet V.after.original (V.second, V.keep.spin (U.keep.spin j)) = q
      rw [pairMeet, nativeMeet_eq_vertexMeet]
      exact (futureExit_contacts V (Or.inl rfl) hAt hOut hParent hExit₂ (U.keep.spin j)).2.trans
        (hContact j)
  have hKeep (i j : Fin 4) : pairMeet G (X.original i, X.original j) = pairMeet H.original (i,j) :=
    (PrivateForkGeometry.pairMeet_keep sameOriginalTerminal_of_contraction V.keep
      (U.keep.spin i) (U.keep.spin j)).trans
      (PrivateForkGeometry.pairMeet_keep sameOriginalTerminal_of_contraction U.keep i j)
  have hQ : pairMeet G (X.original 2, X.original 3) = q := by
    rw [hKeep, A.property.1.2]
    rfl
  have hP : pairMeet G X.first = p := by
    rw [hFirst, hKeep, A.property.1.2]
    rfl
  have hPairContact : pairMeet G (X.original 0, X.second.1) = q := by
    rw [pairMeet, meetLevel_commV3 G.level G.tree]
    exact (hFreshContact 0).1
  have hMeet : key.meet M = q := by
    change min (pairMeet G X.second) (pairMeet G (X.original 0,X.second.1)) = q
    rw [hPaid,hPairContact,min_eq_right hFuture.le]
  have hRaw : reservedFixedDepartureV2 key true M = q := by
    rw [reservedFixedDeparture_raw_eq_meetsV1]
    · change min (pairMeet G X.second)
        (max (min (pairMeet G X.first) (pairMeet G (X.second.1,X.original 0)))
          (max (pairMeet G (X.second.1,X.original 2)) (pairMeet G (X.second.1,X.original 3)))) = q
      rw [hPaid,hP,(hFreshContact 0).1,(hFreshContact 2).1,(hFreshContact 3).1,
        max_self,max_eq_right (min_le_right p q),min_eq_right hFuture.le]
    · change commonFieldPath G.tree (G.labels X.first.1) (G.labels X.first.2) <+:
        terminalNode G.tree (G.labels (X.original 0))
      rw [hFirst]
      exact (SKUpper.commonPath G.tree (G.labels (X.original 0)) (G.labels (X.original 1))).2.1
  exact ⟨hFirst,hPaid,fun j => (hFreshContact j).1,fun j => (hFreshContact j).2,
    hQ,hP,hPaid,hMeet,hRaw,hMeet⟩

theorem strictEarlyBranch_pairedMovesV1 {D : Trial} {exterior : Set (Level × Level)}
    (P : ReservedPairedAppendsV3 D exterior) (z : exterior) (w : ℝ) :
    let A := (P.strict z).val
    let key := strictEarlyBranchKeyV1 A
    let y : key.Labels := (z.val, fun _ => w)
    P.moves key y = some (strictEarlyBranchMovesV1 A w) := by
  intro A key y
  unfold ReservedPairedAppendsV3.moves
  rw [dite_eq_left (show y.1 ∈ exterior from z.property)]
  let i := strictEarlyBranchAddressV1 A
  have hA : P.appends key.tied ⟨y.1,z.property⟩ = A := rfl
  rw [hA]
  have hRanks : List.ofFn y.2 = [w] := by
    change List.ofFn (n := 1) (fun _ => w) = _
    simp [List.ofFn_succ]
  rw [hRanks]
  have h₁ : key.first.read (v := A.base.vertices) (k := 4) [w] =
      some (strictEarlyBranchFirstMoveV1 A) := by
    simp [key, strictEarlyBranchKeyV1, strictEarlyBranchFirstMoveV1, ReservedMoveShape.read]
  change (do
    let u ← key.first.read (v := A.base.vertices) (k := 4) [w]
    let v ← key.second.read (v := (u.apply A.first).after.vertices)
      (k := (u.apply A.first).arity) ([w].drop key.first.rankCount)
    pure (⟨A.base,A.first,u,A.second u,v⟩ : Marked.SourceMoves D 4)) =
      some (strictEarlyBranchMovesV1 A w)
  rw [h₁]
  change (do
    let v ← key.second.read (v := ((strictEarlyBranchFirstMoveV1 A).apply A.first).after.vertices)
      (k := ((strictEarlyBranchFirstMoveV1 A).apply A.first).arity) [w]
    pure (⟨A.base,A.first,strictEarlyBranchFirstMoveV1 A,A.second (strictEarlyBranchFirstMoveV1 A),v⟩ :
      Marked.SourceMoves D 4)) = some (strictEarlyBranchMovesV1 A w)
  have h₂ : key.second.read (v := ((strictEarlyBranchFirstMoveV1 A).apply A.first).after.vertices)
      (k := ((strictEarlyBranchFirstMoveV1 A).apply A.first).arity) [w] = some (.branch (.inl i) w) := by
    simp [key, strictEarlyBranchKeyV1, i, ReservedMoveShape.read, ReservedAddressShape.read,
      ReservedAddressShape.rankCount, (strictEarlyBranchAddressV1 A).isLt]
  rw [h₂]
  rfl

theorem strictEarlyBranch_selectedRowV1 {D : Trial} {exterior : Set (Level × Level)}
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (z : exterior) (w : ℝ)
    (hOcc :
      let P := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
      let key := strictEarlyBranchKeyV1 (P.strict z).val
      (z.val, fun _ => w) ∈ P.occupied key) :
    let P := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    let A := (P.strict z).val
    let key := strictEarlyBranchKeyV1 A
    let y : key.Labels := (z.val, fun _ => w)
    let x : ProtectedExterior := ⟨z.val,ordered z z.property⟩
    let point := shapePoint x key.first key.second y.2
    ∃ J : RowIndex choices (protectedScheduledFamilyV1 key.tied),
      J.shapeKey = (key.first,key.second) ∧ point ∈ J.occupied ∧
      scheduledRowMovesV1 (J.row g) point = strictEarlyBranchMovesV1 A w := by
  intro P A key y x point
  obtain ⟨J,⟨hKey,hPoint⟩,_⟩ := selectedOccupiedKey_uniqueNativeRowV1 ordered choices g key y
    z.property hOcc
  have h := selectedKeyMoves_eq_nativeRowV1 ordered choices g key y z.property J hKey hPoint
  change P.moves key y = some (scheduledRowMovesV1 (J.row g) point) at h
  exact ⟨J,hKey,hPoint,Option.some.inj (h.symm.trans (strictEarlyBranch_pairedMovesV1 P z w))⟩

end SKUpper.Route
