module
public import SKUpper.Assemblies.VI.ReservedSharedThermalGeometryDispatchV1
public import SKUpper.MarkedAdapters.RoundedRankLawV4
public import SKUpper.Route.Marked.ClockAddressPairGeometry
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.Assemblies.III.ReservedPrivateForkGeometryV6
import all SKUpper.Assemblies.VI.ReservedClassSevenThermalSquaresV4
import all SKUpper.Assemblies.VI.ReservedThermalSeparatedGeometryV1

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open Marked FiveScore

structure NativeThermalContacts where
  fork : Level
  first : Level
  second : Level

def nativeThermalMoveContacts {D : Trial} {k : ℕ} (H : HistoryTree k) (i : Fin k) :
    WithinMove H.vertices k → NativeThermalContacts :=
  let addr := choiceAddress D H.skeleton
  let terminal := fun j => (H.skeleton.terminal j, (1 : Level))
  let contact := fun j b => addressMeet H.skeleton (terminal j) (addr b)
  fun slot => match slot with
  | .oldPair l r _ => ⟨pairMeet H.original (l,r),pairMeet H.original (i,l),pairMeet H.original (i,r)⟩
  | .oldFresh j b => ⟨contact j b,pairMeet H.original (i,j),contact i b⟩
  | .separate b c => ⟨addressMeet H.skeleton (addr b) (addr c),contact i b,contact i c⟩
  | .same b => ⟨(addr b).2,contact i b,contact i b⟩
  | .branch b w => ⟨freeQuantile D w,contact i b,contact i b⟩

def readNativeThermalContacts {k : ℕ} (G : OriginalTree k) (i : Fin k) (f : Fin k × Fin k) :
    NativeThermalContacts :=
  ⟨pairMeet G f,pairMeet G (i,f.1),pairMeet G (i,f.2)⟩

private theorem pairMeet_keepAppend {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (i j : Fin k) :
    pairMeet B.after.original (B.keep.spin i,B.keep.spin j) = pairMeet H.original (i,j) :=
  PrivateForkGeometry.pairMeet_keep sameOriginalTerminal_of_contraction B.keep i j

private theorem pairMeet_oldExit {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {p : TreeAddress H.vertices} {j : Fin (B.after.vertices+1)} {l : Fin B.arity}
    (legal : legalAddress H.skeleton p) (located : Located B p j) (exits : FreshExit B j l) (i : Fin k) :
    pairMeet B.after.original (B.keep.spin i,l) = addressMeet H.skeleton (H.skeleton.terminal i,1) p := by
  rw [pairMeet,nativeMeet_eq_vertexMeet]
  exact (oldExit_contacts B legal located exits i).1

private theorem pairMeet_twoExits {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {p q : TreeAddress H.vertices} {i j : Fin (B.after.vertices+1)}
    (hp : legalAddress H.skeleton p) (hq : legalAddress H.skeleton q)
    (lp : Located B p i) (lq : Located B q j)
    (e₁ : FreshExit B i B.first) (e₂ : FreshExit B j B.second) (dis : DistinctExitFields B i j) :
    pairMeet B.after.original (B.first,B.second) = addressMeet H.skeleton p q := by
  rw [pairMeet,nativeMeet_eq_vertexMeet,twoFresh_vertexMeet B e₁ e₂ dis,
    ← show B.keep.point p = vertexAddress B.after.skeleton i from lp,
    ← show B.keep.point q = vertexAddress B.after.skeleton j from lq]
  exact B.keep.ancestry _ _ hp hq

theorem readNativeThermalContacts_eq_move
    {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (geo : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (h : legalMove D H.skeleton u) (i : Fin k) :
    let B := u.apply A
    readNativeThermalContacts B.after.original (B.keep.spin i) (B.first,B.second) =
      nativeThermalMoveContacts (D := D) H i u := by
  intro B
  cases u with
  | oldPair l r ne =>
    have g := geo.1 l r ne
    change B.first = B.keep.spin l ∧ B.second = B.keep.spin r ∧ _ at g
    simp only [readNativeThermalContacts,nativeThermalMoveContacts,g.1,g.2.1,pairMeet_keepAppend]
  | oldFresh l b =>
    obtain ⟨j,loc,first,exits,_,_⟩ := geo.2.1 l b h
    change Located B _ j at loc
    change B.first = B.keep.spin l at first
    change FreshExit B j B.second at exits
    simp only [readNativeThermalContacts,nativeThermalMoveContacts,first,pairMeet_keepAppend,
      pairMeet_oldExit B (choice_legalAddress h) loc exits]
  | separate b c =>
    obtain ⟨j,l,loc₁,loc₂,exit₁,exit₂,dis,_,_⟩ := geo.2.2.1 b c h.1 h.2
    have hb := choice_legalAddress h.1
    have hc := choice_legalAddress h.2
    change Located B _ j at loc₁
    change Located B _ l at loc₂
    change FreshExit B j B.first at exit₁
    change FreshExit B l B.second at exit₂
    change DistinctExitFields B j l at dis
    simp only [readNativeThermalContacts,nativeThermalMoveContacts,
      pairMeet_twoExits B hb hc loc₁ loc₂ exit₁ exit₂ dis,
      pairMeet_oldExit B hb loc₁ exit₁,pairMeet_oldExit B hc loc₂ exit₂]
  | same b =>
    obtain ⟨j,loc,exit₁,exit₂,dis,_,_⟩ := geo.2.2.2.1 b h
    have hb := choice_legalAddress h
    change Located B _ j at loc
    change FreshExit B j B.first at exit₁
    change FreshExit B j B.second at exit₂
    change DistinctExitFields B j j at dis
    simp only [readNativeThermalContacts,nativeThermalMoveContacts,
      pairMeet_twoExits B hb hb loc loc exit₁ exit₂ dis,
      pairMeet_oldExit B hb loc exit₁,pairMeet_oldExit B hb loc exit₂,addressMeet,ite_true,min_self]
  | branch b w =>
    obtain ⟨j,l,loc,outside,level,_,parent,exit₁,exit₂,dis,_,_⟩ := geo.2.2.2.2.1 b w h.1 h.2.1 h.2.2
    have hb := choice_legalAddress h.1
    change Located B _ j at loc
    change OutsideOld B l at outside
    change B.after.skeleton.level l = freeQuantile D w at level
    change B.after.skeleton.parent l = j at parent
    change FreshExit B l B.first at exit₁
    change FreshExit B l B.second at exit₂
    change DistinctExitFields B l l at dis
    have fork : pairMeet B.after.original (B.first,B.second) = freeQuantile D w := by
      rw [pairMeet,nativeMeet_eq_vertexMeet,twoFresh_vertexMeet B exit₁ exit₂ dis]
      change addressMeet (A.branch b w).after.skeleton
        (vertexAddress _ l) (vertexAddress _ l) = _
      simpa only [vertexAddress,addressMeet,Prod.fst,Prod.snd,ite_eq_left rfl,ite_true,min_self] using level
    have first : pairMeet B.after.original (B.keep.spin i,B.first) =
        addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b) := by
      rw [pairMeet,nativeMeet_eq_vertexMeet]
      exact (futureExit_contacts B hb loc outside parent exit₁ i).1
    have second : pairMeet B.after.original (B.keep.spin i,B.second) =
        addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b) := by
      rw [pairMeet,nativeMeet_eq_vertexMeet]
      exact (futureExit_contacts B hb loc outside parent exit₂ i).1
    simp only [readNativeThermalContacts,nativeThermalMoveContacts,fork,first,second]

theorem nativeThermalContacts_of_selectedSource
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) (y : P.native.occupied) :
    let M := P.native.source y
    let X := M.reservedSummand
    let F := if key.originalFirst then X.second else X.first
    readNativeThermalContacts X.history.original (X.original 0) F =
      if key.originalFirst then
        nativeThermalMoveContacts (D := D) M.first.after (M.first.keep.spin 0) M.secondMove
      else nativeThermalMoveContacts (D := D) M.base 0 M.firstMove := by
  intro M X F
  obtain ⟨p,B,u,v,hM⟩ := reservedPairedMoves_from_packetV4 A (P.moves_eq y y.property)
  obtain ⟨_,N,hN,nonzero,_,_⟩ := P.occupied_subset y.property
  have e : N = M := Option.some.inj (hN.symm.trans (P.moves_eq y y.property))
  have hc : M.coefficient ≠ 0 := right_ne_zero_of_mul (e ▸ nonzero)
  revert X F
  dsimp only [M] at hc ⊢
  rw [hM] at hc ⊢
  let U := u.apply B.val.first
  let V := v.apply (B.val.second u)
  have hu : legalMove D B.val.base.skeleton u :=
    legalMove_of_coefficient_neV4 u (left_ne_zero_of_mul hc)
  have hv : legalMove D U.after.skeleton v :=
    legalMove_of_coefficient_neV4 v (right_ne_zero_of_mul hc)
  cases key.originalFirst
  · change readNativeThermalContacts V.after.original (V.keep.spin (U.keep.spin 0))
      (V.keep.spin U.first,V.keep.spin U.second) = nativeThermalMoveContacts (D := D) B.val.base 0 u
    calc
      _ = readNativeThermalContacts U.after.original (U.keep.spin 0) (U.first,U.second) := by
        simp only [readNativeThermalContacts,pairMeet_keepAppend]
        rfl
      _ = _ := readNativeThermalContacts_eq_move B.val.first B.val.firstGeometry u hu 0
  · change readNativeThermalContacts V.after.original (V.keep.spin (U.keep.spin 0)) (V.first,V.second) =
      nativeThermalMoveContacts (D := D) U.after (U.keep.spin 0) v
    exact readNativeThermalContacts_eq_move (B.val.second u) (B.val.secondGeometry u) v hv (U.keep.spin 0)

private theorem legalAddress_lower {v k : ℕ} {T : MarkedSkeleton v k} {b : TreeAddress v}
    (h : legalAddress T b) : T.level (T.parent b.1) ≤ b.2 := by
  rcases h with eq | between
  · rw [eq]
    exact ancestryLevel_le _ (Subdivision.ancestry_parent _ _)
  · exact between.1.le

private theorem legalAddress_upper {v k : ℕ} {T : MarkedSkeleton v k} {b : TreeAddress v}
    (h : legalAddress T b) : b.2 ≤ T.level b.1 := h.elim Eq.le (fun h => h.2.le)

private theorem addressMeet_le_both_of_legal {v k : ℕ} {T : MarkedSkeleton v k}
    {a b : TreeAddress v} (ha : legalAddress T a) (hb : legalAddress T b) :
    addressMeet T a b ≤ a.2 ∧ addressMeet T a b ≤ b.2 := by
  rw [MarkedHeat.addressMeet_eq_clip_descendant_contact T a b a.1 b.1
    (Subdivision.ancestry_refl _ _) (Subdivision.ancestry_refl _ _)
    (legalAddress_lower ha) (legalAddress_upper ha) (legalAddress_lower hb) (legalAddress_upper hb)]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _)⟩

private theorem terminalTop_legal {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin k) :
    legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm

theorem nativeAddressContact_le_time {D : Trial} {k : ℕ} {H : HistoryTree k}
    (i : Fin k) (b : AddressChoice H.vertices) (legal : legalChoice D H.skeleton b) :
    addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b) ≤
      (choiceAddress D H.skeleton b).2 :=
  (addressMeet_le_both_of_legal (terminalTop_legal H.skeleton i) (choice_legalAddress legal)).2

theorem branch_nativeThermalContacts_strict
    {D : Trial} {k : ℕ} {H : HistoryTree k} (b : AddressChoice H.vertices) (w : ℝ)
    (legal : legalMove D H.skeleton (.branch b w)) (i : Fin k) :
    let C := nativeThermalMoveContacts (D := D) H i (.branch b w)
    C.first < C.fork ∧ C.second < C.fork :=
  let h := (nativeAddressContact_le_time i b legal.1).trans_lt legal.2.2
  ⟨h,h⟩

def nativeMoveNotBranch {v k : ℕ} : WithinMove v k → Prop
  | .branch _ _ => False
  | _ => True

theorem nativeMove_fork_le_creationRank
    {D : Trial} {k : ℕ} {H : HistoryTree k} (u : WithinMove H.vertices k)
    (legal : legalMove D H.skeleton u) (i : Fin k)
    (notBranch : nativeMoveNotBranch u)
    {w : ℝ} (hw : w ∈ u.creationRanks) :
    (nativeThermalMoveContacts (D := D) H i u).fork ≤ freeQuantile D w := by
  have rankTime (b : AddressChoice H.vertices) (mem : w ∈ choiceRanks b) :
      (choiceAddress D H.skeleton b).2 = freeQuantile D w := by
    rcases b with b | ⟨b,z⟩
    · simp [choiceRanks] at mem
    · cases List.mem_singleton.mp mem
      rfl
  cases u with
  | oldPair _ _ _ => exact False.elim ((List.not_mem_nil) hw)
  | oldFresh j b =>
    change addressMeet H.skeleton (H.skeleton.terminal j,1) (choiceAddress D _ b) ≤ _
    rw [← rankTime b hw]
    exact nativeAddressContact_le_time j b legal
  | same b =>
    change (choiceAddress D H.skeleton b).2 ≤ _
    exact (rankTime b hw).le
  | separate b c =>
    change addressMeet H.skeleton (choiceAddress D _ b) (choiceAddress D _ c) ≤ _
    obtain ⟨left,right⟩ := addressMeet_le_both_of_legal (choice_legalAddress legal.1) (choice_legalAddress legal.2)
    rcases List.mem_append.mp hw with h | h
    · exact left.trans_eq (rankTime b h)
    · exact right.trans_eq (rankTime c h)
  | branch _ _ => exact notBranch.elim

theorem same_branch_nativeThermalContacts_bound
    {D : Trial} {k : ℕ} {H : HistoryTree k} (u : WithinMove H.vertices k)
    (legal : legalMove D H.skeleton u) (i : Fin k) :
    let C := nativeThermalMoveContacts (D := D) H i u
    (match u with | .same _ | .branch _ _ => True | _ => False) →
    C.first ≤ C.fork ∧ C.second ≤ C.fork := by
  intro C shape
  cases u with
  | oldPair _ _ _ => exact False.elim shape
  | oldFresh _ _ => exact False.elim shape
  | separate _ _ => exact False.elim shape
  | same b => exact ⟨nativeAddressContact_le_time i b legal,nativeAddressContact_le_time i b legal⟩
  | branch b w =>
    have le := (nativeAddressContact_le_time i b legal.1).trans legal.2.2.le
    exact ⟨le,le⟩

end SKUpper.Route
