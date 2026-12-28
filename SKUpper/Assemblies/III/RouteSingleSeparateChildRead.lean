module
public import SKUpper.Assemblies.III.RouteSingleSeparatePlacementBuckets
public import SKUpper.Assemblies.III.RouteSingleSeparateChildParity
public import SKUpper.Assemblies.III.RouteSingleSeparateThreeRead
import all SKUpper.Route.TaggedMixedChildNative
public import SKUpper.Route.TaggedTiedFourChildContacts
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

namespace SKUpper.Route.SingleSeparatePlacement

open private legal_choice_addr through_child addr_le anc_levels
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private taggedCutPartSet_some from SKUpper.Route.TaggedMixedChildPlacement
open private addressMeet_comm from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
open private keptPairMeet terminalMeets_of_contraction TaggedEarlierV3.addressMeet_fork from SKUpper.Assemblies.III.TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def evalLabels (D : Trial) {k : ℕ} (G : OriginalTree k) (p : Level) (x : ℝ)
    (L : List (Fin k)) : ℝ :=
  (scalarOccupiedForkTree G.tree (L.map G.labels)).eval D 0 (varianceMap D ∘ G.level) (varianceMap D p) x

theorem evalLabels_perm (D : Trial) {k : ℕ} (G : OriginalTree k) (p : Level) (x : ℝ)
    {L M : List (Fin k)} (h : L.Perm M) :
    evalLabels D G p x L = evalLabels D G p x M := by
  unfold evalLabels
  rw [scalarOccupiedForkTree_perm _ _ _ (h.map G.labels)]

section Reads

variable {D : Trial} (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
  (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
  {k : ℕ} {H : HistoryTree k} (V : AddressedAppend H) (q i : Fin (H.vertices+1))
  (hi : i ∈ taggedVertexChildren H.skeleton q) (C : SingleSeparateChild k) (fit : C.Fits H.skeleton q i)

private theorem pairMeet_in_two
    {l r : Fin k} (fit : TiedFourTwoLeafChild H.skeleton q i l r) :
    pairMeet V.after.original (V.keep.spin l,V.keep.spin r) = H.skeleton.level i := by
  let T := H.skeleton
  have meet := keptPairMeet V l r
  have hNative : pairMeet H.original (l,r) = addressMeet T (T.terminal l,1) (T.terminal r,1) :=
    terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ l r
  rw [meet,hNative]
  have nz : T.terminal l ≠ 0 := by
    intro h
    have hl := T.ends l
    rw [h,T.rootLevel] at hl
    exact zero_ne_one hl
  exact TaggedEarlierV3.addressMeet_fork T nz fit.distinct fit.left_parent fit.right_parent
    (T.ends l) (T.ends r) fit.split_below_terminal

include hi in
private theorem cut_le_split : H.skeleton.level q ≤ H.skeleton.level i := by
  obtain ⟨hne,par⟩ := (Finset.mem_filter.mp hi).2
  have h := (H.skeleton.parentEarlier i hne).2.le
  rwa [par] at h

include clock flow hN hi

theorem twoChild_value (l r : Fin k) (fit : TiedFourTwoLeafChild H.skeleton q i l r) (x : ℝ) :
    evalLabels D V.after.original (H.skeleton.level q) x [V.keep.spin l,V.keep.spin r] =
      tiedFourPairContinuation D (varianceMap D (H.skeleton.level q)) (varianceMap D (H.skeleton.level i)) x := by
  let G := V.after.original
  let a := G.labels (V.keep.spin l)
  let b := G.labels (V.keep.spin r)
  let mono := clock.1.2.2.2.2.1.monotone
  have ne : a ≠ b :=
    G.labels.injective.ne (V.keep.spin_injective.ne (fun e => fit.distinct (congrArg H.skeleton.terminal e)))
  have lev : meetLevel (varianceMap D ∘ G.level) a b = varianceMap D (H.skeleton.level i) :=
    congrArg (varianceMap D) (pairMeet_in_two V q i fit)
  exact scalarOccupiedForkTree_two_distinct_eval D clock flow hN (varianceMap D ∘ G.level)
    G.tree a b ne _ _ (mono (cut_le_split q i hi)) lev x

theorem oldChild_read (R : SingleFirstSeparateChildRoster H.skeleton q)
    (old : Fin k) (onChild : onAncestry H.skeleton i (H.skeleton.terminal old)) (x : ℝ) :
    evalLabels D V.after.original (H.skeleton.level q) x (((R.C i).labels.map V.keep.spin) ++ [V.keep.spin old]) =
      (R.C i).old D H.skeleton q i 0 x old := by
  have owned := (R.attached i hi old).mp onChild
  have fitted := R.fits i hi
  let G := V.after.original
  let Q := varianceMap D ∘ G.level
  let p := H.skeleton.level q
  cases h : R.C i with
  | empty =>
    rw [h,SingleSeparateChild.labels] at owned
    exact (List.not_mem_nil owned).elim
  | one j =>
    rw [h,SingleSeparateChild.labels,List.mem_singleton] at owned
    subst old
    have v := scalarOccupiedForkTree_two_equal_eval D clock Q G.tree (G.labels (V.keep.spin j)) (varianceMap D p) x
    simp only [SingleSeparateChild.old,ite_true]
    exact v
  | two l r =>
    rw [h,SingleSeparateChild.labels] at owned
    rw [h] at fitted
    have ne : G.labels (V.keep.spin l) ≠ G.labels (V.keep.spin r) :=
      G.labels.injective.ne (V.keep.spin_injective.ne (fun e => fitted.distinct (congrArg H.skeleton.terminal e)))
    let a := varianceMap D p
    have enough : a ≤ meetLevel Q (G.labels (V.keep.spin l)) (G.labels (V.keep.spin r)) :=
      (clock.1.2.2.2.2.1.monotone (cut_le_split q i hi)).trans_eq
        (congrArg (varianceMap D) (pairMeet_in_two V q i fitted)).symm
    have en' : a ≤ meetLevel Q (G.labels (V.keep.spin r)) (G.labels (V.keep.spin l)) :=
      enough.trans_eq (meetLevel_commV3 _ _ _ _)
    simp only [SingleSeparateChild.old,ite_eq_left onChild]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at owned
    rcases owned with eq | eq
    · subst old
      exact scalarOccupiedForkTree_repeated_eval D clock flow hN Q G.tree _ _ ne a enough x
    · subst old
      have perm : [V.keep.spin l,V.keep.spin r,V.keep.spin r].Perm
          [V.keep.spin r,V.keep.spin l,V.keep.spin r] := List.Perm.swap _ _ _
      refine (evalLabels_perm D G p x perm).trans ?_
      exact scalarOccupiedForkTree_repeated_eval D clock flow hN Q G.tree _ _ ne.symm a en' x

include fit in

theorem freshChild_read
    (b : AddressChoice H.vertices) (legal : legalChoice D H.skeleton b)
    (nonterminal : (choiceAddress D H.skeleton b).2 < (1 : Level))
    (z : Fin (V.after.vertices+1)) (located : Located V (choiceAddress D H.skeleton b) z)
    (f : Fin V.arity) (exit : FreshExit V z f)
    (onChild : onAncestry H.skeleton i (choiceAddress D H.skeleton b).1) (x : ℝ) :
    evalLabels D V.after.original (H.skeleton.level q) x ((C.labels.map V.keep.spin) ++ [f]) =
      C.rank D H.skeleton q i 0 x b := by
  let T := H.skeleton
  let G := V.after.original
  let p := T.level q
  let a := varianceMap D p
  let Q := varianceMap D ∘ G.level
  let addr := choiceAddress D T b
  let mono := clock.1.2.2.2.2.1.monotone
  have hQ : Antitone Q := mono.comp_antitone G.schedule.1
  have hLegal : legalAddress T addr := legal_choice_addr legal
  have low : p ≤ addr.2 := (through_child T hLegal hi onChild).2.le
  have hPart : some i ∈ taggedCutPartSet T q := (taggedCutPartSet_some T q i).2 hi
  have hCut : p ≤ T.level i := cut_le_split q i hi
  cases C with
  | empty =>
    simp only [SingleSeparateChild.rank,ite_eq_left onChild]
    exact scalarOccupiedForkTree_one_eval D clock flow hN Q G.tree (G.labels f) a x
  | one l =>
    have has : onAncestry T i (T.terminal l) := fit
    let t := addressMeet T addr (T.terminal l,1)
    have hT : p ≤ t := ((sourceMeet_gt_iff_child T q addr (T.terminal l,1) _ _
      hPart hPart hLegal (Or.inl (T.ends l).symm) onChild has).2 ⟨i,rfl,rfl⟩).le
    have meet : pairMeet G (V.keep.spin l,f) = t :=
      (freshExit_old_pairMeet sameOriginalTerminal_of_contraction V _ hLegal z located f exit l).trans
        (addressMeet_comm T _ _)
    have distinction : G.labels (V.keep.spin l) ≠ G.labels f := G.labels.injective.ne (exit.1 l)
    have raw := scalarOccupiedForkTree_two_distinct_eval D clock flow hN Q G.tree
      (G.labels (V.keep.spin l)) (G.labels f) distinction a (varianceMap D t) (mono hT)
        (congrArg (varianceMap D) meet) x
    have expr := taggedScalarPairFrom_eq_columnTransition D clock flow hN 0 a (varianceMap D t) (mono hT)
      (fun _ => x)
    simp only [SingleSeparateChild.rank,ite_eq_left onChild]
    change _ = taggedMixedChildMeetValue D 0 p (fun _ => x) t
    rw [taggedMixedChildMeetValue,max_eq_right (mono hT)]
    exact raw.trans expr.symm
  | two l r =>
    have child : TiedFourTwoLeafChild T q i l r := fit
    let L := G.labels (V.keep.spin l)
    let R := G.labels (V.keep.spin r)
    let F := G.labels f
    let split := varianceMap D (T.level i)
    let demand := varianceMap D addr.2
    have differs : L ≠ R := G.labels.injective.ne
      (V.keep.spin_injective.ne (fun e => child.distinct (congrArg T.terminal e)))
    have newL : L ≠ F := G.labels.injective.ne (exit.1 l)
    have newR : R ≠ F := G.labels.injective.ne (exit.1 r)
    have info := child.meets_of_freshEndpoint V addr hLegal z f located exit
    have old : meetLevel Q L R = split := congrArg (varianceMap D) info.1
    have meetIn : addr.1 = i → meetLevel Q L F = demand ∧ meetLevel Q R F = demand :=
      fun h => ⟨congrArg (varianceMap D) (info.2.1 h).1,congrArg (varianceMap D) (info.2.1 h).2⟩
    have meetL : addr.1 = T.terminal l → meetLevel Q L F = demand ∧ meetLevel Q R F = split :=
      fun h => ⟨congrArg (varianceMap D) (info.2.2.1 h).1,congrArg (varianceMap D) (info.2.2.1 h).2⟩
    have meetR : addr.1 = T.terminal r → meetLevel Q L F = split ∧ meetLevel Q R F = demand :=
      fun h => ⟨congrArg (varianceMap D) (info.2.2.2 h).1,congrArg (varianceMap D) (info.2.2.2 h).2⟩
    have caseStem (stem : addr.1 = i) : addr.2 ≤ T.level i := (addr_le T hLegal).trans_eq (congrArg T.level stem)
    have caseFar (j : Fin k) (node : addr.1 = T.terminal j) (par : T.parent (T.terminal j) = i) :
        T.level i ≤ addr.2 := by
      rcases hLegal with h | h
      · have eq : addr.2 = 1 := h.trans ((congrArg T.level node).trans (T.ends j))
        exact (nonterminal.ne eq).elim
      · have le := h.1.le
        rwa [node,par] at le
    simp only [SingleSeparateChild.rank,ite_eq_left onChild]
    change (scalarOccupiedForkTree G.tree [L,R,F]).eval D 0 Q a x =
      tiedFourTwoLeafEndpointRead D T q i x b
    cases b with
    | inl j =>
      have chosen : j = i := by
        rcases child.exhaustive j onChild with h | h | h
        · exact h
        · have e : addr.2 = 1 := (congrArg T.level h).trans (T.ends l)
          exact (nonterminal.ne e).elim
        · have e : addr.2 = 1 := (congrArg T.level h).trans (T.ends r)
          exact (nonterminal.ne e).elim
      have splitAt : demand = split := congrArg (fun j => varianceMap D (T.level j)) chosen
      have h := meetIn chosen
      rw [splitAt] at h
      simp only [tiedFourTwoLeafEndpointRead,ite_eq_left chosen]
      exact scalarOccupiedForkTree_three_equal_eval D clock flow hN Q hQ G.tree L R F differs newL newR a split
        (mono hCut) old h.1 h.2 x
    | inr b =>
      obtain ⟨j,w⟩ := b
      simp only [tiedFourTwoLeafEndpointRead]
      rcases child.exhaustive j onChild with stem | left | right
      · rw [ite_eq_left stem]
        exact scalarOccupiedForkTree_three_stem_eval D clock flow hN Q hQ G.tree L R F differs newL newR
          a split demand (mono low) (mono (caseStem stem)) old (meetIn stem).1 (meetIn stem).2 x
      · have ne : j ≠ i := fun e => child.split_below_terminal.ne
          ((congrArg T.level (e.symm.trans left)).trans (T.ends l))
        rw [ite_eq_right ne]
        exact scalarOccupiedForkTree_three_far_eval D clock flow hN Q hQ G.tree L R F differs newL newR
          a split demand (mono hCut) (mono (caseFar l left child.left_parent)) old (.inl (meetL left)) x
      · have ne : j ≠ i := fun e => child.split_below_terminal.ne
          ((congrArg T.level (e.symm.trans right)).trans (T.ends r))
        rw [ite_eq_right ne]
        exact scalarOccupiedForkTree_three_far_eval D clock flow hN Q hQ G.tree L R F differs newL newR
          a split demand (mono hCut) (mono (caseFar r right child.right_parent)) old (.inr (meetR right)) x

end Reads

end SKUpper.Route.SingleSeparatePlacement
