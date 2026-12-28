module
public import SKUpper.Route.TaggedSingleChildPlacement
public import SKUpper.Route.TaggedTiedFourOccupiedDecoding
public import SKUpper.Route.TaggedMixedChildCuts
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterContacts
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedTiedFourThreePerChild
import all SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route
open TaggedEarlierV3
open private commonPointGeometry keptPairMeet legalMoveAppendMarks from SKUpper.Assemblies.III.TaggedEarlierV3
open private OriginalNamesAt.keep OriginalNamesAt.tag_iff from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private kept_level from SKUpper.Assemblies.III.RouteTiedTaggedDegrees

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

theorem singleForkCurrent_keepsUniqueCut {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (u : A.val.FirstChoice) (hu : currentMoveLegal (D := D) A.val.base u) :
    let U := u.apply A.val.first
    let q := U.keep.vertex (singleTaggedVertex A)
    UniqueOriginalCut U.after q ∧ U.after.skeleton.level q = p := by
  intro U q
  obtain ⟨_,hM,hR⟩ := legalMoveAppendMarks A.val.firstGeometry u hu
  have names := (singleTaggedVertex_originalNames A).keep U hM hR
  refine ⟨?_,(kept_level U.keep _).trans (singleTaggedVertex_level A)⟩
  unfold UniqueOriginalCut
  refine ⟨names.1,?_⟩
  rintro c _ ⟨m,hm,hn⟩
  have hv : m.vertex = c := by simpa only [decide_eq_true_eq] using List.find?_some hm
  exact hv.symm.trans (names.2 m (List.mem_of_find?_eq_some hm) hn)

theorem singleForkCurrent_occurrenceMeet_ge {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : currentMoveLegal (D := D) A.val.base u)
    (hv : currentMoveLegal (D := D) (u.apply A.val.first).after v)
    (hTags : let X := A.val.summand u v
      atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p) :
    let X := A.val.summand u v
    let G := X.history.original
    let L := reservedScalarPairOccurrences X 0 1 {0,1,2}
    ∀ i ∈ L, ∀ j ∈ L, p ≤ meetLevel G.level i j := by
  intro X G L
  let H := A.val.base
  let o := singleTaggedVertex A
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let q := V.keep.vertex (U.keep.vertex o)
  obtain ⟨_,hU,hUr⟩ := legalMoveAppendMarks A.val.firstGeometry u hu
  obtain ⟨_,hV,hVr⟩ := legalMoveAppendMarks (A.val.secondGeometry u) v hv
  have named := ((singleTaggedVertex_originalNames A).keep U hU hUr).keep V hV hVr
  let T := X.history.skeleton
  let down (l : Fin X.arity) : Prop := onAncestry T q (T.terminal l)
  have original (l : Fin 2) : down (X.original l) := by
    obtain ⟨_,ha,hb,_⟩ := commonPointGeometry H.contraction (0 : Fin 2) 1
    have h : onAncestry H.skeleton o (H.skeleton.terminal l) := by
      fin_cases l <;> assumption
    exact EarlierFirstLaterContacts.oldTerminal_descends V
      (EarlierFirstLaterContacts.oldTerminal_descends U h)
  have tags (l r : Fin X.arity) (h : atOriginalTag X.history (l,r) p) :
      T.level q = p ∧ down l ∧ down r := by
    obtain ⟨hm,hq⟩ := (named.tag_iff l r p).1 h
    have g := commonPointGeometry X.history.contraction l r
    have lev : T.level (X.history.testedVertex (l,r)) = pairMeet G (l,r) := g.1
    have hl : onAncestry T (X.history.testedVertex (l,r)) (T.terminal l) := g.2.1
    have hr : onAncestry T (X.history.testedVertex (l,r)) (T.terminal r) := g.2.2.1
    have owner : X.history.testedVertex (l,r) = q := hq
    have meet : pairMeet G (l,r) = p := hm
    rw [owner,meet] at lev
    rw [owner] at hl hr
    exact ⟨lev,hl,hr⟩
  have first := tags _ _ hTags.1
  have second := tags _ _ hTags.2
  have slots (i : Fin 3) : down (X.pair 0 1 i).1 ∧ down (X.pair 0 1 i).2 := by
    fin_cases i
    · exact ⟨original 0,original 1⟩
    · exact first.2
    · exact second.2
  have occurs (z : SpinAddress G.tree) (hz : z ∈ L) :
      ∃ l : Fin X.arity, G.labels l = z ∧ down l := by
    change z ∈ ((({0,1,2} : Finset (Fin 3)).toList.map fun i =>
      let pair := X.pair 0 1 i
      (G.labels pair.1,G.labels pair.2)).flatMap (fun p => [p.1,p.2])) at hz
    obtain ⟨P,hP,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h
    · exact ⟨(X.pair 0 1 i).1,h.symm,(slots i).1⟩
    · exact ⟨(X.pair 0 1 i).2,h.symm,(slots i).2⟩
  intro s hs t ht
  obtain ⟨l,rfl,hl⟩ := occurs s hs
  obtain ⟨r,rfl,hr⟩ := occurs t ht
  have g := commonPointGeometry X.history.contraction l r
  exact first.1.symm.trans_le ((g.2.2.2 q hl hr).trans_eq g.1)

theorem singleForkCurrent_has_childContacts {D : Trial} {p : Level}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (A : singleForkAppendsChoice D p) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : currentMoveLegal (D := D) A.val.base u)
    (hv : currentMoveLegal (D := D) (u.apply A.val.first).after v)
    (hTags : let X := A.val.summand u v
      atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p) :
    let X := A.val.summand u v
    let G := X.history.original
    let Q := varianceMap D ∘ G.level
    let T := scalarOccupiedForkTree G.tree (reservedScalarPairOccurrences X 0 1 {0,1,2})
    ∃ children : List TiedFourChildContacts,
      T.simultaneousFactors (fun j => decide (Q j = varianceMap D p)) =
        children.map TiedFourChildContacts.nativeTree ∧
      scalarPairMoment D X 0 1 {0,1,2} =
        scalarColumnTransition D 0 (varianceMap D p) (fun x => (children.map fun C =>
          C.read D Q (varianceMap D p) x).prod) 0 := by
  intro X G Q T
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let L := reservedScalarPairOccurrences X 0 1 {0,1,2}
  have hOld : pairMeet A.val.base.original (0,1) = p := by rw [A.property.1.2]; rfl
  have kept : pairMeet G (X.original 0,X.original 1) = p :=
    (keptPairMeet V (U.keep.spin 0) (U.keep.spin 1)).trans ((keptPairMeet U 0 1).trans hOld)
  have hPair (i : Fin 3) : pairMeet G (X.pair 0 1 i) = p := by
    fin_cases i
    · exact kept
    · exact ((atOriginalTag_iff X.history X.first.1 X.first.2 p).mp hTags.1).1
    · exact ((atOriginalTag_iff X.history X.second.1 X.second.2 p).mp hTags.2).1
  have bottom := singleForkCurrent_occurrenceMeet_ge A u v hu hv hTags
  have pack := tiedFour_three_selectedPairs_pack X 0 1 p hPair
  have mono := clock.1.2.2.2.2.1
  have sizes (F : ScalarOccupiedForkTree)
      (hF : F ∈ T.simultaneousFactors (fun j => decide (Q j = varianceMap D p))) : F.terminalBlocks ≤ 3 := by
    apply tiedFour_frontier_blocks_of_closeSet Q (mono.monotone.comp_antitone G.schedule.1)
      (varianceMap D p) G.tree L ?_ ?_ F hF
    · intro i hi j hj
      exact mono.monotone (bottom i hi j hj)
    · intro T hT hMeet
      exact pack T hT (fun i hi j hj => mono.lt_iff_lt.mp (hMeet i hi j hj))
  obtain ⟨children,hChild⟩ := tiedFour_occupiedFrontier_shapes_of_blocks_le_three T
    (scalarOccupiedForkTree_fullyOccupied G.tree L) (fun j => decide (Q j = varianceMap D p)) sizes
  exact ⟨children,hChild,tiedFour_nativeMoment_eq_childContactProduct rows clock flow hN X 0 1
    {0,1,2} p children bottom hChild⟩

end SKUpper.Route
