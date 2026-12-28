module
public import SKUpper.Route.TaggedTiedFourOccupiedChildren
public import SKUpper.Route.TaggedTiedFourFirstGates
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterContacts
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem tiedFour_retainedOccurrences_meet_ge {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : currentMoveLegal (D := D) A.val.base u)
    (hv : currentMoveLegal (D := D) (u.apply A.val.first).after v)
    (hTags : let X := A.val.summand u v
      atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p) :
    let X := A.val.summand u v
    let G := X.history.original
    let L := reservedScalarPairOccurrences X a b {0,1,2}
    ∀ i ∈ L, ∀ j ∈ L, p ≤ meetLevel G.level i j := by
  intro X G L
  let H := A.val.base
  let o := (H.contraction.point [.advance]).1
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let q := V.keep.vertex (U.keep.vertex o)
  obtain ⟨i,hi,_,named⟩ := tiedOriginalNamesAt A
  have eq : o = i := congrArg Prod.fst hi
  have hBase : OriginalNamesAt H o := eq.symm ▸ named
  obtain ⟨_,hU,hUrank⟩ := legalMoveAppendMarks A.val.firstGeometry u hu
  obtain ⟨_,hV,hVrank⟩ := legalMoveAppendMarks (A.val.secondGeometry u) v hv
  have hNames : OriginalNamesAt X.history q := (hBase.keep U hU hUrank).keep V hV hVrank
  let T := X.history.skeleton
  let down (l : Fin X.arity) : Prop := onAncestry T q (T.terminal l)
  have original (l : Fin 4) : down (X.original l) := by
    have h := (commonTaggedFork_protected A).descends l
    exact EarlierFirstLaterContacts.oldTerminal_descends V
      (EarlierFirstLaterContacts.oldTerminal_descends U h)
  have tags (l r : Fin X.arity) (h : atOriginalTag X.history (l,r) p) :
      T.level q = p ∧ down l ∧ down r := by
    obtain ⟨hm,hq⟩ := (hNames.tag_iff l r p).1 h
    have g := commonPointGeometry X.history.contraction l r
    have lev : T.level (X.history.testedVertex (l,r)) = pairMeet G (l,r) := g.1
    have hl : onAncestry T (X.history.testedVertex (l,r)) (T.terminal l) := g.2.1
    have hr : onAncestry T (X.history.testedVertex (l,r)) (T.terminal r) := g.2.2.1
    rw [hq,hm] at lev
    rw [hq] at hl hr
    exact ⟨lev,hl,hr⟩
  have first : T.level q = p ∧ down X.first.1 ∧ down X.first.2 :=
    tags _ _ hTags.1
  have second : T.level q = p ∧ down X.second.1 ∧ down X.second.2 :=
    tags _ _ hTags.2
  have slots (i : Fin 3) : down (X.pair a b i).1 ∧ down (X.pair a b i).2 := by
    fin_cases i
    · exact ⟨original a,original b⟩
    · exact first.2
    · exact second.2
  have occurs (z : SpinAddress G.tree) (hz : z ∈ L) :
      ∃ l : Fin X.arity, G.labels l = z ∧ down l := by
    change z ∈ ((({0,1,2} : Finset (Fin 3)).toList.map fun i =>
      let pair := X.pair a b i
      (G.labels pair.1,G.labels pair.2)).flatMap (fun p => [p.1,p.2])) at hz
    obtain ⟨P,hP,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hP
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h
    · exact ⟨(X.pair a b i).1,h.symm,(slots i).1⟩
    · exact ⟨(X.pair a b i).2,h.symm,(slots i).2⟩
  intro s hs t ht
  obtain ⟨l,rfl,hl⟩ := occurs s hs
  obtain ⟨r,rfl,hr⟩ := occurs t ht
  have g := commonPointGeometry X.history.contraction l r
  have h := (g.2.2.2 q hl hr).trans_eq g.1
  rw [first.1] at h
  exact h

theorem tiedFour_rawRead_eq_childContactProduct {D : Trial} {p : Level}
    (rows : RowKernelStatement)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (A : protectedAppendsChoice D p p) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : currentMoveLegal (D := D) A.val.base u)
    (hv : currentMoveLegal (D := D) (u.apply A.val.first).after v)
    (hTags : let X := A.val.summand u v
      atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p)
    (children : List TiedFourChildContacts)
    (hChildren : let X := A.val.summand u v
      let G := X.history.original
      let Q := varianceMap D ∘ G.level
      let T := scalarOccupiedForkTree G.tree (reservedScalarPairOccurrences X 0 1 {0,1,2})
      T.simultaneousFactors (fun j => decide (Q j = varianceMap D p)) =
        children.map TiedFourChildContacts.nativeTree) :
    let G := (A.val.summand u v).history.original
    taggedTieRawRead A u v =
      scalarColumnTransition D 0 (varianceMap D p) (fun x => (children.map fun C =>
        C.read D (varianceMap D ∘ G.level) (varianceMap D p) x).prod) 0 := by
  let X := A.val.summand u v
  change (if atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p then
    scalarPairMoment D X 0 1 {0,1,2} else 0) = _
  rw [ite_eq_left hTags]
  exact tiedFour_nativeMoment_eq_childContactProduct rows clock flow hN X 0 1 {0,1,2} p children
    (tiedFour_retainedOccurrences_meet_ge A 0 1 u v hu hv hTags) hChildren

end SKUpper.Route
