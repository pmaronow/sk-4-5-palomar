module
public import SKUpper.Assemblies.III.RouteSingleSeparatePlacementRead
public import SKUpper.Assemblies.III.RouteCurrentNonterminalSupport
public import SKUpper.Route.TaggedSingleChildCurrentProduct
import all SKUpper.Assemblies.III.RouteSingleSeparatePlacementRead
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3 SingleSeparatePlacement
open private taggedCutPairs_mem taggedCutPartSet_none from SKUpper.Route.TaggedMixedChildPlacement
open private legalMoveAppendMarks keepOriginalTag atOriginalTag_iff from SKUpper.Assemblies.III.TaggedEarlierV3
open private SingleSeparatePlacement.Endpoint.read_outside
  from SKUpper.Assemblies.III.RouteSingleSeparatePlacementRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem scalarPairMoment_eq_placedBuckets
    {D : Trial} {p : Level} (rows : RowKernelStatement)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (A : singleForkAppendsChoice D p) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c) :
    let u : A.val.FirstChoice := .separate b c
    let U := u.apply A.val.first
    let H := U.after
    let q := U.keep.vertex (singleTaggedVertex A)
    ∀ (v : A.val.SecondChoice u) (_hv : currentMoveLegal (D := D) H v),
    let V := v.apply (A.val.second u)
    let X := A.val.summand u v
    let G := X.history.original
    ∀ (roster : SingleFirstSeparateChildRoster H.skeleton q) (E : Fin 2 → Endpoint D H V)
      (s : Fin 2 → Option (Fin (H.vertices+1))),
    X.second = ((E 0).label,(E 1).label) →
    (atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p) →
    H.skeleton.level q = p → p < 1 →
    (s 0,s 1) ∈ taggedCutPairs H.skeleton q →
    (∀ r, taggedInCutPart H.skeleton q (s r) (E r).address) →
    scalarPairMoment D X 0 1 {0,1,2} =
      scalarColumnTransition D 0 (varianceMap D p) (fun x =>
        ∏ h : Fin (H.vertices+1) ⊕ Fin 2, evalLabels D G p x
          ((occurrenceLabels E).filter fun l => decide (occurrenceKey roster E s l = h))) 0 := by
  intro u U H q v hv V X G R E s names tags level hp₁ hp atPart
  have pair : pairMeet G ((E 0).label,(E 1).label) = H.skeleton.level q := by
    rw [← names,level]
    exact ((atOriginalTag_iff X.history X.second.1 X.second.2 p).mp tags.2).1
  have keys := roleKey_eq_iff_strict q R E s hp atPart pair (level.trans_lt hp₁)
  let key : SpinAddress G.tree → Fin (H.vertices+1) ⊕ Fin 2 :=
    fun z => occurrenceKey R E s (G.labels.symm z)
  let L := List.ofFn (fun a => G.labels (tiedFourOccurrenceRole X 0 1 a))
  have firstFour : ([V.keep.spin (U.keep.spin 0),V.keep.spin (U.keep.spin 1),
        V.keep.spin U.first,V.keep.spin U.second] : List (Fin V.arity)).Perm
      (List.ofFn V.keep.spin) := by
    have h := (firstFour_perm A.val.firstGeometry b c hb hc).map V.keep.spin
    simpa only [U,u,WithinMove.apply,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def] using h
  have hL : L.Perm ((occurrenceLabels E).map G.labels) := by
    have ls : L = [G.labels (X.original 0),G.labels (X.original 1),G.labels X.first.1,
        G.labels X.first.2,G.labels X.second.1,G.labels X.second.2] := by
      simp [L,List.ofFn_succ,tiedFourOccurrenceRole]
    rw [ls,congrArg Prod.fst names,congrArg Prod.snd names]
    exact ((firstFour.append_right [(E 0).label,(E 1).label]).map G.labels)
  have hAll := singleForkCurrent_occurrenceMeet_ge A u v (show currentMoveLegal A.val.base u from ⟨hb,hc⟩) hv tags
  have lower (z : SpinAddress G.tree) (hz : z ∈ L) (w : SpinAddress G.tree) (hw : w ∈ L) :
      p ≤ meetLevel G.level z w :=
    hAll z ((tiedFour_occurrences_perm_roles X 0 1).mem_iff.mpr hz)
      w ((tiedFour_occurrences_perm_roles X 0 1).mem_iff.mpr hw)
  have keyRole (r : Role U.arity) : key (G.labels (roleLabel E r)) = roleKey R s r := by
    change occurrenceKey R E s (G.labels.symm (G.labels (roleLabel E r))) = _
    rw [G.labels.symm_apply_apply]
    exact occurrenceKey_role R E s keys (level.trans_lt hp₁) r
  have groups (a : SpinAddress G.tree) (ha : a ∈ L) (b : SpinAddress G.tree) (hb : b ∈ L) :
      key a = key b ↔ p < meetLevel G.level a b := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (hL.mem_iff.mp ha)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (hL.mem_iff.mp hb)
    obtain ⟨i,rfl⟩ := (mem_occurrenceLabels E l).mp hl
    obtain ⟨j,rfl⟩ := (mem_occurrenceLabels E r).mp hr
    rw [keyRole,keyRole]
    exact (keys i j).trans ⟨fun h => level.symm.trans_lt h,fun h => level.trans_lt h⟩
  refine (scalarPairMoment_eq_keyProduct rows clock X 0 1 p key lower groups).trans ?_
  apply congrArg (fun f => scalarColumnTransition D 0 (varianceMap D p) f 0)
  funext x
  apply Finset.prod_congr rfl
  intro h _
  unfold evalLabels
  have lp := hL.filter (fun z => decide (key z = h))
  have comp : (fun z => decide (key z = h)) ∘ G.labels =
      fun l => decide (occurrenceKey R E s l = h) := by
    funext l
    simp [key]
  rw [List.filter_map,comp] at lp
  let test (z : SpinAddress G.tree) := @decide (key z = h) (Classical.propDecidable _)
  have testEq : test = (fun z => decide (key z = h)) := by
    funext z
    by_cases e : key z = h <;> simp [test,e]
  change (scalarOccupiedForkTree G.tree (L.filter test)).eval D 0
    (varianceMap D ∘ G.level) (varianceMap D p) x = _
  rw [testEq]
  exact congrArg (fun tree => tree.eval D 0 (varianceMap D ∘ G.level) (varianceMap D p) x)
    (scalarOccupiedForkTree_perm G.tree _ _ lp)

theorem singleSeparate_paidScalarChildPlacement
    {D : Trial} {p : Level} (rows : RowKernelStatement)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c)
    (_bt : (choiceAddress D A.val.base.skeleton b).2 < (1 : Level))
    (_ct : (choiceAddress D A.val.base.skeleton c).2 < (1 : Level))
    (paid : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)) :
    let u : A.val.FirstChoice := .separate b c
    let U := u.apply A.val.first
    let H := U.after
    let q := U.keep.vertex (singleTaggedVertex A)
    ∀ (R : SingleFirstSeparateChildRoster H.skeleton q) (v : A.val.SecondChoice u),
    currentMoveLegal (D := D) H v → CurrentRankBelowTerminal (D := D) H v →
    taggedCurrentMoveAtCut (D := D) H q v →
    scalarPairMoment D (A.val.summand u v) 0 1 {0,1,2} =
      scalarColumnTransition D 0 (varianceMap D p) (fun x =>
        singleSeparateCurrentRead (D := D) H q (fun i => (R.C i).value D H.skeleton q i x)
          (scalarColumnGradient D (varianceMap D p) x)
          (fun i => (R.C i).old D H.skeleton q i 0 x) (fun i => (R.C i).rank D H.skeleton q i 0 x) v) 0 := by
  intro u U H q R v hv hBelow pay
  let T := H.skeleton
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  let e (x : ℝ) := fun i => (R.C i).value D T q i x
  let m (x : ℝ) := scalarColumnGradient D (varianceMap D p) x
  let old (x : ℝ) := fun i => (R.C i).old D T q i 0 x
  let rank (x : ℝ) := fun i => (R.C i).rank D T q i 0 x
  let read (x : ℝ) := singleSeparateCurrentRead (D := D) H q (e x) (m x) (old x) (rank x) v
  have hu : currentMoveLegal (D := D) A.val.base u := ⟨hb,hc⟩
  obtain ⟨cut,level⟩ := singleForkCurrent_keepsUniqueCut A u hu
  have p₁ : p < (1 : Level) := hp.2
  have localP : T.level q < (1 : Level) := level.trans_lt p₁
  have moveLegal : TaggedDisconnectedV3.legalWithinMove D H v := by
    cases v <;> first | exact hv | exact (show False from hv).elim
  have tagged₀ : atOriginalTag U.after (U.first,U.second) p :=
    (singleForkFirstLocation_pays_iff A hp b c hb hc).mp paid
  obtain ⟨_,hm,hr⟩ := legalMoveAppendMarks (A.val.secondGeometry u) v hv
  have tagged₁ : atOriginalTag X.history X.first p := (keepOriginalTag V hm hr U.first U.second p).mpr tagged₀
  have tagged₂ : atOriginalTag X.history X.second p := by
    have h := taggedCurrentMoveAtCut_iff (A.val.second u) (A.val.secondGeometry u)
      q cut (level.symm ▸ hp) v moveLegal
    change atOriginalTag X.history X.second (T.level q) ↔ _ at h
    rw [level] at h
    exact h.mpr pay
  have deliver (E : Fin 2 → Endpoint D H V)
      (names : X.second = ((E 0).label,(E 1).label))
      (below : ∀ r, (E r).BelowTerminal)
      (paid : taggedAddressCut T q (E 0).address (E 1).address)
      (price : ∀ x, currentChildBilinear T q (e x) (m x)
        ((E 0).read (old x) (rank x) q) ((E 1).read (old x) (rank x) q) = read x) :
      scalarPairMoment D X 0 1 {0,1,2} = scalarColumnTransition D 0 (varianceMap D p) read 0 := by
    obtain ⟨⟨s₀,s₁⟩,hs,h₀,h₁⟩ := (taggedAddressCut_iff_cutPair T q (E 0).address (E 1).address
      (E 0).legalAddress (E 1).legalAddress).mp paid
    let s : Fin 2 → Option (Fin (H.vertices+1)) := ![s₀,s₁]
    have hs' : (s 0,s 1) ∈ taggedCutPairs T q := hs
    have atPart (r : Fin 2) : taggedInCutPart T q (s r) (E r).address := by
      fin_cases r
      · exact h₀
      · exact h₁
    have pair : pairMeet V.after.original ((E 0).label,(E 1).label) = T.level q := by
      rw [level]
      have h := ((atOriginalTag_iff X.history X.second.1 X.second.2 p).mp tagged₂).1
      rwa [names] at h
    refine (scalarPairMoment_eq_placedBuckets rows clock A b c hb hc v hv R E s names
      ⟨tagged₁,tagged₂⟩ level p₁ hs' atPart).trans ?_
    apply congrArg (fun f => scalarColumnTransition D 0 (varianceMap D p) f 0)
    funext x
    have fact := occurrenceProduct_eq_bilinear clock flow hN q R E s hs' atPart below pair localP x
    rw [level] at fact
    exact fact.trans (price x)
  change _ = scalarColumnTransition D 0 (varianceMap D p) read 0
  cases v with
  | oldPair l r ne =>
    obtain ⟨hl,hr,_,_⟩ := (A.val.secondGeometry u).1 l r ne
    let E : Fin 2 → Endpoint D H V := ![.old l,.old r]
    exact deliver E (Prod.ext hl hr) (fun r => by fin_cases r <;> trivial) pay (fun _ => rfl)
  | oldFresh l b =>
    obtain ⟨j,loc,hl,exit,_,_⟩ := (A.val.secondGeometry u).2.1 l b hv
    let E : Fin 2 → Endpoint D H V := ![.old l,.fresh b hv j loc V.second exit]
    refine deliver E (Prod.ext hl rfl) ?_ pay (fun _ => rfl)
    intro r
    fin_cases r
    · trivial
    · exact hBelow
  | separate b c =>
    obtain ⟨i,j,hi,hj,ex,ey,_,_,_⟩ := (A.val.secondGeometry u).2.2.1 b c hv.1 hv.2
    let E : Fin 2 → Endpoint D H V := ![.fresh b hv.1 i hi V.first ex,.fresh c hv.2 j hj V.second ey]
    refine deliver E rfl ?_ pay (fun _ => rfl)
    intro r
    fin_cases r
    · exact hBelow.1
    · exact hBelow.2
  | same b =>
    obtain ⟨i,loc,ex,ey,_,_,_⟩ := (A.val.secondGeometry u).2.2.2.1 b hv
    let E : Fin 2 → Endpoint D H V := ![.fresh b hv i loc V.first ex,.fresh b hv i loc V.second ey]
    have h₀ : taggedInCutPart T q none (E 0).address := pay
    have h₁ : taggedInCutPart T q none (E 1).address := pay
    have hp : (none,none) ∈ taggedCutPairs T q :=
      (taggedCutPairs_mem T q _).mpr ⟨taggedCutPartSet_none T q,taggedCutPartSet_none T q,.inl rfl⟩
    have paid : taggedAddressCut T q (E 0).address (E 1).address :=
      (taggedAddressCut_iff_cutPair T q (E 0).address (E 1).address
        (E 0).legalAddress (E 1).legalAddress).mpr ⟨(none,none),hp,h₀,h₁⟩
    refine deliver E rfl (fun r => by fin_cases r <;> exact hBelow) paid ?_
    intro x
    rw [currentChildBilinear_at_cut_pair T q (e x) (m x) _ _
      (E 0).address (E 1).address (none,none) hp h₀ h₁
      (fun a ha na => (E 0).read_outside q R x a ha na)
      (fun a ha na => (E 1).read_outside q R x a ha na)]
    have addr : choiceAddress D T b = (q,T.level q) := pay
    have flag : choiceAddress D U.after.skeleton b = (q,U.after.skeleton.level q) := addr
    simp [E,Endpoint.read,currentRankEnds,currentChildWeight,read,singleSeparateCurrentRead,T,H,flag]
  | branch b w => exact (show False from pay).elim

end SKUpper.Route
