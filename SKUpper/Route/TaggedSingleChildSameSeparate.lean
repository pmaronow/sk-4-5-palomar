module
public import SKUpper.Route.TaggedSingleChildSameRoster
public import SKUpper.Route.TaggedSingleChildSixProduct
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Route.TaggedMixedChildSeparate
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route
open Marked
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private keptPairMeet from SKUpper.Assemblies.III.TaggedEarlierV3
open private OriginalNamesAt.keep from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private freshExit_old_pairMeet freshExit_pairMeet located_meet nativeMeet_comm addressMeet_comm
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
open private legal_choice_addr children through_child meet_gt meet_vertex atVertex through child_unique
  tag_separate tagValue tagProduct tagVertices markedAt originalMark cutProduct_iff addressSplit
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem singleSameSecondSeparate_atTag_of_placements_unordered {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (e : Fin 4 ≃ Fin U.arity)
      (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ i, onAncestry T (own i).1 (T.terminal i)) →
      ∀ (b c : AddressChoice U.after.vertices), legalChoice D T b → legalChoice D T c →
        (choiceAddress D T b = (t,p) ∨ onAncestry T (own (e 0)).1 (choiceAddress D T b).1) →
        (choiceAddress D T c = (t,p) ∨ onAncestry T (own (e 1)).1 (choiceAddress D T c).1) →
        let r := addressMeet T (T.terminal (e 0),1) (choiceAddress D T b)
        let s := addressMeet T (T.terminal (e 1),1) (choiceAddress D T c)
        let A₀ := varianceMap D p
        let R := responseScalarRow D
        let μ := rowFieldEndpointV3 R 0 A₀ ∘ₘ rootEntranceLaw R
        let sign := fun σ : Configuration 1 => Paper.spinSign (σ 0)
        let X := A.val.summand u (.separate b c)
        atOriginalTag X.history X.second p ∧
        scalarPairMoment D X 0 1 {0,1,2} =
          ∫ x : RowEntrance 1, (sourceFutureSquare R x.1 A₀ (varianceMap D r) x.2 sign *
            sourceFutureSquare R x.1 A₀ (varianceMap D s) x.2 sign) *
            (scalarColumnGradient D A₀ (x.2 0)) ^ 2 ∂μ := by
  intro u U T t e own hAnc b c hb hc hB hC r s
  dsimp only
  let E := A.val.second u
  let v : A.val.SecondChoice u := .separate b c
  let V := v.apply E
  let X := A.val.summand u v
  let G := X.history.original
  let α := choiceAddress D T b
  let γ := choiceAddress D T c
  have hrankB : legalAddress T α := legal_choice_addr hb
  have hrankC : legalAddress T γ := legal_choice_addr hc
  have hTerm (l : Fin U.arity) : legalAddress T (T.terminal l,1) := Or.inl (T.ends l).symm
  have hp1 : p < (1 : Level) := hp.2
  have hFork := singleSameFirst_contact A hp1
  have ht : T.level t = p := hFork.level
  have hOwn (l : Fin U.arity) : (own l).1 ∈ children T t := (own l).2
  have hInj : Function.Injective (fun i : Fin 4 => (own (e i)).1) :=
    fun _ _ eh => e.injective (own.injective (Subtype.ext eh))
  have hAt : atVertex T t = (t,p) := Prod.ext rfl ht
  have hCut {a : TreeAddress U.after.vertices} (ha : a = (t,p)) : through T t a := by
    have hRefl : through T t (atVertex T t) := ⟨Subdivision.ancestry_refl T t,le_rfl⟩
    exact (hAt.trans ha.symm) ▸ hRefl
  have htb : through T t α := hB.elim hCut (fun h => (through_child T hrankB (hOwn (e 0)) h).1)
  have htc : through T t γ := hC.elim hCut (fun h => (through_child T hrankC (hOwn (e 1)) h).1)
  have htTerm (l : Fin U.arity) : through T t (T.terminal l,1) :=
    ⟨hFork.descends l,(T.level t).property.2⟩
  have atLeft (a : TreeAddress U.after.vertices) (ha : legalAddress T a) (h : through T t a) :
      addressMeet T (t,p) a = p :=
    (congrArg (fun z => addressMeet T z a) hAt.symm).trans (((meet_vertex T t ha).2 h).trans ht)
  have atRight (a : TreeAddress U.after.vertices) (ha : legalAddress T a) (h : through T t a) :
      addressMeet T a (t,p) = p := (addressMeet_comm T a (t,p)).trans (atLeft a ha h)
  have hStart : p ≤ r := by
    rcases hB with eB | hbChild
    · exact ((congrArg (addressMeet T (T.terminal (e 0),1)) eB).trans
        (atRight _ (hTerm (e 0)) (htTerm (e 0)))).ge
    · have low := (meet_gt T t (hTerm (e 0)) hrankB (htTerm (e 0)) htb).2
        ⟨(own (e 0)).1,hOwn (e 0),hAnc (e 0),hbChild⟩
      exact ht.ge.trans low.le
  have hFinish : p ≤ s := by
    rcases hC with eC | hcChild
    · exact ((congrArg (addressMeet T (T.terminal (e 1),1)) eC).trans
        (atRight _ (hTerm (e 1)) (htTerm (e 1)))).ge
    · have low := (meet_gt T t (hTerm (e 1)) hrankC (htTerm (e 1)) htc).2
        ⟨(own (e 1)).1,hOwn (e 1),hAnc (e 1),hcChild⟩
      exact ht.ge.trans low.le
  have hnShared : ¬∃ j ∈ children T t, onAncestry T j α.1 ∧ onAncestry T j γ.1 := by
    rintro ⟨j,hj,ha,hc'⟩
    rcases hB with eB | hbChild
    · have h := (through_child T hrankB hj ha).2
      have eB' : α.2 = p := congrArg Prod.snd eB
      exact (lt_irrefl p) (by simpa only [ht,eB'] using h)
    · rcases hC with eC | hcChild
      · have h := (through_child T hrankC hj hc').2
        have eC' : γ.2 = p := congrArg Prod.snd eC
        exact (lt_irrefl p) (by simpa only [ht,eC'] using h)
      · exact Fin.zero_ne_one (hInj ((child_unique T (hOwn (e 0)) hj hbChild ha).trans
          (child_unique T hj (hOwn (e 1)) hc' hcChild)))
  have htag : atOriginalTag X.history X.second p := by
    obtain ⟨i,_,_,_,_,_,marks⟩ := A.val.firstGeometry.2.2.2.1 (.inl (singleTaggedVertex A)) trivial
    have named := (singleTaggedVertex_originalNames A).keep U marks (by simp [newChoiceMark])
    have names : tagVertices U.after p = {t} := by
      ext q
      simp only [tagVertices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨_,m,hm,mr⟩
        have h : m.vertex = q := by simpa only [decide_eq_true_eq] using List.find?_some hm
        exact h.symm.trans (named.2 m (List.mem_of_find?_eq_some hm) mr)
      · rintro rfl
        exact ⟨ht,named.1⟩
    have h := tag_separate (A.val.secondGeometry u) hp hb hc
    change tagValue p V = tagProduct U.after p α γ at h
    rw [tagProduct,names,Finset.sum_singleton,cutProduct_iff T hrankB hrankC,
      ite_eq_left (show addressSplit T t α γ from ⟨htb,htc,hnShared⟩)] at h
    by_contra hn
    change ¬atOriginalTag V.after (V.first,V.second) p at hn
    exact zero_ne_one ((ite_eq_right hn).symm.trans h)
  obtain ⟨i,j,hLocB,hLocC,hFirst,hSecond,hDis,_,_⟩ := (A.val.secondGeometry u).2.2.1 b c hb hc
  let same := sameOriginalTerminal_of_contraction
  have hOld (i j : Fin 4) (hne : i ≠ j) :
      pairMeet G (V.keep.spin (e i),V.keep.spin (e j)) = p :=
    (keptPairMeet V _ _).trans (hFork.meets _ _ (fun eq => hne (e.injective eq)))
  have hF (i : Fin 4) : pairMeet G (V.keep.spin (e i),V.first) = (if i = 0 then r else p) := by
    have h := freshExit_old_pairMeet same V α hrankB _ hLocB V.first hFirst (e i)
    change pairMeet G (V.keep.spin (e i),V.first) = _ at h
    rw [h]
    by_cases hi : i = 0
    · rw [ite_eq_left hi,hi]
    · rw [ite_eq_right hi]
      rcases hB with eB | hbChild
      · exact (congrArg (addressMeet T (T.terminal (e i),1)) eB).trans
          (atRight _ (hTerm (e i)) (htTerm (e i)))
      · exact (crossChildMeet T t _ _ (hOwn (e i)) (hOwn (e 0)) (fun he => hi (hInj he))
          _ _ (hTerm (e i)) hrankB (hAnc (e i)) hbChild).trans ht
  have hS (i : Fin 4) : pairMeet G (V.keep.spin (e i),V.second) = (if i = 1 then s else p) := by
    have h := freshExit_old_pairMeet same V γ hrankC _ hLocC V.second hSecond (e i)
    change pairMeet G (V.keep.spin (e i),V.second) = _ at h
    rw [h]
    by_cases hi : i = 1
    · rw [ite_eq_left hi,hi]
    · rw [ite_eq_right hi]
      rcases hC with eC | hcChild
      · exact (congrArg (addressMeet T (T.terminal (e i),1)) eC).trans
          (atRight _ (hTerm (e i)) (htTerm (e i)))
      · exact (crossChildMeet T t _ _ (hOwn (e i)) (hOwn (e 1)) (fun he => hi (hInj he))
          _ _ (hTerm (e i)) hrankC (hAnc (e i)) hcChild).trans ht
  have hFS : pairMeet G (V.first,V.second) = p := by
    refine (freshExit_pairMeet same V _ _ hFirst hSecond hDis).trans
      ((located_meet V α γ hrankB hrankC _ _ hLocB hLocC).trans ?_)
    rcases hB with eB | hbChild
    · exact (congrArg (fun z => addressMeet T z γ) eB).trans (atLeft γ hrankC htc)
    · rcases hC with eC | hcChild
      · exact (congrArg (addressMeet T α) eC).trans (atRight α hrankB htb)
      · exact (crossChildMeet T t _ _ (hOwn (e 0)) (hOwn (e 1))
          (fun h => Fin.zero_ne_one (hInj h)) _ _ hrankB hrankC hbChild hcChild).trans ht
  have hComm (i j : Fin V.arity) : pairMeet G (i,j) = pairMeet G (j,i) :=
    nativeMeet_comm same V.after _ _
  have hF' (i : Fin 4) : pairMeet G (V.first,V.keep.spin (e i)) = (if i = 0 then r else p) :=
    (hComm _ _).trans (hF i)
  have hS' (i : Fin 4) : pairMeet G (V.second,V.keep.spin (e i)) = (if i = 1 then s else p) :=
    (hComm _ _).trans (hS i)
  have hSF : pairMeet G (V.second,V.first) = p := (hComm _ _).trans hFS
  have hd (i : Fin V.arity) : pairMeet G (i,i) = 1 := by
    unfold pairMeet meetLevel
    rw [observationCommonLevel_self,G.schedule.2.1]
  let l : Fin 6 → Fin V.arity := ![V.keep.spin (e 0),V.first,V.keep.spin (e 1),V.second,
    V.keep.spin (e 2),V.keep.spin (e 3)]
  have hl : Function.Injective l := by
    intro a b eq
    let old (n : Fin 4) := V.keep.spin (e n)
    have noF (n : Fin 4) : old n ≠ V.first := hFirst.1 (e n)
    have noS (n : Fin 4) : old n ≠ V.second := hSecond.1 (e n)
    have oldInj : Function.Injective old := V.keep.spin_injective.comp e.injective
    fin_cases a <;> fin_cases b <;> first | rfl | (
      first
      | exact (noF _ eq).elim
      | exact (noF _ eq.symm).elim
      | exact (noS _ eq).elim
      | exact (noS _ eq.symm).elim
      | exact (V.distinct eq).elim
      | exact (V.distinct eq.symm).elim
      | have impossible := congrArg Fin.val (oldInj eq)
        norm_num at impossible)

  let pick : Fin 6 ↪ Fin X.arity := ⟨l,hl⟩
  have hmeet (i j : Fin 6) : pairMeet G (pick i,pick j) = tiedFourRankMeet p r s i j := by
    fin_cases i <;> fin_cases j <;>
      simp [pick,l,tiedFourRankMeet,hd,hF,hF',hS,hS',hFS,hSF,hOld]
  have hRead : scalarPairMoment D X 0 1 {0,1,2} =
      taggedScalarSpinMoment D G (fun σ => taggedSixSignRead (σ ∘ pick)) := by
    unfold scalarPairMoment taggedScalarSpinMoment
    dsimp only
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    dsimp only
    rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),Finset.prod_singleton]
    let sig (j : Fin V.arity) := Paper.spinSign (spinAt (G.labels j) z.2 0)
    let f : Fin U.arity → ℝ := sig ∘ V.keep.spin
    let e₀ : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
    change (f (e₀ 0) * f (e₀ 1)) * ((f (e₀ 2) * f (e₀ 3)) * (sig V.first * sig V.second)) =
      ((f (e 0) * sig V.first) * (f (e 1) * sig V.second)) * (f (e 2) * f (e 3))
    have hprod (v : Fin 4 ≃ Fin U.arity) : (f (v 0) * f (v 1)) * (f (v 2) * f (v 3)) = ∏ i, f i := by
      rw [← Fintype.prod_equiv v (f ∘ v) f (fun _ => rfl)]
      simp [Fin.prod_univ_succ,Function.comp_apply,mul_assoc]
    have eq := (hprod e₀).trans (hprod e).symm
    calc
      _ = ((f (e₀ 0) * f (e₀ 1)) * (f (e₀ 2) * f (e₀ 3))) * (sig V.first * sig V.second) := by ring
      _ = _ := by rw [eq]; ring
  refine ⟨htag,?_⟩
  change scalarPairMoment D X 0 1 {0,1,2} = _
  rw [hRead]
  exact taggedSixSign_trueMeets_unordered clock flow hN hStart hFinish G pick hmeet

theorem singleSameSecondSeparate_atTag_of_placements {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (e : Fin 4 ≃ Fin U.arity)
      (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ i, onAncestry T (own i).1 (T.terminal i)) →
      ∀ (b c : AddressChoice U.after.vertices), legalChoice D T b → legalChoice D T c →
        (choiceAddress D T b = (t,p) ∨ onAncestry T (own (e 0)).1 (choiceAddress D T b).1) →
        (choiceAddress D T c = (t,p) ∨ onAncestry T (own (e 1)).1 (choiceAddress D T c).1) →
        let r := addressMeet T (T.terminal (e 0),1) (choiceAddress D T b)
        let s := addressMeet T (T.terminal (e 1),1) (choiceAddress D T c)
        r ≤ s → let A₀ := varianceMap D p
        let R := responseScalarRow D
        let μ := rowFieldEndpointV3 R 0 A₀ ∘ₘ rootEntranceLaw R
        let sign := fun σ : Configuration 1 => Paper.spinSign (σ 0)
        let X := A.val.summand u (.separate b c)
        atOriginalTag X.history X.second p ∧
        scalarPairMoment D X 0 1 {0,1,2} =
          ∫ x : RowEntrance 1, (sourceFutureSquare R x.1 A₀ (varianceMap D r) x.2 sign *
            sourceFutureSquare R x.1 A₀ (varianceMap D s) x.2 sign) *
            (scalarColumnGradient D A₀ (x.2 0)) ^ 2 ∂μ := by
  intro u U T t e own hAnc b c hb hc hB hC r s _
  exact singleSameSecondSeparate_atTag_of_placements_unordered A hp clock flow hN e own hAnc
    b c hb hc hB hC

theorem singleSameSecondSeparate_product {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (e : Fin 4 ≃ Fin U.arity)
      (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ i, onAncestry T (own i).1 (T.terminal i)) →
      ∀ (b c : AddressChoice U.after.vertices), legalChoice D T b → legalChoice D T c →
        onAncestry T (own (e 0)).1 (choiceAddress D T b).1 →
        onAncestry T (own (e 1)).1 (choiceAddress D T c).1 →
        let r := addressMeet T (T.terminal (e 0),1) (choiceAddress D T b)
        let s := addressMeet T (T.terminal (e 1),1) (choiceAddress D T c)
        r ≤ s → let A₀ := varianceMap D p
        let R := responseScalarRow D
        let μ := rowFieldEndpointV3 R 0 A₀ ∘ₘ rootEntranceLaw R
        let sign := fun σ : Configuration 1 => Paper.spinSign (σ 0)
        scalarPairMoment D (A.val.summand u (.separate b c)) 0 1 {0,1,2} =
          ∫ x : RowEntrance 1, (sourceFutureSquare R x.1 A₀ (varianceMap D r) x.2 sign *
            sourceFutureSquare R x.1 A₀ (varianceMap D s) x.2 sign) *
            (scalarColumnGradient D A₀ (x.2 0)) ^ 2 ∂μ := by
  intro u U T t e own hAnc b c hb hc hB hC r s hOrder
  exact (singleSameSecondSeparate_atTag_of_placements A hp clock flow hN e own hAnc
    b c hb hc (Or.inr hB) (Or.inr hC) hOrder).2

end SKUpper.Route
