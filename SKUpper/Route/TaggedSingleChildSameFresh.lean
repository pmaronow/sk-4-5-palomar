module
public import SKUpper.Route.TaggedSingleChildSameRoster
public import SKUpper.Route.TaggedMixedChildSeparate
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildSeparate
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route
open Marked
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private keptPairMeet from SKUpper.Assemblies.III.TaggedEarlierV3
open private OriginalNamesAt.keep from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private freshExit_old_pairMeet nativeMeet_comm addressMeet_comm
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
open private legal_choice_addr children through_child meet_vertex atVertex through child_unique
  tag_fresh tagValue tagProduct tagVertices markedAt originalMark cutProduct_iff addressSplit terminalAddr
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem singleSameSecondOldFresh_atTag_of_placement {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (e : Fin 4 ≃ Fin U.arity)
      (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ i, onAncestry T (own i).1 (T.terminal i)) →
      ∀ b : AddressChoice U.after.vertices, legalChoice D T b →
        (choiceAddress D T b = (t,p) ∨ onAncestry T (own (e 1)).1 (choiceAddress D T b).1) →
        let r := addressMeet T (T.terminal (e 1),1) (choiceAddress D T b)
        let X := A.val.summand u (.oldFresh (e 0) b)
        let A₀ := varianceMap D p
        let R := responseScalarRow D
        atOriginalTag X.history X.second p ∧
        scalarPairMoment D X 0 1 {0,1,2} =
          ∫ g, ∫ x, taggedScalarTerminalMean R g A₀ x ^ 2 *
            taggedScalarPairFrom R g A₀ (varianceMap D r) x ∂edgeEndpoint R g 0 A₀ 0 ∂rowRoot R := by
  intro u U T t e own hAnc b hb hB r X A₀ R
  let E := A.val.second u
  let v : A.val.SecondChoice u := .oldFresh (e 0) b
  let V := v.apply E
  let G := X.history.original
  let α := choiceAddress D T b
  have hLegal : legalAddress T α := legal_choice_addr hb
  have hTerm (l : Fin U.arity) : legalAddress T (T.terminal l,1) := Or.inl (T.ends l).symm
  have hp1 : p < (1 : Level) := hp.2
  have hFork := singleSameFirst_contact A hp1
  have ht : T.level t = p := hFork.level
  have hOwn (l : Fin U.arity) : (own l).1 ∈ children T t := (own l).2
  have hInj : Function.Injective (fun i : Fin 4 => (own (e i)).1) :=
    fun _ _ eh => e.injective (own.injective (Subtype.ext eh))
  have hAt : atVertex T t = (t,p) := Prod.ext rfl ht
  let old := terminalAddr U.after (e 0)
  have hOldLegal : legalAddress T old := Or.inl rfl
  have hOldAnc : onAncestry T (own (e 0)).1 old.1 := hAnc (e 0)
  have htα : through T t α := hB.elim (fun h => by
    have hRefl : through T t (atVertex T t) := ⟨Subdivision.ancestry_refl T t,le_rfl⟩
    have he : atVertex T t = α := hAt.trans h.symm
    exact he ▸ hRefl) (fun h => (through_child T hLegal (hOwn (e 1)) h).1)
  have hNoShared : ¬∃ j ∈ children T t, onAncestry T j old.1 ∧ onAncestry T j α.1 := by
    rintro ⟨j,hj,hj₁,hj₂⟩
    rcases hB with eB | hbChild
    · have eB' : α.2 = p := congrArg Prod.snd eB
      exact (lt_irrefl p) (by simpa only [ht,eB'] using (through_child T hLegal hj hj₂).2)
    · exact Fin.zero_ne_one (hInj ((child_unique T (hOwn (e 0)) hj hOldAnc hj₁).trans
        (child_unique T hj (hOwn (e 1)) hj₂ hbChild)))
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
    have h := tag_fresh (A.val.secondGeometry u) hp (e 0) hb
    change tagValue p V = tagProduct U.after p old α at h
    rw [tagProduct,names,Finset.sum_singleton,cutProduct_iff T hOldLegal hLegal,
      ite_eq_left (show addressSplit T t old α from
        ⟨(through_child T hOldLegal (hOwn (e 0)) hOldAnc).1,htα,hNoShared⟩)] at h
    by_contra hn
    change ¬atOriginalTag V.after (V.first,V.second) p at hn
    unfold tagValue at h
    rw [ite_eq_right hn] at h
    exact zero_ne_one h
  have htTerm (l : Fin U.arity) : through T t (T.terminal l,1) :=
    ⟨hFork.descends l,(T.level t).property.2⟩
  have hAtTerm (l : Fin U.arity) (hAlpha : α = (t,p)) :
      addressMeet T (T.terminal l,1) α = p := by
    have h := (meet_vertex T t (hTerm l)).2 (htTerm l)
    exact (addressMeet_comm T _ _).trans ((congrArg (fun a => addressMeet T a (T.terminal l,1))
      (hAlpha.trans hAt.symm)).trans (h.trans ht))
  have hle : p ≤ r := by
    rcases hB with eB | hbChild
    · exact (hAtTerm _ eB).ge
    · have low := (meet_gt T t (hTerm (e 1)) hLegal (htTerm (e 1)) htα).2
        ⟨(own (e 1)).1,hOwn (e 1),hAnc (e 1),hbChild⟩
      exact ht.ge.trans low.le
  obtain ⟨i,hLoc,hOld,hFresh,_,_⟩ := (A.val.secondGeometry u).2.1 (e 0) b hb
  let same := sameOriginalTerminal_of_contraction
  have hOo (i j : Fin 4) (hne : i ≠ j) :
      pairMeet G (V.keep.spin (e i),V.keep.spin (e j)) = p :=
    (keptPairMeet V _ _).trans (hFork.meets _ _ (fun eq => hne (e.injective eq)))
  have hF (i : Fin 4) : pairMeet G (V.keep.spin (e i),V.second) = (if i = 1 then r else p) := by
    have h := freshExit_old_pairMeet same V α hLegal _ hLoc V.second hFresh (e i)
    change pairMeet G (V.keep.spin (e i),V.second) = _ at h
    rw [h]
    by_cases hi : i = 1
    · rw [ite_eq_left hi,hi]
    · rw [ite_eq_right hi]
      rcases hB with eB | hbChild
      · exact hAtTerm _ eB
      · exact (crossChildMeet T t _ _ (hOwn (e i)) (hOwn (e 1)) (fun he => hi (hInj he))
          _ _ (hTerm (e i)) hLegal (hAnc (e i)) hbChild).trans ht
  have hF' (i : Fin 4) : pairMeet G (V.second,V.keep.spin (e i)) = (if i = 1 then r else p) :=
    (nativeMeet_comm same V.after _ _).trans (hF i)
  have hd (i : Fin V.arity) : pairMeet G (i,i) = 1 := by
    unfold pairMeet meetLevel
    rw [observationCommonLevel_self,G.schedule.2.1]
  let l : Fin 4 → Fin V.arity := ![V.keep.spin (e 2),V.keep.spin (e 3),V.keep.spin (e 1),V.second]
  have hl : Function.Injective l := by
    intro a b eq
    let old (n : Fin 4) := V.keep.spin (e n)
    have noFresh (n : Fin 4) : old n ≠ V.second := hFresh.1 (e n)
    have oldInj : Function.Injective old := V.keep.spin_injective.comp e.injective
    fin_cases a <;> fin_cases b <;> first | rfl | (
      first
      | exact (noFresh _ eq).elim
      | exact (noFresh _ eq.symm).elim
      | have impossible := congrArg Fin.val (oldInj eq)
        norm_num at impossible)
  let pick : Fin 4 ↪ Fin X.arity := ⟨l,hl⟩
  have hmeet (i j : Fin 4) : pairMeet G (pick i,pick j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then p else if 2 ≤ i ∧ 2 ≤ j then r else p := by
    fin_cases i <;> fin_cases j <;> simp [pick,l,hd,hF,hF',hOo]
  have hRead : scalarPairMoment D X 0 1 {0,1,2} =
      taggedScalarSpinMoment D G (fun σ =>
        (Paper.spinSign (σ (pick 0) 0) * Paper.spinSign (σ (pick 2) 0)) *
          (Paper.spinSign (σ (pick 1) 0) * Paper.spinSign (σ (pick 3) 0))) := by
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
    have hV : X.second.1 = V.keep.spin (e 0) := hOld
    change (f (e₀ 0) * f (e₀ 1)) * ((f (e₀ 2) * f (e₀ 3)) * (sig X.second.1 * sig V.second)) =
      (f (e 2) * f (e 1)) * (f (e 3) * sig V.second)
    have hprod (v : Fin 4 ≃ Fin U.arity) : (f (v 0) * f (v 1)) * (f (v 2) * f (v 3)) = ∏ i, f i := by
      rw [← Fintype.prod_equiv v (f ∘ v) f (fun _ => rfl)]
      simp [Fin.prod_univ_succ,Function.comp_apply,mul_assoc]
    have eq := (hprod e₀).trans (hprod e).symm
    have hBool (b : Bool) : Paper.spinSign b * Paper.spinSign b = 1 := by
      cases b <;> norm_num [Paper.spinSign]
    have hSquare : f (e 0) * f (e 0) = 1 := hBool _
    rw [hV]
    change (f (e₀ 0) * f (e₀ 1)) * ((f (e₀ 2) * f (e₀ 3)) * (f (e 0) * sig V.second)) = _
    calc
      _ = ((f (e₀ 0) * f (e₀ 1)) * (f (e₀ 2) * f (e₀ 3))) * (f (e 0) * sig V.second) := by ring
      _ = (f (e 0) * f (e 0)) * ((f (e 2) * f (e 1)) * (f (e 3) * sig V.second)) := by rw [eq]; ring
      _ = _ := by rw [hSquare,one_mul]
  refine ⟨htag,?_⟩
  rw [hRead,taggedCrossedFourSpin_of_meets D hρ G pick (le_rfl : p ≤ p) hle hmeet]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
  change taggedScalarPairFrom R g A₀ A₀ x * taggedScalarPairFrom R g A₀ (varianceMap D r) x = _
  rw [taggedScalarPairFrom_tied]

end SKUpper.Route
