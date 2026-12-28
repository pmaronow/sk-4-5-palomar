module
public import SKUpper.Assemblies.III.TaggedEarlierV3
public import SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route

open TaggedDisconnectedV3
open private legalMoveAppendMarks keepOriginalTag dropStrictFuture oldAndCurrentIntegral_congr
  from SKUpper.Assemblies.III.TaggedEarlierV3
open private tagValue tag_branch from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private selectedMoment_second_zero_of_factorization
  from SKUpper.Assemblies.III.TaggedDisconnectedV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem oldPair_cancel_spin {D : Trial} (A : ConnectedAppends D 2)
    (i j : Fin 2) (hne : i ≠ j) (v : A.SecondChoice (.oldPair i j hne)) :
    scalarPairMoment D (A.summand (.oldPair i j hne) v) 0 1 {0,1,2} =
      scalarPairMoment D (A.summand (.oldPair i j hne) v) 0 1 {2} := by
  let X := A.summand (.oldPair i j hne) v
  have hp : X.pair 0 1 0 = (X.original 0,X.original 1) := rfl
  have hf : X.pair 0 1 1 = (X.original i,X.original j) := by
    obtain ⟨hi,hj,_,_⟩ := A.firstGeometry.1 i j hne
    simp only [X,ConnectedSummand.pair,ConnectedAppends.summand,WithinMove.apply,
      Function.comp_apply,hi,hj]
  change scalarPairMoment D X 0 1 {0,1,2} = scalarPairMoment D X 0 1 {2}
  unfold scalarPairMoment
  dsimp only
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton,hp,hf]
  let spin (l : Fin X.arity) := Paper.spinSign (spinAt (X.history.original.labels l) z.2 0)
  let a := spin (X.original 0)
  let b := spin (X.original 1)
  let c := spin (X.pair 0 1 2).1 * spin (X.pair 0 1 2).2
  have hs (l : Fin X.arity) : spin l * spin l = 1 := by
    unfold spin
    cases spinAt (X.history.original.labels l) z.2 0 <;> norm_num [Paper.spinSign]
  have hpair : spin (X.original i) * spin (X.original j) = a * b := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · rfl
    · exact mul_comm _ _
    · exact (hne rfl).elim
  change (a*b) * ((spin (X.original i) * spin (X.original j)) * c) = c
  rw [hpair]
  calc
    _ = (a*a) * (b*b) * c := by ring
    _ = c := by rw [hs (X.original 0),hs (X.original 1),one_mul,one_mul]

theorem taggedSingleFirstOld_zero (singletons : SingletonMomentsV3Statement)
    (mass : TaggedRestrictedMassStatement) {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hs : SectionFive D K tag) {p : Level}
    (hp : p ∈ freeSupport D ∩ physicalInterior) (A : singleForkAppendsChoice D p)
    (i j : Fin 2) (hne : i ≠ j) :
    let u : A.val.FirstChoice := .oldPair i j hne
    let U := u.apply A.val.first
    (if atOriginalTag U.after (U.first,U.second) p then
      TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p u else 0) = 0 := by
  intro u U
  obtain ⟨_,h,_,hsecond⟩ := (singletons D K tag htag hs p hp).1 A
  have hzero := selectedMoment_second_zero_of_factorization A.val 0 1 p p u mass htag hs hp.2 h
    (fun v hv => hsecond u trivial v hv)
  have he (v : A.val.SecondChoice u) :
      selectedMoment A.val 0 1 p p {0,1,2} u v = selectedMoment A.val 0 1 p p {2} u v := by
    unfold selectedMoment
    split_ifs
    · exact oldPair_cancel_spin A.val i j hne v
    · rfl
  have hfull : withinMoveIntegral (D := D) U.after
      (selectedMoment A.val 0 1 p p {0,1,2} u) = 0 := by
    rw [funext he]
    exact hzero
  by_cases ht : atOriginalTag U.after (U.first,U.second) p
  · rw [ite_eq_left ht]
    have hk : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
    have hdrop : withinMoveIntegral (D := D) U.after (selectedMoment A.val 0 1 p p {0,1,2} u) =
        TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after (selectedMoment A.val 0 1 p p {0,1,2} u) := by
      apply dropStrictFuture U.after hk
      intro a ha
      exact Filter.Eventually.of_forall fun w hw hgt => by
        have hv := tag_branch (A.val.secondGeometry u) p ha hw hgt
        let V := (A.val.second u).branch a w
        have hn : ¬atOriginalTag V.after (V.first,V.second) p := by
          intro htagV
          unfold tagValue at hv
          rw [ite_eq_left htagV] at hv
          exact one_ne_zero hv
        have hn' : ¬selectedTags A.val p p u (.branch a w) := fun h => hn h.2
        exact ite_eq_right hn'
    rw [TaggedEarlierV3.restrictedSecondMoment]
    calc
      _ = TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after
          (selectedMoment A.val 0 1 p p {0,1,2} u) := by
        apply oldAndCurrentIntegral_congr U.after hk
        intro v hv
        obtain ⟨extra,hm,hr⟩ := legalMoveAppendMarks (A.val.secondGeometry u) v hv
        have ht' := (keepOriginalTag (v.apply (A.val.second u)) hm hr U.first U.second p).2 ht
        have hfirst : atOriginalTag (A.val.summand u v).history (A.val.summand u v).first p := ht'
        simp only [selectedMoment,selectedTags,hfirst,true_and]
      _ = 0 := hdrop.symm.trans hfull
  · exact ite_eq_right ht

end SKUpper.Route
