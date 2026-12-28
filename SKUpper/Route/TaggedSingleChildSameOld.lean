module
public import SKUpper.Route.TaggedSingleChildDoubleSame
public import SKUpper.Route.TaggedSingleChildPairValue
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Route.TaggedFourSpin
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper.Route

open private commonPointGeometry ancestryLevel_le ancestor_eq_of_level_eq keptPairMeet keepOriginalTag
  from SKUpper.Assemblies.III.TaggedEarlierV3
open private CommonTaggedFork commonTaggedFork_same from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private OriginalNamesAt.keep OriginalNamesAt.tag_iff from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private sectionFive_positive_time from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private taggedClock from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private theorem singleSameFirst_contact {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) :
    let i := singleTaggedVertex A
    let U := A.val.first.same (.inl i)
    CommonTaggedFork U.after (U.keep.vertex i) p := by
  let H := A.val.base
  obtain ⟨_,ha,hb,_⟩ := commonPointGeometry H.contraction 0 1
  have h : CommonTaggedFork H (singleTaggedVertex A) p := by
    refine ⟨singleTaggedVertex_level A, ?_, ?_⟩
    · intro l
      fin_cases l <;> assumption
    · intro l m hne
      change pairMeet A.val.base.original (l,m) = p
      rw [A.property.1.2]
      fin_cases l <;> fin_cases m <;> first | contradiction | rfl
  exact commonTaggedFork_same A.val.firstGeometry h hp

private def singleSameFirstLabels {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    let U := A.val.first.same (.inl (singleTaggedVertex A))
    Fin 4 ≃ Fin U.arity := by
  let t := singleTaggedVertex A
  let U := A.val.first.same (.inl t)
  let read : Fin 4 → Fin U.arity := ![U.keep.spin 0,U.keep.spin 1,U.first,U.second]
  refine Equiv.ofBijective read ⟨?_,?_⟩
  · obtain ⟨_,_,h₁,h₂,_,_,_⟩ := A.val.firstGeometry.2.2.2.1 (.inl t) trivial
    have h01 : U.keep.spin 0 ≠ U.keep.spin 1 := fun e => Fin.zero_ne_one (U.keep.spin_injective e)
    have hn (i : Fin 2) : U.keep.spin i ≠ U.first := h₁.1 i
    have hm (i : Fin 2) : U.keep.spin i ≠ U.second := h₂.1 i
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp [read,h01,Ne.symm h01,hn,hm,Ne.symm (hn 0),Ne.symm (hm 0),Ne.symm (hn 1),Ne.symm (hm 1),
        U.distinct,Ne.symm U.distinct] at e ⊢
  · intro l
    rcases U.exhaustive l with ⟨i,rfl⟩ | rfl | rfl
    · fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

private theorem singleSameFirst_secondOld_tag {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    ∀ (i j : Fin U.arity) (hne : i ≠ j),
      let V := (A.val.second u).oldPair i j hne
      atOriginalTag V.after (V.first,V.second) p := by
  intro u U i j hne V
  let t := singleTaggedVertex A
  have h := singleSameFirst_contact A hp
  obtain ⟨b,_,_,_,_,_,marks⟩ := A.val.firstGeometry.2.2.2.1 (.inl t) trivial
  have named := (singleTaggedVertex_originalNames A).keep U marks (by simp [newChoiceMark])
  obtain ⟨hlev,hi,_,_⟩ := commonPointGeometry U.after.contraction i j
  have hvert : U.after.testedVertex (i,j) = U.keep.vertex t :=
    ancestor_eq_of_level_eq hi (h.descends i) (hlev.trans ((h.meets i j hne).trans h.level.symm))
  have htag : atOriginalTag U.after (i,j) p := (named.tag_iff _ _ _).2 ⟨h.meets i j hne,hvert⟩
  obtain ⟨hi',hj',_,hm⟩ := (A.val.secondGeometry u).1 i j hne
  change V.first = V.keep.spin i at hi'
  change V.second = V.keep.spin j at hj'
  rw [hi',hj']
  exact (keepOriginalTag V hm (by simp) i j p).2 htag

private theorem singleSameFirst_secondOld_value {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) (hρ : 0 < D.ρ)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    ∀ (i j : Fin U.arity) (hne : i ≠ j),
      scalarPairMoment D (A.val.summand u (.oldPair i j hne)) 0 1 {0,1,2} =
        scalarColumnTransition D 0 (varianceMap D p) (fun x => scalarColumnGradient D (varianceMap D p) x ^ 2) 0 := by
  intro u U i j hne
  let v : A.val.SecondChoice u := .oldPair i j hne
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  let e : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
  have hcard : U.arity = 4 := by simpa using (Fintype.card_congr e).symm
  let C := ((Finset.univ : Finset (Fin U.arity)).erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin U.arity)).erase i := by simp [Ne.symm hne]
  have hc : C.card = 2 := by
    simp only [C,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,hcard]
  obtain ⟨r,s,hrs,hC⟩ := Finset.card_eq_two.mp hc
  have hmeet : pairMeet V.after.original (V.keep.spin r,V.keep.spin s) = p :=
    (keptPairMeet V r s).trans ((singleSameFirst_contact A hp).meets r s hrs)
  obtain ⟨hv₁,hv₂,_,_⟩ := (A.val.secondGeometry u).1 i j hne
  have hOld₁ : X.second.1 = V.keep.spin i := hv₁
  have hOld₂ : X.second.2 = V.keep.spin j := hv₂
  have hRaw : scalarPairMoment D X 0 1 {0,1,2} =
      taggedScalarSpinMoment D X.history.original (fun z =>
        Paper.spinSign (z (V.keep.spin r) 0) * Paper.spinSign (z (V.keep.spin s) 0)) := by
    unfold scalarPairMoment taggedScalarSpinMoment
    dsimp only
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    dsimp only
    rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),Finset.prod_singleton]
    let sign : Fin X.arity → ℝ := fun l => Paper.spinSign (spinAt (X.history.original.labels l) z.2 0)
    let f : Fin U.arity → ℝ := sign ∘ V.keep.spin
    change (f (e 0) * f (e 1)) * ((f (e 2) * f (e 3)) *
      (sign X.second.1 * sign X.second.2)) = f r * f s
    rw [hOld₁,hOld₂]
    have hAll : (f (e 0) * f (e 1)) * (f (e 2) * f (e 3)) = ∏ l, f l := by
      rw [← Fintype.prod_equiv e (f ∘ e) f (fun _ => rfl)]
      simp [Fin.prod_univ_succ,Function.comp_apply,mul_assoc]
    have hh : (∏ l, f l) = (f r * f s) * f j * f i := by
      rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i),← Finset.prod_erase_mul _ f hj]
      change (∏ l ∈ C, f l) * f j * f i = _
      rw [hC,Finset.prod_pair hrs]
    have hBool (b : Bool) : Paper.spinSign b * Paper.spinSign b = 1 := by
      cases b <;> norm_num [Paper.spinSign]
    have hSign (l : Fin U.arity) : f l * f l = 1 := hBool _
    change (f (e 0) * f (e 1)) * ((f (e 2) * f (e 3)) * (f i * f j)) = _
    calc
      _ = ((f (e 0) * f (e 1)) * (f (e 2) * f (e 3))) * (f i * f j) := by ring
      _ = (f r * f s) * (f i * f i) * (f j * f j) := by rw [hAll,hh]; ring
      _ = _ := by rw [hSign i,hSign j,mul_one,mul_one]
  change scalarPairMoment D X 0 1 {0,1,2} = _
  rw [hRaw]
  exact scalarPair_trueMeet_eq_transition D hρ flow hN clock _ _ _ (fun eq => hrs (V.keep.spin_injective eq)) p hmeet

theorem singleSameFirst_secondOld_eq_transition {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) (hρ : 0 < D.ρ)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    (∑ i : Fin U.arity, ∑ j : Fin U.arity, if hij : i ≠ j then
      (let X := A.val.summand u (.oldPair i j hij)
       if atOriginalTag X.history X.second p then scalarPairMoment D X 0 1 {0,1,2} else 0) else 0) =
      12 * scalarColumnTransition D 0 (varianceMap D p) (fun x => scalarColumnGradient D (varianceMap D p) x ^ 2) 0 := by
  intro u U
  let x := scalarColumnTransition D 0 (varianceMap D p) (fun y => scalarColumnGradient D (varianceMap D p) y ^ 2) 0
  have hq (i j : Fin U.arity) :
      (if hij : i ≠ j then
        (let X := A.val.summand u (.oldPair i j hij)
         if atOriginalTag X.history X.second p then scalarPairMoment D X 0 1 {0,1,2} else 0) else 0) =
        if i ≠ j then x else 0 := by
    by_cases hij : i ≠ j
    · rw [dite_eq_left hij,ite_eq_left hij]
      dsimp only
      have htag : atOriginalTag (A.val.summand u (.oldPair i j hij)).history
          (A.val.summand u (.oldPair i j hij)).second p := singleSameFirst_secondOld_tag A hp i j hij
      rw [ite_eq_left htag]
      exact singleSameFirst_secondOld_value A hp hρ flow hN clock i j hij
    · simp [hij]
  let e : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
  have hCard : U.arity = 4 := by simpa using (Fintype.card_congr e).symm
  simp_rw [hq]
  have hj (i : Fin U.arity) : (∑ j : Fin U.arity, if i ≠ j then x else 0) = 3*x := by
    rw [← Finset.sum_filter]
    have h : Finset.univ.filter (fun j : Fin U.arity => i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [h,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,hCard]
    rfl
  simp only [hj,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hCard,nsmul_eq_mul]
  change (4 : ℝ) * (3*x) = 12*x
  ring

def SingleTaggedSameFreshUpdatedV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        let a := varianceMap D p
        let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
        let U := u.apply A.val.first
        let ν := addressRankMeasure D U.after.skeleton
        let R := fun v : A.val.SecondChoice u =>
          let X := A.val.summand u v
          if atOriginalTag X.history X.second p then scalarPairMoment D X 0 1 {0,1,2} else 0
        (-2 : ℝ) * (∑ i, ∫ c, R (.oldFresh i c) ∂ν) + (∫ c, ∫ e, R (.separate c e) ∂ν ∂ν) =
          scalarColumnTransition D 0 a (fun x => 12 * deriv (scalarColumnGradient D a) x ^ 2 *
            scalarColumnGradient D a x ^ 2) 0 -
          3 * cdf D p ^ 2 * scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0 -
          12 * scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 2) 0

theorem singleTaggedSameOtherUpdated_of_freshRows
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (fresh : SingleTaggedSameFreshUpdatedV1Statement) : SingleTaggedSameOtherUpdatedV1Statement := by
  intro D K tag htag dom p hp A
  have old := singleSameFirst_secondOld_eq_transition A (show p < (1 : Level) from hp.2.2)
    (sectionFive_positive_time dom) flow dom.2.1 (taggedClock variance htag dom)
  have hr := fresh D K tag htag dom p hp A
  unfold restrictedSecondMomentWithoutSame TaggedEarlierV3.oldAndCurrentIntegral
  dsimp only at old hr ⊢
  rw [old]
  simp only [mul_zero,integral_zero,add_zero]
  linarith only [hr]

end SKUpper.Route
