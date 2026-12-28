module
public import SKUpper.Route.TaggedSingleChildPlacement
public import SKUpper.Route.TaggedTiedFourChildRankLaw
import all SKUpper.Route.TaggedSingleChildPlacement
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedTiedFourChildRankLaw

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem singleForkOriginalArm_rankMeasure {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i : Fin 2)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level)) :
    let T := A.val.base.skeleton
    let t := T.terminal i
    (addressRankMeasure D T).restrict {a | (choiceAddress D T a).1 = t} =
      ((freeRanks D.s).restrict {w | p < freeQuantile D w ∧ freeQuantile D w < 1}).map
        (fun w => (.inr (t,w) : AddressChoice A.val.base.vertices)) := by
  intro T t
  let s := singleTaggedVertex A
  have level : T.level s = p := singleTaggedVertex_level A
  have ht : T.level t = 1 := T.ends i
  have roster : taggedVertexChildren T s = {T.terminal 0,T.terminal 1} :=
    (singleTaggedVertex_children A hp).2
  have hinj : Function.Injective T.terminal := by
    have h := (singleTaggedVertex_children A hp).1
    intro l r e
    fin_cases l <;> fin_cases r <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
  have parent : T.parent t = s := by
    have h : t ∈ taggedVertexChildren T s := by
      rw [roster]
      have choices : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases choices i with e | e
      · exact Finset.mem_insert.mpr (Or.inl (congrArg T.terminal e))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg T.terminal e)))
    exact (Finset.mem_filter.mp h).2.2
  have hChild : (Finset.univ.filter fun j : Fin (A.val.base.vertices+1) => j ≠ 0 ∧ T.parent j = t)
      = ∅ := by
    apply Finset.filter_false_of_mem
    intro j _ hj
    have h := (T.parentEarlier j hj.1).2
    rw [hj.2,ht] at h
    exact h.not_ge (T.level j).property.2
  have hEnd : (Finset.univ.filter fun l : Fin 2 => T.terminal l = t) = {i} := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun e => hinj e,congrArg T.terminal⟩
  have degree : outgoingCount T t = 1 := by
    unfold outgoingCount
    rw [hChild,hEnd] <;> rfl
  have hSet : {a : AddressChoice A.val.base.vertices | (choiceAddress D T a).1 = t} =
      tiedFourChildRankCone D T t := by
    ext a
    exact (singleTaggedTerminal_ancestry_iff A i (choiceAddress D T a).1).symm
  have indices : Finset.univ.filter (onAncestry T t) = {t} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact singleTaggedTerminal_ancestry_iff A i j
  have hLegal : Set.EqOn (fun w : ℝ => legalAddress T (t,freeQuantile D w))
      (fun w : ℝ => p < freeQuantile D w ∧ freeQuantile D w < 1)
      {w | freeQuantile D w ≠ (1 : Level)} := by
    intro w hw
    change (freeQuantile D w = T.level t ∨
      freeQuantile D w ∈ Ioo (T.level (T.parent t)) (T.level t)) = _
    rw [parent,level,ht]
    exact propext (or_iff_right hw)
  have hRestrict : (freeRanks D.s).restrict {w | legalAddress T (t,freeQuantile D w)} =
      (freeRanks D.s).restrict {w | p < freeQuantile D w ∧ freeQuantile D w < 1} :=
    Measure.restrict_congr_set (hatom.mono fun _ hw => hLegal hw)
  rw [hSet,tiedFour_childRankCone_eq_sum,indices,Finset.sum_singleton]
  unfold tiedFourChildRankContribution
  rw [degree,hRestrict]
  simp

theorem singleForkOriginalArm_integral {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i : Fin 2)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level))
    (F : Level → ℝ) (hF : Measurable F) :
    let T := A.val.base.skeleton
    let t := T.terminal i
    (∫ b, if (choiceAddress D T b).1 = t then F (choiceAddress D T b).2 else 0
      ∂addressRankMeasure D T) = ∫ z in Ioi p, F z ∂freeMeasure D := by
  intro T t
  let O : Set (AddressChoice A.val.base.vertices) := {b | (choiceAddress D T b).1 = t}
  let q := freeQuantile D
  have hO : MeasurableSet O := (measurable_choiceAddress D T).fst (measurableSet_singleton _)
  let test (b : AddressChoice A.val.base.vertices) := F (choiceAddress D T b).2
  have hm : Measurable test := hF.comp (measurable_choiceAddress D T).snd
  let embed (w : ℝ) : AddressChoice A.val.base.vertices := .inr (t,w)
  have he : Measurable embed := measurable_inr.comp (measurable_const.prodMk measurable_id)
  let S := {w | p < q w ∧ q w < 1}
  let Ω := q ⁻¹' Ioi p
  let ν := freeRanks D.s
  have hν : ν.restrict S = ν.restrict Ω := by
    apply Measure.restrict_congr_set
    filter_upwards [hatom] with w hw
    have h1 : q w < (1 : Level) :=
      lt_of_le_of_ne (show q w ≤ (1 : Level) from (q w).property.2) hw
    exact propext ⟨fun h => h.1,fun h => ⟨h,h1⟩⟩
  have hq : Measurable q := parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : ν.map q = freeMeasure D := parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hR : (ν.restrict Ω).map q = (freeMeasure D).restrict (Ioi p) := by
    rw [← Measure.restrict_map hq measurableSet_Ioi,hmap]
  have mask : (fun b => if (choiceAddress D T b).1 = t then F (choiceAddress D T b).2 else 0) =
      O.indicator test := by
    funext b
    change (if (choiceAddress D T b).1 = t then test b else 0) = O.indicator test b
    by_cases h : (choiceAddress D T b).1 = t
    · rw [ite_eq_left h,indicator_of_mem (show b ∈ O from h)]
    · rw [ite_eq_right h,indicator_of_notMem (show b ∉ O from h)]
  rw [mask,integral_indicator hO]
  change (∫ b, test b ∂(addressRankMeasure D T).restrict O) = _
  have hArm : (addressRankMeasure D T).restrict O = (ν.restrict S).map embed :=
    singleForkOriginalArm_rankMeasure A hp i hatom
  rw [hArm, integral_map he.aemeasurable hm.aestronglyMeasurable,hν]
  change (∫ w, F (q w) ∂ν.restrict Ω) = _
  rw [← integral_map hq.aemeasurable hF.aestronglyMeasurable,hR]

end SKUpper.Route
