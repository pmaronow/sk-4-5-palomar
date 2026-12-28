module
public import SKUpper.Route.TaggedTiedFourStar
public import SKUpper.Route.TaggedTiedFourAddressGates
public import SKUpper.Route.TaggedTiedFourOldSamePrice
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedFresh
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route

open TaggedEarlierV3
open EarlierFirstLaterRankLaw (laterRanks)
open private laterRanks_eq_sum laterContribution laterFree
  from SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

theorem tiedFour_originalConeRankMeasure {D : Trial} {p : Level}
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) :
    let H := A.val.base
    let T := H.skeleton
    let t := (H.contraction.point [.advance]).1
    (addressRankMeasure D T).restrict (laterRanks D T t) =
      ENNReal.ofReal (3 * cdf D p) • Measure.dirac (.inl t) +
        ∑ i : Fin 4, ((freeRanks D.s).restrict {w | p < freeQuantile D w}).map
          (fun w => .inr (T.terminal i,w)) := by
  intro H T t
  have star : TiedFourOriginalStar H t p (Function.Embedding.refl (Fin 4)) :=
    protectedTie_fourOriginalStar hp A
  have lev : T.level t = p := star.level
  have parents (i : Fin 4) : T.parent (T.terminal i) = t := star.parent i
  obtain ⟨z,_,_,_,hparents,exhaust⟩ :=
    reservedProtectedTied_verticesV8 hp.1 hp.2 H A.property.1 A.property.2.1
  have he : z = t := (hparents 0).symm.trans (parents 0)
  let e : Fin 4 ↪ Fin (H.vertices+1) := ⟨T.terminal,star.distinct⟩
  have anc (i : Fin 4) : onAncestry T t (T.terminal i) := by
    have h := Subdivision.ancestry_parent T (T.terminal i)
    rwa [parents i] at h
  have hroot : ¬ onAncestry T t 0 := by
    intro h
    have ht := ancestry_level_le h
    rw [lev,T.rootLevel] at ht
    exact hp.1.not_ge ht
  have noTag (i : Fin 4) : T.terminal i ≠ t := by
    intro eq
    have h : p = (1 : Level) :=
      lev.symm.trans ((congrArg T.level eq).symm.trans (T.ends i))
    exact hp.2.ne (congrArg Subtype.val h)
  have hOut : t ∉ (Finset.univ : Finset (Fin 4)).map e := by
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    exact fun ⟨i,hi⟩ => noTag i hi
  have roster : Finset.univ.filter (onAncestry T t) = insert t (Finset.univ.map e) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_map]
    constructor
    · intro hi
      rcases exhaust i with eq|eq|⟨l,eq⟩
      · exact (hroot (eq ▸ hi)).elim
      · exact Or.inl (eq.trans he)
      · exact Or.inr ⟨l,eq.symm⟩
    · rintro (rfl|⟨l,rfl⟩)
      · exact Subdivision.ancestry_refl _ _
      · exact anc l
  obtain ⟨u,hpoint,_,hdegree⟩ := protected_tie_degree A hp.1 hp.2
  have degree : outgoingCount T t = 4 := by
    have ht : t = u := congrArg Prod.fst hpoint
    rw [ht]
    exact hdegree
  have tagMass : laterContribution D T t t =
      ENNReal.ofReal (3 * cdf D p) • Measure.dirac (.inl t) := by
    have fiber : laterFree D T t t = {w | freeQuantile D w = p} := by
      ext w
      change T.level t ≤ freeQuantile D w ∧
        (freeQuantile D w = T.level t ∨
          freeQuantile D w ∈ Ioo (T.level (T.parent t)) (T.level t)) ↔ _
      rw [lev]
      constructor
      · rintro ⟨ha,he|ho⟩
        · exact he
        · exact (ho.2.not_ge ha).elim
      · intro h
        exact ⟨h.ge,Or.inl h⟩
    have hz : (freeRanks D.s).restrict {w | freeQuantile D w = p} = 0 := by
      rw [Measure.restrict_eq_zero]
      simpa only [ae_iff,not_ne_iff] using hatom
    rw [laterContribution,degree,lev,fiber,hz,Measure.map_zero,add_zero]
    norm_num
  have leafMass (i : Fin 4) : laterContribution D T t (e i) =
      ((freeRanks D.s).restrict {w | p < freeQuantile D w}).map
        (fun w => .inr (T.terminal i,w)) := by
    let l := T.terminal i
    have noChild : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = l) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hc := (Finset.mem_filter.mp hj).2
      have hStep := (T.parentEarlier j hc.1).2
      rw [hc.2,show T.level l = 1 from T.ends i] at hStep
      exact hStep.not_ge (T.level j).property.2
    have onlySpin : Finset.univ.filter (fun j => T.terminal j = l) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact (show Function.Injective T.terminal from star.distinct).eq_iff
    have degree : outgoingCount T l = 1 := by
      simp only [outgoingCount,noChild,onlySpin,Finset.card_empty,Finset.card_singleton,zero_add]
    have fiber : laterFree D T t l = {w | p < freeQuantile D w} := by
      ext w
      change T.level t ≤ freeQuantile D w ∧
        (freeQuantile D w = T.level l ∨
          freeQuantile D w ∈ Ioo (T.level (T.parent l)) (T.level l)) ↔ _
      rw [lev,show T.parent l = t from parents i,lev,show T.level l = 1 from T.ends i]
      constructor
      · rintro ⟨_,h|h⟩
        · change p < freeQuantile D w
          rw [h]
          exact hp.2
        · exact h.1
      · intro h
        refine ⟨h.le,?_⟩
        rcases lt_or_eq_of_le (show freeQuantile D w ≤ (1 : Level) from
          (freeQuantile D w).property.2) with h'|h'
        · exact Or.inr ⟨h,h'⟩
        · exact Or.inl h'
    change laterContribution D T t l = _
    rw [laterContribution,degree,fiber]
    norm_num
    rfl
  rw [laterRanks_eq_sum D T (by decide : 0 < (4 : ℕ)) t,roster,
    Finset.sum_insert hOut,Finset.sum_map,tagMass]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => leafMass i)

end SKUpper.Route
