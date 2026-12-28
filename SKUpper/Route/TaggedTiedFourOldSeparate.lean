module
public import SKUpper.Route.TaggedTiedFourRankedProduct
public import SKUpper.Route.TaggedTiedFourAddressGates
public import SKUpper.Route.TaggedTiedFourOldSamePrice
public import SKUpper.Route.TaggedTiedFourStar
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked TaggedEarlierV3
open EarlierFirstLaterRankLaw (laterRanks)
open private freshExit_old_pairMeet freshExit_pairMeet located_meet
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem tiedFour_oldSpectators_separate_actualRanks {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (w₁ w₂ : ℝ) (hw₁ : w₁ ∈ Ioo 0 (1-D.s)) (hw₂ : w₂ ∈ Ioo 0 (1-D.s))
    (h₁ : p < freeQuantile D w₁) (h₁₂ : freeQuantile D w₁ ≤ freeQuantile D w₂) :
    let u : A.val.FirstChoice := .oldPair 2 3 (by decide)
    let U := u.apply A.val.first
    let a : AddressChoice U.after.vertices := .inr (U.after.skeleton.terminal (U.keep.spin 0),w₁)
    let b : AddressChoice U.after.vertices := .inr (U.after.skeleton.terminal (U.keep.spin 1),w₂)
    let q := varianceMap D p
    taggedTieRawRead A u (.separate a b) =
      scalarColumnTransition D 0 q (fun x =>
        tiedFourPairContinuation D q (varianceMap D (freeQuantile D w₁)) x *
        tiedFourPairContinuation D q (varianceMap D (freeQuantile D w₂)) x *
        scalarColumnGradient D q x ^ 2) 0 := by
  intro u U a b q
  let T := U.after.skeleton
  let t := U.keep.vertex (A.val.base.contraction.point [.advance]).1
  let v : A.val.SecondChoice u := .separate a b
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  let G := X.history.original
  let z₁ := freeQuantile D w₁
  let z₂ := freeQuantile D w₂
  have h₂ : p < z₂ := h₁.trans_le h₁₂
  let originalNames : Fin 4 ↪ Fin U.arity := ⟨U.keep.spin,U.keep.spin_injective⟩
  have star : TiedFourOriginalStar U.after t p originalNames :=
    protectedTie_fourOriginalStar_afterOld hp A 2 3 (by decide)
  have parent (i : Fin 4) : T.parent (T.terminal (U.keep.spin i)) = t := star.parent i
  have lev : T.level t = p := star.level
  have hlegal (i : Fin 4) (z : Level) (hz : p < z) :
      legalAddress T (T.terminal (U.keep.spin i),z) := by
    change z = T.level (T.terminal (U.keep.spin i)) ∨
      z ∈ Ioo (T.level (T.parent (T.terminal (U.keep.spin i)))) (T.level (T.terminal (U.keep.spin i)))
    rw [parent i,lev,T.ends]
    rcases lt_or_eq_of_le (show z ≤ (1 : Level) from z.property.2) with hz'|hz'
    · exact Or.inr ⟨hz,hz'⟩
    · exact Or.inl hz'
  have ha : legalChoice D T a := ⟨hw₁,hlegal 0 z₁ h₁⟩
  have hb : legalChoice D T b := ⟨hw₂,hlegal 1 z₂ h₂⟩
  have ha' : a ∈ laterRanks D T t := by
    refine ⟨?_,?_⟩
    · have ht := Subdivision.ancestry_parent T (T.terminal (U.keep.spin 0))
      rwa [parent 0] at ht
    · change T.level t ≤ z₁
      rw [lev]
      exact h₁.le
  have hb' : b ∈ laterRanks D T t := by
    refine ⟨?_,?_⟩
    · have ht := Subdivision.ancestry_parent T (T.terminal (U.keep.spin 1))
      rwa [parent 1] at ht
    · change T.level t ≤ z₂
      rw [lev]
      exact h₂.le
  obtain ⟨i,j,hLoc₁,hLoc₂,hFresh₁,hFresh₂,hField,_,hMarks⟩ :=
    (A.val.secondGeometry u).2.2.1 a b ha hb
  have hmeet : addressMeet T (choiceAddress D T a) (choiceAddress D T b) = p :=
    star.addressMeet (by decide : (0:Fin 4) ≠ 1) z₁ z₂
  have testOriginal : OriginalNamesAt U.after t := by
    obtain ⟨c,hc,_,named⟩ := tiedOriginalNamesAt A
    change OriginalNamesAt U.after (U.keep.vertex (A.val.base.contraction.point [.advance]).1)
    rw [congrArg Prod.fst hc]
    exact named.keep U (A.val.firstGeometry.1 2 3 (by decide)).2.2.2 (fun _ hm => by simp at hm)
  have hTag₂ : atOriginalTag X.history X.second p :=
    (taggedTiedSeparate_atOriginalTag_iff (A.val.secondGeometry u) testOriginal lev hp.2 a b ha hb).mpr
      ⟨hmeet,ha',hb'⟩
  obtain ⟨M,hM,hRanked⟩ := legalMoveAppendMarks (A.val.secondGeometry u) v ⟨ha,hb⟩
  have hTag₁ : atOriginalTag X.history X.first p :=
    (keepOriginalTag V hM hRanked U.first U.second p).mpr (tiedFirstOld_atOriginalTag A 2 3 (by decide))
  have hfirst : X.first = (X.original 2,X.original 3) :=
    Prod.ext (congrArg V.keep.spin (A.val.firstGeometry.1 2 3 (by decide)).1)
      (congrArg V.keep.spin (A.val.firstGeometry.1 2 3 (by decide)).2.1)
  have oldMeet (i j : Fin 4) (hne : i ≠ j) : pairMeet G (X.original i,X.original j) = p :=
    (keptPairMeet V (U.keep.spin i) (U.keep.spin j)).trans (star.meets i j hne)
  have leftMeet (l : Fin 4) :
      pairMeet G (X.original l,X.second.1) = if l = 0 then z₁ else p := by
    have h := freshExit_old_pairMeet sameOriginalTerminal_of_contraction V
      (choiceAddress D T a) (hlegal 0 z₁ h₁) i hLoc₁ V.first hFresh₁ (U.keep.spin l)
    change pairMeet G (X.original l,X.second.1) =
      addressMeet T (T.terminal (U.keep.spin l),1) (T.terminal (U.keep.spin 0),z₁) at h
    rw [h]
    by_cases hn : l = 0
    · subst l
      simpa [addressMeet] using (show z₁ ≤ (1 : Level) from z₁.property.2)
    · exact (star.addressMeet hn 1 z₁).trans (ite_eq_right hn).symm
  have rightMeet (l : Fin 4) :
      pairMeet G (X.original l,X.second.2) = if l = 1 then z₂ else p := by
    have h := freshExit_old_pairMeet sameOriginalTerminal_of_contraction V
      (choiceAddress D T b) (hlegal 1 z₂ h₂) j hLoc₂ V.second hFresh₂ (U.keep.spin l)
    change pairMeet G (X.original l,X.second.2) =
      addressMeet T (T.terminal (U.keep.spin l),1) (T.terminal (U.keep.spin 1),z₂) at h
    rw [h]
    by_cases hn : l = 1
    · subst l
      simpa [addressMeet] using (show z₂ ≤ (1 : Level) from z₂.property.2)
    · exact (star.addressMeet hn 1 z₂).trans (ite_eq_right hn).symm
  have newMeet : pairMeet G X.second = p :=
    (freshExit_pairMeet sameOriginalTerminal_of_contraction V i j hFresh₁ hFresh₂ hField).trans
      ((located_meet V _ _ (hlegal 0 z₁ h₁) (hlegal 1 z₂ h₂) i j hLoc₁ hLoc₂).trans hmeet)
  let select : Fin 6 → Fin X.arity :=
    ![X.original 0,X.second.1,X.original 1,X.second.2,X.original 2,X.original 3]
  have original_injective : Function.Injective X.original :=
    V.keep.spin_injective.comp U.keep.spin_injective
  have old_ne (l k : Fin 4) (hn : l ≠ k) : X.original l ≠ X.original k := fun eq =>
    hn (original_injective eq)
  have fresh₁ (l : Fin 4) : X.original l ≠ X.second.1 := hFresh₁.1 (U.keep.spin l)
  have fresh₂ (l : Fin 4) : X.original l ≠ X.second.2 := hFresh₂.1 (U.keep.spin l)
  have inj : Function.Injective select := by
    intro x y eq
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact (old_ne _ _ (by decide) eq).elim
      | exact (fresh₁ _ eq).elim
      | exact (fresh₁ _ eq.symm).elim
      | exact (fresh₂ _ eq).elim
      | exact (fresh₂ _ eq.symm).elim
      | exact (V.distinct eq).elim
      | exact (V.distinct eq.symm).elim
  let e : Fin 6 ↪ Fin X.arity := ⟨select,inj⟩
  have diag (i : Fin X.arity) : pairMeet G (i,i) = 1 := by
    simp [pairMeet,meetLevel,observationCommonLevel_self,G.schedule.2.1]
  have comm (i j : Fin X.arity) : pairMeet G (i,j) = pairMeet G (j,i) :=
    meetLevel_commV3 _ _ _ _
  have meets (i j : Fin 6) : pairMeet G (e i,e j) = tiedFourRankMeet p z₁ z₂ i j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact diag _
      | exact oldMeet _ _ (by decide)
      | exact leftMeet _
      | exact rightMeet _
      | exact (comm _ _).trans (leftMeet _)
      | exact (comm _ _).trans (rightMeet _)
      | exact newMeet
      | exact (comm _ _).trans newMeet
  have value : scalarPairMoment D X 0 1 {0,1,2} =
      ∫ s, tiedSixSpinSigns s ∂tiedForkSelectedSpinLaw D G e := by
    let pick (s : RawSample 1 G.tree) (l : Fin 6) := spinAt (G.labels (e l)) s.2
    have hpick : Measurable pick := Measurable.of_eval fun l =>
      (measurable_observationLeafSpin _ (G.labels (e l))).comp measurable_snd
    change _ = ∫ s, tiedSixSpinSigns s ∂(rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map pick
    rw [integral_map hpick.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    unfold scalarPairMoment
    apply integral_congr_ae
    exact .of_forall fun σ => by
      simp only [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
        Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),ConnectedSummand.pair,hfirst,tiedSixSpinSigns,
        pick,e,Function.Embedding.coeFn_mk,select]
      let sign (i : Fin X.arity) := Paper.spinSign (spinAt (G.labels i) σ.2 0)
      change sign (X.original 0) * sign (X.original 1) *
          (sign (X.original 2) * sign (X.original 3) * (sign X.second.1 * sign X.second.2)) =
        (sign (X.original 0) * sign X.second.1) *
          (sign (X.original 1) * sign X.second.2) *
          (sign (X.original 2) * sign (X.original 3))
      ring
  change (if atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p
      then scalarPairMoment D X 0 1 {0,1,2} else 0) = _
  rw [ite_eq_left ⟨hTag₁,hTag₂⟩,value]
  exact tiedForkSix_rankedSignProduct_eq_transition clock flow hN h₁.le h₁₂ G e meets

end SKUpper.Route
