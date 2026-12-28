module
public import SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.MatchedReuseRankSumV6
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route

open private addressRanks_ae from SKUpper.Assemblies.III.MatchedReuseRankSumV6
open private addressRankMeasure_structural_singleton measurableSet_structural
    from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private twoEndpointMoment_meets rankedAddress_legal from SKUpper.Route.TaggedMixedChildEmptyFresh
open private freshExit_old_pairMeet freshExit_pairMeet located_meet
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

theorem taggedRankIntegral_at_vertex {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (hatom : (freeMeasure D) {T.level q} = 0)
    (F : AddressChoice v → ℝ) :
    (∫ b, if choiceAddress D T b = (q,T.level q) then F b else 0 ∂addressRankMeasure D T) =
      vertexCharge D T q * F (.inl q) := by
  let s := T.level q
  let U : Set (AddressChoice v) := {Sum.inl q}
  have hU : MeasurableSet U := measurableSet_structural q
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hQ : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hRankMass : freeRanks D.s (freeQuantile D ⁻¹' {s}) = 0 := by
    rw [← Measure.map_apply hQ (measurableSet_singleton _), hMap]
    exact hatom
  have hRank : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ s := by
    have he : {w : ℝ | ¬ freeQuantile D w ≠ s} = freeQuantile D ⁻¹' {s} := by
      ext w
      simp
    rw [ae_iff,he]
    exact hRankMass
  have hq : MeasurableSet {w : ℝ | freeQuantile D w ≠ s} :=
    (hQ (measurableSet_singleton s)).compl
  have hp := addressRanks_ae T hq hRank
  have he : (fun b => if choiceAddress D T b = (q,s) then F b else 0) =ᵐ[addressRankMeasure D T]
      U.indicator F := by
    filter_upwards [hp] with b h
    cases b with
    | inl i =>
      by_cases hi : i = q
      · subst i
        simp [U, choiceAddress, s]
      · have he : choiceAddress D T (.inl i) ≠ (q,s) := fun e => hi (congrArg Prod.fst e)
        simp [U,hi,he]
    | inr iw =>
      have he : choiceAddress D T (.inr iw) ≠ (q,s) := by
        intro e
        exact h iw.2 (by simp [choiceRanks]) (congrArg Prod.snd e)
      simp [U,he]
  rw [integral_congr_ae he, integral_indicator hU,
    setIntegral_congr_fun hU (g := fun _ => F (.inl q)) (by
      intro b hb
      have e : b = Sum.inl q := hb
      rw [e]), setIntegral_const, smul_eq_mul]
  change (addressRankMeasure D T).real {Sum.inl q} * F (.inl q) = _
  rw [addressRankMeasure_structural_singleton]
  unfold vertexCharge
  simp [Measure.real, hatom]

theorem taggedCommon_eq_separate_at_sameAddress {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (a b c : AddressChoice H.vertices)
    (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b)
    (hc : legalChoice D H.skeleton c)
    (hab : choiceAddress D H.skeleton a = choiceAddress D H.skeleton b)
    (hac : choiceAddress D H.skeleton a = choiceAddress D H.skeleton c)
    (e : Fin n ↪ Fin k) (F : (Fin (n+2) → Configuration 1) → ℝ) :
    let B := A.same a
    let C := A.separate b c
    taggedTwoEndpointMoment D B B.first B.second e F =
      taggedTwoEndpointMoment D C C.first C.second e F := by
  let T := H.skeleton
  let B := A.same a
  let C := A.separate b c
  let x := choiceAddress D T a
  let same := sameOriginalTerminal_of_contraction
  have hx : legalAddress T x := rankedAddress_legal ha
  obtain ⟨r,hr,hBF,hBS,hBD,_,_⟩ := hGeom.2.2.2.1 a ha
  obtain ⟨p,t,hp,ht,hCF,hCS,hCD,_,_⟩ := hGeom.2.2.1 b c hb hc
  have hp' : Located C x p := by
    change Located C (choiceAddress D H.skeleton a) p
    rw [hab]
    exact hp
  have ht' : Located C x t := by
    change Located C (choiceAddress D H.skeleton a) t
    rw [hac]
    exact ht
  have hPair : pairMeet B.after.original (B.first,B.second) =
      pairMeet C.after.original (C.first,C.second) :=
    ((freshExit_pairMeet same B r r hBF hBS hBD).trans
      (located_meet B _ _ hx hx r r hr hr)).trans
    ((freshExit_pairMeet same C p t hCF hCS hCD).trans
      (located_meet C _ _ hx hx p t hp' ht')).symm
  have hL j : pairMeet B.after.original (B.keep.spin (e j),B.first) =
      pairMeet C.after.original (C.keep.spin (e j),C.first) :=
    (freshExit_old_pairMeet same B _ hx r hr B.first hBF (e j)).trans
      (freshExit_old_pairMeet same C _ hx p hp' C.first hCF (e j)).symm
  have hR j : pairMeet B.after.original (B.keep.spin (e j),B.second) =
      pairMeet C.after.original (C.keep.spin (e j),C.second) :=
    (freshExit_old_pairMeet same B _ hx r hr B.second hBS (e j)).trans
      (freshExit_old_pairMeet same C _ hx t ht' C.second hCS (e j)).symm
  exact twoEndpointMoment_meets hρ B C B.first B.second C.first C.second e B.distinct C.distinct
    (fun j => hBF.1 (e j)) (fun j => hBS.1 (e j))
    (fun j => hCF.1 (e j)) (fun j => hCS.1 (e j)) hPair hL hR F

end SKUpper.Route
