module
public import SKUpper.Route.RestorationSlopeExteriorTransport
import SKUpper.Assemblies.VI.ReservedProtectedStrictReferenceV10
import SKUpper.Assemblies.VI.ReservedProtectedStrictRelabelV10
import SKUpper.Assemblies.VI.ReservedProtectedTiedSkeletonV8
import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4

@[expose] public section
noncomputable section
open scoped Classical

namespace SKUpper.Route.RestorationSlopeExterior

open Marked.NativeSchedule (AllGeometry)
open RestorationNative (Protection)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem packetValue_eq_of_padding {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    (C E : ConnectedAppends D 4) (left right : Fin 4)
    (protect : Protection 4) (t : ℝ) (full paired : Bool)
    (a : TreeAddress E.base.vertices)
    (lo : E.base.skeleton.level (E.base.skeleton.parent a.1) < a.2)
    (hi : a.2 < E.base.skeleton.level a.1)
    (R : ReservedSkeletonRelabelV7 C.base.skeleton (Subdivision.nativePromotion E.base a lo hi).after.skeleton)
    (names : ∀ i, R.spin i = i) :
    packetValue D A C left right protect t full paired = packetValue D A E left right protect t full paired := by
  let G := reservedConnectedPaddingGeometryV14 C E a lo hi R names
  let dropPad := Subdivision.nativePromotion_moveTransportV6 D E.base a lo hi
  have inverse : G.first.HasRankInverseV13 :=
    R.moveTransport.hasRankInverse_transV13 dropPad R.hasRankInverseV13
      (Subdivision.nativePromotion_hasRankInverseV13 D E.base (by decide) a lo hi)
  unfold packetValue
  apply congrArg (sourcePrefactor D paired * ·)
  unfold ConnectedAppends.integral
  apply G.first.within_eq_of_inverse_congrV13 inverse
  apply G.second.mono
  intro u ⟨M, moves⟩
  let T := (M.nextV14 D).moves
  apply T.within_eq_of_inverse_congrV13 M.hasRankInverseV15
  apply moves.mono
  intro v ⟨N⟩
  let S := G.summandV14 u M v N
  exact term_eq_of_historyMatch dom g (SupportedHistoryMatch.ofPadding g N)
    S.original S.first S.second left right protect t full

private theorem protectedValue_strictReference {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag)
    (A : SourceChoices D) (realized : RealizedSourceChoices D A) (g : AllGeometry A)
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (C : protectedAppendsChoice D p q) (t : ℝ) (full : Bool) :
    packetValue D A C.val 0 1 (some (q,2,3)) t full true =
      packetValue D A
        (Marked.connectedAppendsOfRealized (reservedProtectedStrictBaseV10 hq hqp hp)
          (by decide) A realized) 0 1 (some (q,2,3)) t full true := by
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp C.val.base
    C.property.1 C.property.2.1 C.property.2.2.1
  let initial := ReservedStrictReferenceV10.initial D hq hqp hp
  let appends (R : ReservedStrictReferenceV10 D hq hqp hp) :=
    Marked.connectedAppendsOfRealized R.history (by decide) A realized
  let value (R : ReservedStrictReferenceV10 D hq hqp hp) :=
    packetValue D A (appends R) 0 1 (some (q,2,3)) t full true
  have pad (R : ReservedStrictReferenceV10 D hq hqp hp) (j : Fin 2) (bare : R.graph.bare j) :
      value (R.pad j bare) = value R := by
    let a : TreeAddress R.history.vertices :=
      (R.history.skeleton.terminal (protectedStrictRightSpinV10 j), p)
    let lo := R.graph.pad_lower j bare hqp
    let hi := R.graph.pad_upper j hp
    let T := (Subdivision.nativePromotion R.history a lo hi).after.skeleton
    let same : ReservedSkeletonRelabelV7 T T :=
      ⟨Equiv.refl _, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact packetValue_eq_of_padding dom g (appends (R.pad j bare)) (appends R)
      0 1 (some (q,2,3)) t full true a lo hi same (fun _ => rfl)
  have bareInitial (j : Fin 2) : initial.graph.bare j := rfl
  let left := if bare : S.reduced.bare 0 then initial else initial.pad 0 (bareInitial 0)
  have leftValue : value left = value initial := by
    by_cases bare : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left bare]
    · rw [show left = initial.pad 0 (bareInitial 0) from dite_eq_right bare]
      exact pad initial 0 (bareInitial 0)
  have sameLeft : S.reduced.bare 0 ↔ left.graph.bare 0 := by
    by_cases bare : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left bare]
      exact ⟨fun _ => bareInitial 0, fun _ => bare⟩
    · rw [show left = initial.pad 0 (bareInitial 0) from dite_eq_right bare,
        initial.pad_bare_iff 0 0 (bareInitial 0)]
      simp [bare]
  have bareRight : left.graph.bare 1 := by
    by_cases bare : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left bare]
      exact bareInitial 1
    · rw [show left = initial.pad 0 (bareInitial 0) from dite_eq_right bare,
        initial.pad_bare_iff 0 1 (bareInitial 0)]
      exact ⟨by decide, bareInitial 1⟩
  let both := if bare : S.reduced.bare 1 then left else left.pad 1 bareRight
  have bothValue : value both = value left := by
    by_cases bare : S.reduced.bare 1
    · rw [show both = left from dite_eq_left bare]
    · rw [show both = left.pad 1 bareRight from dite_eq_right bare]
      exact pad left 1 bareRight
  have sameSides (j : Fin 2) : S.reduced.bare j ↔ both.graph.bare j := by
    by_cases bare : S.reduced.bare 1
    · rw [show both = left from dite_eq_left bare]
      fin_cases j
      · exact sameLeft
      · exact ⟨fun _ => bareRight, fun _ => bare⟩
    · rw [show both = left.pad 1 bareRight from dite_eq_right bare, left.pad_bare_iff 1 j bareRight]
      fin_cases j
      · exact ⟨fun h => ⟨by decide, sameLeft.mp h⟩, fun h => sameLeft.mpr h.2⟩
      · simp [bare]
  obtain ⟨R, names, _, _, _⟩ := S.reduced.related both.graph hq hqp hp sameSides
  exact (packetValue_eq_of_relabel dom g C.val (appends both) 0 1 (some (q,2,3)) t full true R names).trans
    (bothValue.trans leftValue)

theorem protectedValue_agrees {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (g : AllGeometry A) {p q : Level} (originals : orderedOriginals D p q)
    (C E : protectedAppendsChoice D p q) (t : ℝ) (full : Bool) :
    packetValue D A C.val 0 1 (some (q,2,3)) t full true =
      packetValue D A E.val 0 1 (some (q,2,3)) t full true := by
  have hq : 0 < q := originals.2.1.1.1
  have hp : p < 1 := originals.1.1.2
  rcases originals.2.2.eq_or_lt with rfl | hlt
  · obtain ⟨R,names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq hp C E
    exact packetValue_eq_of_relabel dom g C.val E.val 0 1 (some (q,2,3)) t full true R names
  · exact (protectedValue_strictReference dom A realized g hq hlt hp C t full).trans
      (protectedValue_strictReference dom A realized g hq hlt hp E t full).symm

end SKUpper.Route.RestorationSlopeExterior
