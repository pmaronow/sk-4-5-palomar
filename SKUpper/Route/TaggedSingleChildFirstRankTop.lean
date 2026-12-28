module
public import SKUpper.Route.TaggedSingleChildFirstRankLaw
import QuantitativeFollowup.ParisiFreeQuantile

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativeFollowup

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem singleForkOriginalAddress_ae_belowTerminal {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level)) :
    let T := A.val.base.skeleton
    ∀ᵐ b ∂addressRankMeasure D T, (choiceAddress D T b).2 < (1 : Level) := by
  intro T
  let Y := AddressChoice A.val.base.vertices
  let ν := addressRankMeasure D T
  let q := freeQuantile D
  have hm := parisiFreeQuantile_measurable D.profile.val D.s
  have hBelow : MeasurableSet {b : Y | (choiceAddress D T b).2 < (1 : Level)} :=
    (measurable_choiceAddress D T).snd measurableSet_Iio
  let S := {w | p < q w ∧ q w < (1 : Level)}
  have hS : MeasurableSet S := (hm measurableSet_Ioi).inter (hm measurableSet_Iio)
  have arm (i : Fin 2) : ∀ᵐ b : Y ∂ν,
      (choiceAddress D T b).1 = T.terminal i → (choiceAddress D T b).2 < (1 : Level) := by
    let W : Set Y := {b | (choiceAddress D T b).1 = T.terminal i}
    have hW : MeasurableSet W := (measurable_choiceAddress D T).fst (measurableSet_singleton _)
    apply (ae_restrict_iff' hW).1
    have law : ν.restrict W = ((freeRanks D.s).restrict S).map (fun w => (.inr (T.terminal i,w) : Y)) :=
      singleForkOriginalArm_rankMeasure A hp i hatom
    rw [law]
    have he : Measurable (fun w : ℝ => (.inr (T.terminal i,w) : Y)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    apply (ae_map_iff he.aemeasurable hBelow).2
    exact (ae_restrict_mem hS).mono fun w hw => hw.2
  have legal : ∀ᵐ b : Y ∂ν, legalChoice D T b :=
    (addressRankMeasureLaw D A.val.base.vertices 2 T (by decide)).2.1
  filter_upwards [legal,arm 0,arm 1] with b hLegal h0 h1
  let addr := choiceAddress D T b
  have hA : legalAddress T addr := by
    cases b with
    | inl v => exact Or.inl rfl
    | inr vw => obtain ⟨v,w⟩ := vw; exact hLegal.2
  change addr.2 < (1 : Level)
  by_contra h
  have eq : addr.2 = (1 : Level) := le_antisymm (show addr.2 ≤ (1 : Level) from addr.2.property.2) (le_of_not_gt h)
  have ht : T.level addr.1 = 1 := by
    rcases hA with he|hs
    · exact he.symm.trans eq
    · have high : T.level addr.1 ≤ (1 : Level) := (T.level addr.1).property.2
      exact (hs.2.not_ge (high.trans_eq eq.symm)).elim
  obtain ⟨i,hi⟩ := T.occupied addr.1 ht
  have choices : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases choices i with e|e
  · exact h (h0 (hi.symm.trans (congrArg T.terminal e)))
  · exact h (h1 (hi.symm.trans (congrArg T.terminal e)))

end SKUpper.Route
