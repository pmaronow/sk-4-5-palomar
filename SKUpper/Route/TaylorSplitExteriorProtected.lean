module
public import SKUpper.Route.TaylorSplitExteriorOriginal
public import SKUpper.Route.SplitJetUnaryPadding
import all SKUpper.Route.TaylorSplitExteriorOriginal
import all SKUpper.Route.TaylorProtectedExterior
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route.TaylorSplitExterior
open Marked.NativeSchedule MarkedHeat
open private sources from SKUpper.Route.TaylorSplitExteriorOriginal
open private measurableSet_orderedProtected from SKUpper.Route.TaylorProtectedExterior

set_option backward.isDefEq.respectTransparency false

theorem protectedRead_pad {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (g : AllGeometry A)
    {H J : HistoryTree 4} (a : TreeAddress J.vertices)
    (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2) (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (names : ∀ i, pre.spin i = i) (q : Level) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    protectedRead D A H q colors t full = protectedRead D A J q colors t full := by
  have held (σ : Fin 4 → SourceSpin D) : σ ∘ pre.spin = σ := funext fun i => congrArg σ (names i)
  unfold protectedRead
  apply congrArg₂ (· - ·)
  · apply splitSourceJet_eq_of_paddingFactors dom g
    exact .cons (SplitFactorPaddingRelabel.of_promoted g a lo hi pre
      (fun σ => by rw [held]) (fun σ => by rw [held])) .nil
  · apply splitSourceJet_eq_of_paddingFactors dom g
    exact .cons (SplitFactorPaddingRelabel.of_promoted g a lo hi pre
      (fun σ => by rw [held]) (fun _ => rfl))
      (.cons (SplitFactorPaddingRelabel.of_promoted g a lo hi pre
        (fun _ => rfl) (fun σ => by rw [held])) .nil)

private theorem protectedRead_strictReference {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag)
    (A : SourceChoices D) (realized : RealizedSourceChoices D A) (g : AllGeometry A)
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (C : protectedAppendsChoice D p q) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    protectedRead D A C.val.base q colors t full =
      protectedRead D A (reservedProtectedStrictBaseV10 hq hqp hp) q colors t full := by
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp C.val.base
    C.property.1 C.property.2.1 C.property.2.2.1
  let initial := ReservedStrictReferenceV10.initial D hq hqp hp
  let value (R : ReservedStrictReferenceV10 D hq hqp hp) :=
    protectedRead D A R.history q colors t full
  have pad (R : ReservedStrictReferenceV10 D hq hqp hp) (j : Fin 2) (bare : R.graph.bare j) :
      value (R.pad j bare) = value R := by
    let a : TreeAddress R.history.vertices :=
      (R.history.skeleton.terminal (protectedStrictRightSpinV10 j), p)
    let lo := R.graph.pad_lower j bare hqp
    let hi := R.graph.pad_upper j hp
    let T := (Subdivision.nativePromotion R.history a lo hi).after.skeleton
    let same : ReservedSkeletonRelabelV7 T T :=
      ⟨Equiv.refl _, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact protectedRead_pad dom g a lo hi same (fun _ => rfl) q colors t full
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
  exact (protectedRead_relabel dom g R names q colors t full).trans
    (bothValue.trans leftValue)

theorem protectedRead_agrees {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (g : AllGeometry A) {p q : Level} (originals : orderedOriginals D p q)
    (C E : protectedAppendsChoice D p q) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    protectedRead D A C.val.base q colors t full =
      protectedRead D A E.val.base q colors t full := by
  have hq : 0 < q := originals.2.1.1.1
  have hp : p < 1 := originals.1.1.2
  rcases originals.2.2.eq_or_lt with rfl | hlt
  · obtain ⟨R,names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq hp C E
    exact protectedRead_relabel dom g R names _ colors t full
  · exact (protectedRead_strictReference dom A realized g hq hlt hp C colors t full).trans
      (protectedRead_strictReference dom A realized g hq hlt hp E colors t full).symm

theorem originalProtectedBorel
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    Measurable (fun z : OrderedProtectedExterior D =>
      activeSplitCorner D .protectedPair z.val.1 z.val.2 colors t full) := by
  have available := sources dom
  let A := Classical.choice available
  let g : AllGeometry A.val := fun k H => (A.property k H (history_arity_pos H)).1
  convert protectedScheduledBorel dom g colors t full using 1
  funext z
  let packet := scheduledProtectedEndpointPacket g z.property
  have selected : Nonempty (protectedAppendsChoice D z.val.1 z.val.2) := ⟨packet⟩
  simp only [activeSplitCorner,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
  exact protectedRead_agrees dom A.property g z.property (Classical.choice selected) packet colors t full

theorem originalSplit_on_taylorDomain {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {mark : MarkedTest} {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (priced : TaylorPriceDomain D mark j d π) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    AEStronglyMeasurable (fun z => activeSplitCorner D mark z.1 z.2 colors t full) π := by
  cases mark with
  | oneOriginal => exact originalSingle_on_taylorDomain dom priced colors t full
  | protectedPair =>
    obtain ⟨f,hf,he⟩ := (MeasurableEmbedding.subtype_coe (measurableSet_orderedProtected D)).exists_measurable_extend
      (originalProtectedBorel dom colors t full) (fun _ => ⟨(0 : ℝ)⟩)
    exact hf.aestronglyMeasurable.congr (priced.2.1.mono fun z hz => congrFun he ⟨z,hz⟩)

end SKUpper.Route.TaylorSplitExterior
