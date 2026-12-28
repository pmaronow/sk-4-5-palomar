module
public import SKUpper.Route.ScheduledPhysicalCoupling
public import SKUpper.Statements.III.SingleForkMixedPartsV4
import all SKUpper.Native.PhysicalSummandForkMarginals
import all SKUpper.Assemblies.VI.ReservedObservedPrefixProjectionV1
import SKUpper.Marked.GenealogyShared

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy
  QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route
open Marked

private theorem measurable_prefixSignedProduct (D : Trial) (r s : Level) :
    Measurable (fun y : ObservedPrefixState D.N × ObservedPrefixState D.N =>
      centeredObservedTestV1 D r y.1 * centeredObservedTestV1 D s y.2) :=
  ((measurable_centeredObservedTestV1 D r).comp measurable_fst).mul
    ((measurable_centeredObservedTestV1 D s).comp measurable_snd)

set_option backward.isDefEq.respectTransparency false in
private theorem singleForkPrefixMoment_eq_rawSpinesV1 (D : Trial) {H : HistoryTree 2}
    (X : ConnectedSummand H) :
    let G := X.history.original
    let r := pairMeet G X.first
    let s := pairMeet G X.second
    let i := G.labels X.first.1
    let j := G.labels X.second.1
    singleForkPartMomentV4 D X .bothPrefixes =
      ∫ y, centeredObservedTestV1 D r y.1 * centeredObservedTestV1 D s y.2
        ∂(rawLaw (physicalRow D) G.level G.tree).map (rawTwoPhysicalSpines D G.level G.tree i j) := by
  intro G r s i j
  let R := physicalRow D
  let raw := rawLaw R G.level G.tree
  let obs : RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun z =>
    (z.1, fun k => spinAt (G.labels k) z.2,
      fun k => fieldAlong R G.level G.tree
        (G.labels (if k = 0 then X.original 0 else if k = 1 then X.first.1 else X.second.1)) 0 z.2
        (if k = 0 then pairMeet G (X.original 0, X.original 1) else if k = 1 then r else s))
  have hObs : Measurable obs := measurable_fst.prodMk
    ((Measurable.of_eval fun k => (measurable_observationLeafSpin G.tree (G.labels k)).comp
      measurable_snd).prodMk (Measurable.of_eval fun k =>
      (measurable_fieldAlong R G.level G.tree _ _).comp (measurable_const.prodMk measurable_snd)))
  let read (k : SpinAddress G.tree) (z : RawSample D.N G.tree) : ObservedPrefixState D.N :=
    (z.1, fieldAlong R G.level G.tree k 0 z.2)
  have hRead (k : SpinAddress G.tree) : Measurable (read k) := measurable_fst.prodMk
    (Measurable.of_eval fun t => (measurable_fieldAlong R G.level G.tree k t).comp
      (measurable_const.prodMk measurable_snd))
  let F := fun y : ObservedTreeSample D.N X.arity 3 =>
    (enteringSelf D r y.1 (y.2.2 1) - expectedSelfOverlap D r) *
    (enteringSelf D s y.1 (y.2.2 2) - expectedSelfOverlap D s)
  have hF : Measurable F :=
    (((measurable_enteringSelf_uncurry D r).comp
      (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd.snd))).sub_const _).mul
    (((measurable_enteringSelf_uncurry D s).comp
      (measurable_fst.prodMk ((measurable_pi_apply 2).comp measurable_snd.snd))).sub_const _)
  change (∫ y, F y ∂raw.map obs) = ∫ y, centeredObservedTestV1 D r y.1 *
    centeredObservedTestV1 D s y.2 ∂raw.map (fun z => (read i z, read j z))
  rw [integral_map hObs.aemeasurable hF.aestronglyMeasurable,
    integral_map ((hRead i).prodMk (hRead j)).aemeasurable
      (measurable_prefixSignedProduct D r s).aestronglyMeasurable]
  rfl

theorem singleForkPrefixMoment_eq_physicalPairV1 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (dom : sourceTestDomain D K tag) {H : HistoryTree 2}
    (X : ConnectedSummand H) :
    let G := X.history.original
    let r := pairMeet G X.first
    let s := pairMeet G X.second
    let c := pairMeet G (X.first.1, X.second.1)
    let ν := nativePhysicalPairKernel D c
    ν.map Prod.fst = physicalLaw D ∧ ν.map Prod.snd = physicalLaw D ∧
      singleForkPartMomentV4 D X .bothPrefixes =
        ∫ x, centeredSelf D r x.1 * centeredSelf D s x.2 ∂ν := by
  intro G r s c ν
  let i := G.labels X.first.1
  let j := G.labels X.second.1
  obtain ⟨hFirst, hSecond, hPair⟩ := nativePhysicalPairKernel_at_rawSpines dom G.level
    G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree i j
  change ν.map Prod.fst = physicalLaw D at hFirst
  change ν.map Prod.snd = physicalLaw D at hSecond
  change ν.map (Prod.map (physicalObservedPath D) (physicalObservedPath D)) =
    (rawLaw (physicalRow D) G.level G.tree).map (rawTwoPhysicalSpines D G.level G.tree i j) at hPair
  refine ⟨hFirst, hSecond, ?_⟩
  rw [singleForkPrefixMoment_eq_rawSpinesV1 D X]
  change (∫ y, centeredObservedTestV1 D r y.1 * centeredObservedTestV1 D s y.2
    ∂(rawLaw (physicalRow D) G.level G.tree).map (rawTwoPhysicalSpines D G.level G.tree i j)) = _
  rw [← hPair, integral_map ((measurable_physicalObservedPath D).prodMap
    (measurable_physicalObservedPath D)).aemeasurable
    (measurable_prefixSignedProduct D r s).aestronglyMeasurable]
  simp only [Prod.map_fst, Prod.map_snd, centeredObservedTest_physicalV1]

set_option backward.isDefEq.respectTransparency false in

theorem singleForkPrefixMoment_eq_physicalSpineV1 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (dom : sourceTestDomain D K tag) {H : HistoryTree 2}
    (X : ConnectedSummand H) :
    let G := X.history.original
    let r := pairMeet G X.first
    let s := pairMeet G X.second
    let c := pairMeet G (X.first.1, X.second.1)
    min r s ≤ c → singleForkPartMomentV4 D X .bothPrefixes =
        ∫ x, centeredSelf D r x * centeredSelf D s x ∂physicalLaw D := by
  intro G r s c hc
  let R := physicalRow D
  let i := G.labels X.first.1
  let j := G.labels X.second.1
  let read (k : SpinAddress G.tree) (z : RawSample D.N G.tree) : ObservedPrefixState D.N :=
    (z.1, fieldAlong R G.level G.tree k 0 z.2)
  have hRead (k : SpinAddress G.tree) : Measurable (read k) := measurable_fst.prodMk
    (Measurable.of_eval fun t => (measurable_fieldAlong R G.level G.tree k t).comp
      (measurable_const.prodMk measurable_snd))
  let μ := rawLaw R G.level G.tree
  let F (z : ObservedPrefixState D.N) := centeredObservedTestV1 D r z * centeredObservedTestV1 D s z
  have hF : Measurable F := (measurable_centeredObservedTestV1 D r).mul
    (measurable_centeredObservedTestV1 D s)
  have hSame (k : SpinAddress G.tree) :
      (∫ z, F (read k z) ∂μ) = ∫ x, centeredSelf D r x * centeredSelf D s x ∂physicalLaw D := by
    have hLaw : μ.map (read k) = (physicalLaw D).map (physicalObservedPath D) := by
      rw [physicalLaw_map_observedPath dom]
      exact rawLaw_map_observedSpine R (physicalSourceRow_admissible D) G.level G.schedule.2.1
        G.schedule.1 G.schedule.2.2 G.tree k
    rw [← integral_map (hRead k).aemeasurable hF.aestronglyMeasurable, hLaw,
      integral_map (measurable_physicalObservedPath D).aemeasurable hF.aestronglyMeasurable]
    simp only [F, centeredObservedTest_physicalV1]
  have hField (z : RawSample D.N G.tree) {p : Level} (hp : p ≤ c) :
      (read i z).2 p = (read j z).2 p :=
    fieldAlong_agree_before_meet R G.level G.schedule.1 G.tree i j 0 z.2 p hp
  rw [singleForkPrefixMoment_eq_rawSpinesV1 D X]
  change (∫ y, centeredObservedTestV1 D r y.1 * centeredObservedTestV1 D s y.2
    ∂μ.map (fun z => (read i z, read j z))) = _
  rw [integral_map ((hRead i).prodMk (hRead j)).aemeasurable
    (measurable_prefixSignedProduct D r s).aestronglyMeasurable]
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs] at hc
    rw [← hSame j]
    apply integral_congr_ae
    exact .of_forall fun z => by
      change (enteringSelf D r z.1 ((read i z).2 r) - expectedSelfOverlap D r) * _ =
        (enteringSelf D r z.1 ((read j z).2 r) - expectedSelfOverlap D r) * _
      rw [hField z hc]
  · rw [min_eq_right hsr] at hc
    rw [← hSame i]
    apply integral_congr_ae
    exact .of_forall fun z => by
      change _ * (enteringSelf D s z.1 ((read j z).2 s) - expectedSelfOverlap D s) =
        _ * (enteringSelf D s z.1 ((read i z).2 s) - expectedSelfOverlap D s)
      rw [hField z hc]

end SKUpper.Route
