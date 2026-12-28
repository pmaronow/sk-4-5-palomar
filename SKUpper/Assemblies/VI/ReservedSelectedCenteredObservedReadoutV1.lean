module
public import SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
import all SKUpper.Assemblies.VI.ReservedIntactStemReadoutV1
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked

namespace SKUpper.Route

def centeredTwoSpineRawReadV1 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (stem fresh : Fin k) (q o f : Level) (x : RawSample D.N G.tree) : IntactStemRecord D :=
  let field (i : Fin k) := fieldAlong (physicalRow D) G.level G.tree (G.labels i) 0 x.2
  (((x.1, field stem q), field stem o), field fresh f)

def centeredTwoSpinePayoffV1 (D : Trial) (a : ℝ) (q o f : Level) (z : IntactStemRecord D) :
    ℝ × ℝ :=
  (reservedClip D q a
      (enteringSelf D q z.1.1.1 z.1.1.2 - expectedSelfOverlap D q)
      (enteringSelf D o z.1.1.1 z.1.2 - expectedSelfOverlap D o) -
      (∫ x, reservedClip D q a (centeredSelf D q x) (centeredSelf D o x) ∂physicalLaw D),
    enteringSelf D f z.1.1.1 z.2 - expectedSelfOverlap D f)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in

theorem selectedCenteredPrefix_pairLaw_of_observedV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false paired key) (hPrefix : key.freshPart = .prefix)
    {y : key.Labels} (hy : y ∈ P.native.occupied)
    (μ : Measure (IntactStemRecord D))
    (hOriginal : let o := reservedOriginalMeetV2 key (P.native.source y)
      μ.map Prod.fst = (physicalLaw D).map (reservedPrefixReadPhysicalV4 D y.1.2 o))
    (hSpines : let M := P.native.source y; let X := M.reservedSummand
      let G := X.history.original; let fresh := if key.originalFirst then X.second else X.first
      (rawLaw (physicalRow D) G.level G.tree).map
        (centeredTwoSpineRawReadV1 D G (X.original 0) fresh.1 y.1.2
          (reservedOriginalMeetV2 key M) (freeQuantile D (y.2 P.native.slot))) = μ) :
    let M := P.native.source y
    (P.native.paying.testLaw y).map Prod.snd = μ.map
      (centeredTwoSpinePayoffV1 D a y.1.2 (reservedOriginalMeetV2 key M)
        (freeQuantile D (y.2 P.native.slot))) := by
  let M := P.native.source y
  let X := M.reservedSummand
  let G := X.history.original
  let O := if key.originalFirst then X.first else X.second
  let F := if key.originalFirst then X.second else X.first
  let old : Fin 3 := if key.originalFirst then 1 else 2
  let fresh : Fin 3 := if key.originalFirst then 2 else 1
  let q := y.1.2
  let o := reservedOriginalMeetV2 key M
  let f := freeQuantile D (y.2 P.native.slot)
  let observe := stemObservationRead D (k := X.arity) old fresh
  have hObs : Measurable observe := measurable_stemObservationRead D old fresh
  have hNative : (rawLaw (physicalRow D) G.level G.tree).map (P.native.nativeRead y) =
      physicalSummandLaw D X 2 3 := by
    unfold Marked.NativeSourcePieceV2.nativeRead physicalSummandLaw observedTreeLaw
    simp only [← Function.comp_apply (f := P.native.draw y) (g := P.native.path),
      P.paths y hy, P.marks y hy, reservedSourcePath, reservedSourceMark]
    rfl
  have hNativeMeas : Measurable (P.native.nativeRead y) := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk ?_)
    exact Measurable.of_eval fun j =>
      (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels (P.native.draw y (P.native.path j)))
        (P.native.mark y j)).comp (measurable_const.prodMk measurable_snd)
  obtain ⟨_, hOld, hProtected⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hy
  obtain ⟨_, hQ, _, hF⟩ := reservedPairedPiece_namedThermalLevelsV4 P hy
  change pairMeet G (X.original 2, X.original 3) = q at hQ
  change pairMeet G F = f at hF
  have hJoint : (physicalSummandLaw D X 2 3).map observe = μ := by
    rw [← hNative, Measure.map_map hObs hNativeMeas]
    rw [show observe ∘ P.native.nativeRead y = centeredTwoSpineRawReadV1 D G (X.original 0) F.1 q o f from ?_]
    · exact hSpines
    funext z
    have agree (j : Fin X.arity) (r : Level) (hr : r ≤ pairMeet G (j, X.original 0)) :
        fieldAlong (physicalRow D) G.level G.tree (G.labels j) 0 z.2 r =
          fieldAlong (physicalRow D) G.level G.tree (G.labels (X.original 0)) 0 z.2 r :=
      fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
        (G.labels j) (G.labels (X.original 0)) 0 z.2 r hr
    have eQ := agree (X.original 2) q hProtected
    have eO := agree O.1 o hOld
    have hField (j : Fin 3) : (P.native.nativeRead y z).2.2 j =
        fieldAlong (physicalRow D) G.level G.tree (G.labels (reservedSourcePath M j)) 0 z.2
          (reservedSourceMark M j) := by
      change fieldAlong (physicalRow D) G.level G.tree (G.labels ((P.native.draw y ∘ P.native.path) j))
        0 z.2 ((P.native.mark y) j) = _
      rw [P.paths y hy, P.marks y hy]
    have hOldPath : reservedSourcePath M old = O.1 := by
      cases h : key.originalFirst <;> simp [reservedSourcePath, old, O, X, h]
    have hOldMark : reservedSourceMark M old = o := by
      cases h : key.originalFirst <;> simp [reservedSourceMark, old, o, reservedOriginalMeetV2, h]
    have hFreshPath : reservedSourcePath M fresh = F.1 := by
      cases h : key.originalFirst <;> simp [reservedSourcePath, fresh, F, X, h]
    have hFreshMark : reservedSourceMark M fresh = f := by
      rw [← hF]
      cases h : key.originalFirst <;> simp [reservedSourceMark, fresh, F, G, X, h]
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) ?_
    · change (P.native.nativeRead y z).2.2 0 = _
      rw [hField, show reservedSourcePath M 0 = X.original 2 by rfl,
        show reservedSourceMark M 0 = pairMeet G (X.original 2, X.original 3) by rfl, hQ]
      exact eQ
    · change (P.native.nativeRead y z).2.2 old = _
      rw [hField, hOldPath, hOldMark]
      exact eO
    · change (P.native.nativeRead y z).2.2 fresh = _
      rw [hField, hFreshPath, hFreshMark]
      rfl
  let U := fun x => reservedClip D q a (centeredSelf D q x) (centeredSelf D o x)
  have hClipObs : reservedWholeSlot a q X key.originalFirst = stemClip D a q o ∘ observe := by
    funext x
    cases h : key.originalFirst <;>
      simp [reservedWholeSlot, o, reservedOriginalMeetV2, stemClip, observe, stemObservationRead,
        old, h, physicalPairPart, X]
  have hMean : (∫ x, reservedWholeSlot a q X key.originalFirst x ∂physicalSummandLaw D X 2 3) =
      ∫ x, U x ∂physicalLaw D := by
    rw [hClipObs]
    change (∫ x, stemClip D a q o (observe x) ∂physicalSummandLaw D X 2 3) = _
    rw [← integral_map hObs.aemeasurable (measurable_stemClip D a q o).aestronglyMeasurable, hJoint]
    let clipOld := fun z : ReservedPrefixRecordV4 D => stemClip D a q o (z,0)
    have hClipOld : Measurable clipOld :=
      (measurable_stemClip D a q o).comp (measurable_id.prodMk measurable_const)
    have hReadOld : Measurable (reservedPrefixReadPhysicalV4 D q o) :=
      reservedPrefixReadPhysical_measurableV4 D q o
    change (∫ z, clipOld z.1 ∂μ) = _
    rw [← integral_map measurable_fst.aemeasurable hClipOld.aestronglyMeasurable,
      hOriginal, integral_map hReadOld.aemeasurable hClipOld.aestronglyMeasurable]
    congr 1
    funext x
    change stemClip D a q o (intactStemPhysicalRead D q o f x) = U x
    rw [stemClip_physical]
  let payoff := centeredTwoSpinePayoffV1 D a q o f
  have hPayoff : Measurable payoff := by
    unfold payoff centeredTwoSpinePayoffV1
    exact ((measurable_stemClip D a q o).sub_const _).prodMk
      (((measurable_enteringSelf_uncurry D f).comp (measurable_fst.fst.fst.prodMk measurable_snd)).sub_const _)
  have hPayoffObs : reservedReplacementPair q a X key.originalFirst key.freshPart false = payoff ∘ observe := by
    funext x
    have hU : reservedWholeSlot a q X key.originalFirst x = stemClip D a q o (observe x) :=
      congrFun hClipObs x
    simp only [reservedReplacementPair, Bool.false_eq_true, ite_false, hPrefix, Function.comp_apply,
      payoff, centeredTwoSpinePayoffV1, hMean, hU, U, stemClip]
    cases h : key.originalFirst <;> simp [F, h] at hF <;>
      simp [physicalPairPart, observe, stemObservationRead, fresh, h, hF, G]
  rw [← P.native.finiteTest_law hy]
  rw [Measure.map_map measurable_snd ((P.native.testMeasurable y hy).comp (P.native.measurable_finiteRead y))]
  have hSame : Prod.snd ∘ (P.native.test y ∘ P.native.finiteRead y) =
      (reservedReplacementPair q a X key.originalFirst key.freshPart false) ∘ P.native.nativeRead y := by
    funext z
    exact P.tests y hy (P.native.nativeRead y z)
  rw [hSame, hPayoffObs]
  change (rawLaw (physicalRow D) G.level G.tree).map ((payoff ∘ observe) ∘ P.native.nativeRead y) =
    μ.map payoff
  rw [← Measure.map_map (hPayoff.comp hObs) hNativeMeas, hNative,
    ← Measure.map_map hPayoff hObs, hJoint]

end SKUpper.Route
