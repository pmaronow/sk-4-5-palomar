module
public import SKUpper.Assemblies.VI.ReservedClassSevenOriginalOverrunV4
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked

namespace SKUpper.Route

abbrev IntactStemRecord (D : Trial) := ReservedPrefixRecordV4 D × (Fin D.N → ℝ)

def intactStemPhysicalRead (D : Trial) (q o f : Level) (x : Sample D) : IntactStemRecord D :=
  (reservedPrefixReadPhysicalV4 D q o x, (physicalLawForkEntrance D f x).2)

theorem measurable_intactStemPhysicalRead (D : Trial) (q o f : Level) :
    Measurable (intactStemPhysicalRead D q o f) :=
  (reservedPrefixReadPhysical_measurableV4 D q o).prodMk (measurable_physicalLawForkEntrance D f).snd

def intactStemRawRead (D : Trial) {k : ℕ} (G : OriginalTree k) (stem : Fin k)
    (q o f : Level) (x : RawSample D.N G.tree) : IntactStemRecord D :=
  let field := fieldAlong (physicalRow D) G.level G.tree (G.labels stem) 0 x.2
  (((x.1, field q), field o), field f)

private def stemObservationRead (D : Trial) {k : ℕ} (old fresh : Fin 3)
    (x : ObservedTreeSample D.N k 3) : IntactStemRecord D :=
  (((x.1, x.2.2 0), x.2.2 old), x.2.2 fresh)

private theorem measurable_stemObservationRead (D : Trial) {k : ℕ} (old fresh : Fin 3) :
    Measurable (stemObservationRead D (k := k) old fresh) :=
  ((measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
    ((measurable_pi_apply old).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply fresh).comp measurable_snd.snd)

private def stemClip (D : Trial) (a : ℝ) (q o : Level) (z : IntactStemRecord D) : ℝ :=
  reservedClip D q a (enteringSelf D q z.1.1.1 z.1.1.2 - expectedSelfOverlap D q)
    (enteringSelf D o z.1.1.1 z.1.2 - expectedSelfOverlap D o)

private theorem measurable_stemClip (D : Trial) (a : ℝ) (q o : Level) :
    Measurable (stemClip D a q o) := by
  have hQ : Measurable (fun z : IntactStemRecord D =>
      enteringSelf D q z.1.1.1 z.1.1.2 - expectedSelfOverlap D q) :=
    ((measurable_enteringSelf_uncurry D q).comp measurable_fst.fst).sub_const _
  have hO : Measurable (fun z : IntactStemRecord D =>
      enteringSelf D o z.1.1.1 z.1.2 - expectedSelfOverlap D o) :=
    ((measurable_enteringSelf_uncurry D o).comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).sub_const _
  unfold stemClip reservedClip clip
  let hW := (hQ.abs.const_mul 2).add_const a
  exact ((measurable_const.max (measurable_const.min hQ)).mul (hW.neg.max (hW.min hO))).sub
    (hO.const_mul _)

private theorem stemClip_physical (D : Trial) (a : ℝ) (q o f : Level) (x : Sample D) :
    stemClip D a q o (intactStemPhysicalRead D q o f x) =
      reservedClip D q a (centeredSelf D q x) (centeredSelf D o x) := by
  simp only [stemClip, intactStemPhysicalRead, reservedPrefixReadPhysicalV4, centeredSelf]
  rw [enteringSelf_physicalLawForkEntrance D q x]
  rw [show (physicalLawForkEntrance D q x).1 = (physicalLawForkEntrance D o x).1 from rfl,
    enteringSelf_physicalLawForkEntrance D o x]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in

theorem selectedIntactStem_of_jointSpineLaw
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false paired key) (hPrefix : key.freshPart = .prefix)
    (hMeet : ∀ y ∈ P.native.occupied, let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (hSpine : ∀ y ∈ P.native.occupied, let M := P.native.source y; let X := M.reservedSummand
      (rawLaw (physicalRow D) X.history.original.level X.history.original.tree).map
        (intactStemRawRead D X.history.original (X.original 0) y.1.2
          (reservedOriginalMeetV2 key M) (freeQuantile D (y.2 P.native.slot))) =
        (physicalLaw D).map (intactStemPhysicalRead D y.1.2
          (reservedOriginalMeetV2 key M) (freeQuantile D (y.2 P.native.slot)))) :
    ReservedIntactStemV2 P := by
  intro y hy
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
  let read := intactStemPhysicalRead D q o f
  have hObs : Measurable observe := measurable_stemObservationRead D old fresh
  have hRead : Measurable read := measurable_intactStemPhysicalRead D q o f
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
  have hOn := hMeet y hy
  have hFresh : pairMeet G F ≤ pairMeet G (F.1, X.original 0) := by
    change min (pairMeet G F) (pairMeet G (X.original 0, F.1)) = pairMeet G F at hOn
    have h := (min_eq_left_iff.mp hOn)
    change pairMeet G F ≤ meetLevel G.level (G.labels (X.original 0)) (G.labels F.1) at h
    rw [meetLevel_commV3 G.level G.tree] at h
    exact h
  have hJoint : (physicalSummandLaw D X 2 3).map observe = (physicalLaw D).map read := by
    rw [← hNative, Measure.map_map hObs hNativeMeas]
    rw [show observe ∘ P.native.nativeRead y = intactStemRawRead D G (X.original 0) q o f from ?_]
    · exact hSpine y hy
    funext z
    have agree (j : Fin X.arity) (r : Level) (hr : r ≤ pairMeet G (j, X.original 0)) :
        fieldAlong (physicalRow D) G.level G.tree (G.labels j) 0 z.2 r =
          fieldAlong (physicalRow D) G.level G.tree (G.labels (X.original 0)) 0 z.2 r :=
      fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
        (G.labels j) (G.labels (X.original 0)) 0 z.2 r hr
    have eQ := agree (X.original 2) q hProtected
    have eO := agree O.1 o hOld
    have eF := agree F.1 f (hF ▸ hFresh)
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
      exact eF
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
    rw [← integral_map hObs.aemeasurable (measurable_stemClip D a q o).aestronglyMeasurable,
      hJoint, integral_map hRead.aemeasurable (measurable_stemClip D a q o).aestronglyMeasurable]
    simp only [read, stemClip_physical, U]
  let payoff : IntactStemRecord D → ℝ × ℝ := fun z =>
    (stemClip D a q o z - ∫ x, U x ∂physicalLaw D,
      enteringSelf D f z.1.1.1 z.2 - expectedSelfOverlap D f)
  have hPayoff : Measurable payoff := ((measurable_stemClip D a q o).sub_const _).prodMk
    (((measurable_enteringSelf_uncurry D f).comp (measurable_fst.fst.fst.prodMk measurable_snd)).sub_const _)
  have hPayoffObs : reservedReplacementPair q a X key.originalFirst key.freshPart false = payoff ∘ observe := by
    funext x
    have hU : reservedWholeSlot a q X key.originalFirst x = stemClip D a q o (observe x) :=
      congrFun hClipObs x
    simp only [reservedReplacementPair, Bool.false_eq_true, ite_false, hPrefix, Function.comp_apply,
      payoff, hMean, hU]
    cases h : key.originalFirst <;> simp [F, h] at hF <;>
      simp [physicalPairPart, observe, stemObservationRead, fresh, h, hF, G]
  have hPayoffRead : payoff ∘ read = fun x => (reservedCenteredExterior D a q o x, centeredSelf D f x) := by
    funext x
    refine Prod.ext ?_ ?_
    · change stemClip D a q o (intactStemPhysicalRead D q o f x) - (∫ x, U x ∂physicalLaw D) = _
      rw [stemClip_physical]
      rfl
    · change enteringSelf D f (physicalLawForkEntrance D q x).1
        (physicalLawForkEntrance D f x).2 - expectedSelfOverlap D f = centeredSelf D f x
      rw [show (physicalLawForkEntrance D q x).1 = (physicalLawForkEntrance D f x).1 from rfl,
        enteringSelf_physicalLawForkEntrance D f x]
      rfl
  refine ⟨hMeet y hy, ?_⟩
  rw [← P.native.finiteTest_law hy]
  rw [Measure.map_map measurable_snd ((P.native.testMeasurable y hy).comp (P.native.measurable_finiteRead y))]
  have hSame : Prod.snd ∘ (P.native.test y ∘ P.native.finiteRead y) =
      (reservedReplacementPair q a X key.originalFirst key.freshPart false) ∘ P.native.nativeRead y := by
    funext z
    exact P.tests y hy (P.native.nativeRead y z)
  rw [hSame, hPayoffObs]
  change (rawLaw (physicalRow D) G.level G.tree).map ((payoff ∘ observe) ∘ P.native.nativeRead y) =
    (physicalLaw D).map (fun x => (reservedCenteredExterior D a q o x, centeredSelf D (pairMeet G F) x))
  rw [← Measure.map_map (hPayoff.comp hObs) hNativeMeas, hNative,
    ← Measure.map_map hPayoff hObs, hJoint, Measure.map_map hPayoff hRead, hPayoffRead, hF]

end SKUpper.Route
