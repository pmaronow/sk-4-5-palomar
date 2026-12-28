module
public import SKUpper.Assemblies.VI.ReservedObservedSpineV1
public import SKUpper.Assemblies.VI.ReservedNativeTriplePrefixV1
public import SKUpper.Assemblies.VI.ReservedIntactStemReadoutV1

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked

namespace SKUpper.Route

private theorem measurable_intactStemRawRead (D : Trial) {k : ℕ} (G : OriginalTree k) (stem : Fin k)
    (q o f : Level) : Measurable (intactStemRawRead D G stem q o f) := by
  have h (t : Level) : Measurable (fun z : RawSample D.N G.tree =>
      fieldAlong (physicalRow D) G.level G.tree (G.labels stem) 0 z.2 t) :=
    (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels stem) t).comp
      (measurable_const.prodMk measurable_snd)
  exact ((measurable_fst.prodMk (h q)).prodMk (h o)).prodMk (h f)

private theorem intactStemJointLaw_ordered {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (stem : Fin k)
    {q o f : Level} (hqo : q ≤ o) (hof : o ≤ f) :
    (rawLaw (physicalRow D) G.level G.tree).map (intactStemRawRead D G stem q o f) =
      (physicalLaw D).map (intactStemPhysicalRead D q o f) := by
  let R := physicalRow D
  let path := fun z : RawSample D.N G.tree => (z.1, fieldAlong R G.level G.tree (G.labels stem) 0 z.2)
  let read := fun z : ObservedPrefixState D.N => (((z.1,z.2 q),z.2 o),z.2 f)
  have hPath : Measurable path := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R G.level G.tree (G.labels stem) t).comp
      (measurable_const.prodMk measurable_snd))
  have hField (t : Level) : Measurable (fun z : ObservedPrefixState D.N => z.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hRead : Measurable read := ((measurable_fst.prodMk (hField q)).prodMk (hField o)).prodMk (hField f)
  change (rawLaw R G.level G.tree).map (read ∘ path) = _
  rw [← Measure.map_map hRead hPath, rawLaw_map_observedSpine R (physicalSourceRow_admissible D)
      G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree (G.labels stem)]
  exact (nativeObservedSpine_triplePrefixLaw D hqo hof).trans
    (reservedTriplePrefixReadPhysical_map_eqV4 domain hqo hof).symm

theorem intactStemJointLaw {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (stem : Fin k)
    {q o f : Level} (hqo : q ≤ o) :
    (rawLaw (physicalRow D) G.level G.tree).map (intactStemRawRead D G stem q o f) =
      (physicalLaw D).map (intactStemPhysicalRead D q o f) := by
  by_cases hof : o ≤ f
  · exact intactStemJointLaw_ordered domain G stem hqo hof
  by_cases hfq : f ≤ q
  · let reorder : IntactStemRecord D → IntactStemRecord D :=
      fun z => (((z.1.1.1,z.1.2),z.2),z.1.1.2)
    have hReorder : Measurable reorder :=
      ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd).prodMk measurable_fst.fst.snd
    have h := congrArg (fun μ : Measure (IntactStemRecord D) => μ.map reorder)
      (intactStemJointLaw_ordered domain G stem hfq hqo)
    change ((rawLaw (physicalRow D) G.level G.tree).map (intactStemRawRead D G stem f q o)).map reorder =
      ((physicalLaw D).map (intactStemPhysicalRead D f q o)).map reorder at h
    rw [Measure.map_map hReorder (measurable_intactStemRawRead D G stem f q o),
      Measure.map_map hReorder (measurable_intactStemPhysicalRead D f q o)] at h
    exact h
  · let reorder : IntactStemRecord D → IntactStemRecord D := fun z => ((z.1.1,z.2),z.1.2)
    have hReorder : Measurable reorder :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    have h := congrArg (fun μ : Measure (IntactStemRecord D) => μ.map reorder)
      (intactStemJointLaw_ordered domain G stem (le_of_not_ge hfq) (le_of_not_ge hof))
    change ((rawLaw (physicalRow D) G.level G.tree).map (intactStemRawRead D G stem q f o)).map reorder =
      ((physicalLaw D).map (intactStemPhysicalRead D q f o)).map reorder at h
    rw [Measure.map_map hReorder (measurable_intactStemRawRead D G stem q f o),
      Measure.map_map hReorder (measurable_intactStemPhysicalRead D q f o)] at h
    exact h

theorem selectedIntactStem_of_meet {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false paired key) (hPrefix : key.freshPart = .prefix)
    (hMeet : ∀ y ∈ P.native.occupied, let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first)) :
    ReservedIntactStemV2 P := by
  apply selectedIntactStem_of_jointSpineLaw P hPrefix hMeet
  intro y hy
  dsimp only
  apply intactStemJointLaw domain
  obtain ⟨hOrder, _, _⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hy
  change reservedOriginalMeetV2 key (P.native.source y) = y.1.2 ∨
    key.tied = false ∧ reservedOriginalMeetV2 key (P.native.source y) = y.1.1 at hOrder
  rcases hOrder with hq | ⟨_, hp⟩
  · rw [hq]
  · rw [hp]
    exact (paired.ordered _ (P.occupied_subset hy).1).2.1.le

end SKUpper.Route
