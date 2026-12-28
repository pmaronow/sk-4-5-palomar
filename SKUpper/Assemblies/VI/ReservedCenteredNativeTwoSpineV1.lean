module
public import SKUpper.Assemblies.VI.ReservedSelectedCenteredObservedReadoutV1
public import SKUpper.Route.SelectedTwoSpineReadout
import all SKUpper.Assemblies.VI.ReservedNativeTriplePrefixV1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper.Route
open Marked

def centeredNativeSpineLawV1 (D : Trial) : Measure (ObservedPrefixState D.N) :=
  (rowRoot (physicalRow D)).bind (fun g => rowObservedPrefixKernel (physicalRow D) 0 1 (g,0))

def centeredNativePairObservationV1 (D : Trial) (q o f : Level)
    (z : ObservedPrefixState D.N × ObservedPrefixState D.N) : IntactStemRecord D :=
  (((z.1.1,z.1.2 q),z.1.2 o),z.2.2 f)

theorem measurable_centeredNativePairObservationV1 (D : Trial) (q o f : Level) :
    Measurable (centeredNativePairObservationV1 D q o f) := by
  have orig (t : Level) : Measurable
      (fun z : ObservedPrefixState D.N × ObservedPrefixState D.N => z.1.2 t) :=
    (measurable_pi_apply t).comp measurable_fst.snd
  exact ((measurable_fst.fst.prodMk (orig q)).prodMk (orig o)).prodMk
    ((measurable_pi_apply f).comp measurable_snd.snd)

def centeredNativeTwoSpineLawV1 (D : Trial) (d q o f : Level) : Measure (IntactStemRecord D) :=
  ((centeredNativeSpineLawV1 D) ⊗ₘ rowObservedPrefixKernel (physicalRow D) d 1).map
    (centeredNativePairObservationV1 D q o f)

private theorem centeredNativeSpineLaw_originalV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {q o : Level} (hqo : q ≤ o) :
    (centeredNativeSpineLawV1 D).map (fun z => ((z.1,z.2 q),z.2 o)) =
      (physicalLaw D).map (reservedPrefixReadPhysicalV4 D q o) := by
  let obs := fun z : ObservedPrefixState D.N => (((z.1,z.2 q),z.2 o),z.2 o)
  have hObs : Measurable obs := by
    have ev (t : Level) : Measurable (fun z : ObservedPrefixState D.N => z.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    exact ((measurable_fst.prodMk (ev q)).prodMk (ev o)).prodMk (ev o)
  have h := (nativeObservedSpine_triplePrefixLaw D hqo (le_refl o)).trans
      (reservedTriplePrefixReadPhysical_map_eqV4 dom hqo (le_refl o)).symm
  change (centeredNativeSpineLawV1 D).map obs =
    (physicalLaw D).map (intactStemPhysicalRead D q o o) at h
  have hm := congrArg (Measure.map (Prod.fst : IntactStemRecord D → ReservedPrefixRecordV4 D)) h
  rw [Measure.map_map measurable_fst hObs, Measure.map_map measurable_fst
    (measurable_intactStemPhysicalRead D q o o)] at hm
  exact hm

theorem centeredNativeTwoSpineLaw_originalV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (d f : Level) {q o : Level} (hqo : q ≤ o) :
    (centeredNativeTwoSpineLawV1 D d q o f).map Prod.fst =
      (physicalLaw D).map (reservedPrefixReadPhysicalV4 D q o) := by
  let κ := rowObservedPrefixKernel (physicalRow D) d 1
  let law := centeredNativeSpineLawV1 D
  have hR := physicalSourceRow_admissible D
  let _ : IsMarkovKernel κ := rowObservedPrefixKernel_markov (physicalRow D) hR d 1 d.property.2
  let K₁ : Kernel (Couplings D.N) (ObservedPrefixState D.N) :=
    (rowObservedPrefixKernel (physicalRow D) 0 1).comap (fun g => (g,0))
      (measurable_id.prodMk measurable_const)
  let _ : IsMarkovKernel (rowObservedPrefixKernel (physicalRow D) 0 1) :=
    rowObservedPrefixKernel_markov (physicalRow D) hR 0 1 (by norm_num)
  let _ : IsMarkovKernel K₁ := Kernel.IsMarkovKernel.comap _ _
  let _ : IsProbabilityMeasure (rowRoot (physicalRow D)) :=
    (normalizedRowLawsV3.1 D.N (physicalRow D) hR).1
  have hLaw : law = K₁ ∘ₘ rowRoot (physicalRow D) := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.comp_apply, Kernel.const_apply]
    rfl
  let _ : IsProbabilityMeasure law := hLaw.symm ▸ inferInstance
  let first := fun z : ObservedPrefixState D.N => ((z.1,z.2 q),z.2 o)
  have hFirst : Measurable first :=
    (measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd)).prodMk
      ((measurable_pi_apply o).comp measurable_snd)
  change ((law ⊗ₘ κ).map (centeredNativePairObservationV1 D q o f)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurable_centeredNativePairObservationV1 D q o f)]
  change (law ⊗ₘ κ).map (first ∘ Prod.fst) = _
  rw [← Measure.map_map hFirst measurable_fst]
  change ((law ⊗ₘ κ).fst).map first = _
  rw [Measure.fst_compProd]
  exact centeredNativeSpineLaw_originalV1 dom hqo

theorem selectedCenteredPrefix_pairLaw_nativeTwoSpineV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false paired key) (hPrefix : key.freshPart = .prefix)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let M := P.native.source y
    let X := M.reservedSummand
    let fresh := if key.originalFirst then X.second else X.first
    let d := pairMeet X.history.original (X.original 0, fresh.1)
    let q := y.1.2
    let o := reservedOriginalMeetV2 key M
    let f := freeQuantile D (y.2 P.native.slot)
    (P.native.paying.testLaw y).map Prod.snd =
      (centeredNativeTwoSpineLawV1 D d q o f).map (centeredTwoSpinePayoffV1 D a q o f) := by
  let M := P.native.source y
  let X := M.reservedSummand
  let fresh := if key.originalFirst then X.second else X.first
  let d := pairMeet X.history.original (X.original 0, fresh.1)
  let q := y.1.2
  let o := reservedOriginalMeetV2 key M
  let f := freeQuantile D (y.2 P.native.slot)
  let μ := centeredNativeTwoSpineLawV1 D d q o f
  have hqo : q ≤ o := by
    obtain ⟨h,_,_⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hy
    change o = q ∨ key.tied = false ∧ o = y.1.1 at h
    rcases h with h | ⟨_,h⟩
    · rw [h]
    · rw [h]
      exact (paired.ordered _ (P.occupied_subset hy).1).2.1.le
  apply selectedCenteredPrefix_pairLaw_of_observedV1 P hPrefix hy μ
    (centeredNativeTwoSpineLaw_originalV1 dom d f hqo)
  let G := X.history.original
  let spines : RawSample D.N G.tree → ObservedPrefixState D.N × ObservedPrefixState D.N :=
    fun z => ((z.1,fieldAlong (physicalRow D) G.level G.tree (G.labels (X.original 0)) 0 z.2),
      (z.1,fieldAlong (physicalRow D) G.level G.tree (G.labels fresh.1) 0 z.2))
  have hSpine (i : Fin X.arity) : Measurable (fun z : RawSample D.N G.tree =>
      (z.1,fieldAlong (physicalRow D) G.level G.tree (G.labels i) 0 z.2)) :=
    measurable_fst.prodMk (Measurable.of_eval fun t =>
      (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels i) t).comp
        (measurable_const.prodMk measurable_snd))
  have hSpines : Measurable spines := (hSpine _).prodMk (hSpine _)
  change (rawLaw (physicalRow D) G.level G.tree).map
      (centeredNativePairObservationV1 D q o f ∘ spines) = μ
  rw [← Measure.map_map (measurable_centeredNativePairObservationV1 D q o f) hSpines]
  have hLaw := reservedPaidPair_observedSpines key M
  dsimp only at hLaw
  change (rawLaw (physicalRow D) G.level G.tree).map spines =
    centeredNativeSpineLawV1 D ⊗ₘ rowObservedPrefixKernel (physicalRow D) d 1 at hLaw
  rw [hLaw]
  rfl

end SKUpper.Route
