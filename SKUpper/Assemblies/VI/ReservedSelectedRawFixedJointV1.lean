module
public import SKUpper.Assemblies.VI.ReservedRawFixedJointSeedV1
public import SKUpper.Assemblies.VI.ReservedProtectedSpineSidesV1
public import SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
import all SKUpper.Marked.SubdivisionObserved
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked

namespace SKUpper.Route

abbrev RawFixedJointSample (D : Trial) := Sample D × (Configuration D.N × Configuration D.N)

def rawFixedJointArmPair (D : Trial) (q : Level) :
    Kernel (RowEntrance D.N) (Configuration D.N × Configuration D.N) :=
  rowTerminalFromV3 (physicalRow D) q ×ₖ rowTerminalFromV3 (physicalRow D) q

instance rawFixedJointArmPair_markov (D : Trial) (q : Level) : IsMarkovKernel (rawFixedJointArmPair D q) := by
  let _ := rowTerminalFromV3_markov (physicalRow D) (physicalSourceRow_admissible D) q
  unfold rawFixedJointArmPair
  infer_instance

def rawFixedJointModelLaw (D : Trial) (q : Level) : Measure (RawFixedJointSample D) :=
  physicalLaw D ⊗ₘ (rawFixedJointArmPair D q).comap
    (physicalLawForkEntrance D q) (measurable_physicalLawForkEntrance D q)

instance rawFixedJointModelLaw_probability (D : Trial) (q : Level) :
    IsProbabilityMeasure (rawFixedJointModelLaw D q) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  unfold rawFixedJointModelLaw
  infer_instance

theorem rawFixedJointModelLaw_map_fst (D : Trial) (q : Level) :
    (rawFixedJointModelLaw D q).map Prod.fst = physicalLaw D := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  unfold rawFixedJointModelLaw
  exact Measure.fst_compProd _ _

def rawFixedJointModelRead (D : Trial) (q o f : Level) (x : RawFixedJointSample D) : RawFixedJointRecord D :=
  (intactStemPhysicalRead D q o f x.1, x.2)

theorem measurable_rawFixedJointModelRead (D : Trial) (q o f : Level) :
    Measurable (rawFixedJointModelRead D q o f) := (measurable_intactStemPhysicalRead D q o f).prodMap measurable_id

set_option backward.isDefEq.respectTransparency false in

theorem rawFixedJointModelRead_law {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {p q o f : Level} (hqo : q ≤ o)
    (G : OriginalTree 4) (seed : IsProtectedOriginal p q G) :
    (rawLaw (physicalRow D) G.level G.tree).map (rawFixedJointRead D G 0 2 3 q o f) =
      (rawFixedJointModelLaw D q).map (rawFixedJointModelRead D q o f) := by
  let R := physicalRow D
  let κ := rawFixedJointArmPair D q
  let path := fun z : RawSample D.N G.tree => (z.1,fieldAlong R G.level G.tree (G.labels 0) 0 z.2)
  let read := fun z : ObservedPrefixState D.N => (((z.1,z.2 q),z.2 o),z.2 f)
  let entrance := fun z : IntactStemRecord D => z.1.1
  have hEntrance : Measurable entrance := measurable_fst.fst
  let B := κ.comap entrance hEntrance
  let ν := (rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))
  let phys := intactStemPhysicalRead D q o f
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  let _ : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 D.N R (physicalSourceRow_admissible D)).1
  let _ := rowObservedPrefixKernel_markov R (physicalSourceRow_admissible D) 0 1 (by norm_num)
  let _ : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (((rowObservedPrefixKernel R 0 1).comap
      (fun g => (g,0)) (measurable_id.prodMk measurable_const)) ∘ₘ rowRoot R)
    infer_instance
  have hPath : Measurable path := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R G.level G.tree (G.labels 0) t).comp
      (measurable_const.prodMk measurable_snd))
  have hEval (t : Level) : Measurable (fun s : ObservedPrefixState D.N => s.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hRead : Measurable read := ((measurable_fst.prodMk (hEval q)).prodMk (hEval o)).prodMk (hEval f)
  have hPhys : Measurable phys := measurable_intactStemPhysicalRead D q o f
  have hMarginal : ν.map read = (physicalLaw D).map phys := by
    have h := intactStemJointLaw domain G 0 hqo (f := f)
    change (rawLaw R G.level G.tree).map (read ∘ path) = _ at h
    rw [← Measure.map_map hRead hPath, rawLaw_map_observedSpine R (physicalSourceRow_admissible D)
      G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 G.tree (G.labels 0)] at h
    exact h
  let readBoth := fun z : RawSample D.N G.tree =>
    (path z,(spinAt (G.labels 2) z.2,spinAt (G.labels 3) z.2))
  have hBoth : Measurable readBoth := hPath.prodMk
    (((measurable_observationLeafSpin G.tree (G.labels 2)).prodMk
      (measurable_observationLeafSpin G.tree (G.labels 3))).comp measurable_snd)
  change (rawLaw R G.level G.tree).map (Prod.map read id ∘ readBoth) = _
  rw [← Measure.map_map (hRead.prodMap measurable_id) hBoth]
  have hPair : (rawLaw R G.level G.tree).map readBoth = ν ⊗ₘ B.comap read hRead :=
    protectedSeed_spineSideLaw seed
  rw [hPair, Subdivision.map_compProd_comap_first ν read hRead B, hMarginal]
  exact (Subdivision.map_compProd_comap_first (physicalLaw D) phys hPhys B).symm

private theorem rawFixedJointPayoff_physical (D : Trial) (a : ℝ) (q o f : Level)
    (x : RawFixedJointSample D) :
    rawFixedJointPayoff D a q o f (rawFixedJointModelRead D q o f x) =
      (rawFixedJointExterior D a q o (rawFixedJointModelRead D q o q x), centeredSelf D f x.1) := by
  refine Prod.ext rfl ?_
  change enteringSelf D f (physicalLawForkEntrance D q x.1).1 (physicalLawForkEntrance D f x.1).2 -
    expectedSelfOverlap D f = centeredSelf D f x.1
  rw [show (physicalLawForkEntrance D q x.1).1 = (physicalLawForkEntrance D f x.1).1 from rfl,
    enteringSelf_physicalLawForkEntrance D f x.1]
  rfl

set_option backward.isDefEq.respectTransparency false in

theorem selectedRawFixedJoint_of_onStem
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) (hPrefix : key.freshPart = .prefix)
    (hMeet : ∀ y ∈ P.native.occupied, let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (hOriginal : ∀ anchor ∈ P.native.occupied,
      ∀ y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor,
      reservedOriginalMeetV2 key (P.native.source y) = reservedOriginalMeetV2 key (P.native.source anchor)) :
    ReservedJointPrefixV2 P := by
  intro anchor hAnchor
  let p := if key.tied then anchor.1.2 else anchor.1.1
  let q := anchor.1.2
  let o := reservedOriginalMeetV2 key (P.native.source anchor)
  have hExterior := (paired.ordered _ (P.occupied_subset hAnchor).1).2.1.le
  have hqp : q ≤ p := by cases h : key.tied <;> simp [p,q,h,hExterior]
  let antitone := (protectedSchedule_antitone_iff p q).2 hqp
  let G : OriginalTree 4 := ⟨3, protectedTree, protectedSchedule p q, ⟨antitone,rfl,rfl⟩, protectedLabels⟩
  have hG : IsProtectedOriginal p q G := ⟨antitone,rfl⟩
  obtain ⟨hOrder, _, _⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hAnchor
  change o = q ∨ key.tied = false ∧ o = anchor.1.1 at hOrder
  have hqo : q ≤ o := by
    rcases hOrder with hq | ⟨_, hp⟩
    · rw [hq]
    · rw [hp]
      exact hExterior
  let Ω : ReservedMeasuredTypeV2 := ⟨RawFixedJointSample D, inferInstance⟩
  let Q : ProbabilityMeasure Ω.carrier := ⟨rawFixedJointModelLaw D q, inferInstance⟩
  let sample : Ω.carrier → Sample D := Prod.fst
  let Z : Ω.carrier → ℝ := fun x => rawFixedJointExterior D a q o (rawFixedJointModelRead D q o q x)
  have hSample : Measurable sample := measurable_fst
  have hSampleLaw : (Q : Measure Ω.carrier).map sample = physicalLaw D := rawFixedJointModelLaw_map_fst D q
  have hZ : Measurable Z :=
    (measurable_rawFixedJointExterior D a q o).comp (measurable_rawFixedJointModelRead D q o q)
  have hPair (y : key.Labels) (hy : y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor) :
      (P.native.paying.testLaw y).map Prod.snd = (Q : Measure Ω.carrier).map
        (fun x => (Z x, centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x))) := by
    let f := freeQuantile D (y.2 P.native.slot)
    have hExteriorEq : y.1 = anchor.1 := hy.2.1
    have hSeed : IsProtectedOriginal (if key.tied then y.1.2 else y.1.1) y.1.2 G := by
      rw [hExteriorEq]
      exact hG
    have he := selectedRawFixedJointPair_to_seed P hPrefix hy.1 (hMeet y hy.1) G hSeed
    dsimp only at he
    rw [hExteriorEq, hOriginal anchor hAnchor y hy] at he
    change (P.native.paying.testLaw y).map Prod.snd =
      (rawLaw (physicalRow D) G.level G.tree).map
        (rawFixedJointPayoff D a q o f ∘ rawFixedJointRead D G 0 2 3 q o f) at he
    rw [he, ← Measure.map_map (measurable_rawFixedJointPayoff D a q o f)
      (measurable_rawFixedJointRead D G 0 2 3 q o f), rawFixedJointModelRead_law domain hqo G hG,
      Measure.map_map (measurable_rawFixedJointPayoff D a q o f) (measurable_rawFixedJointModelRead D q o f)]
    exact congrArg ((rawFixedJointModelLaw D q).map) (funext (rawFixedJointPayoff_physical D a q o f))
  have hAnchorFiber : anchor ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor :=
    ⟨hAnchor, rfl, fun _ _ => rfl⟩
  have hZLaw : (Q : Measure Ω.carrier).map Z = (P.native.paying.testLaw anchor).map (fun x => x.2.1) := by
    have hSelf : Measurable (centeredSelf D (freeQuantile D (anchor.2 P.native.slot))) :=
      (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
        (oldTimeBound D) _).sub_const _
    have hReadPair : Measurable (fun x : Ω.carrier => (Z x, centeredSelf D
        (freeQuantile D (anchor.2 P.native.slot)) (sample x))) :=
      hZ.prodMk (hSelf.comp hSample)
    have he := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map Prod.fst) (hPair anchor hAnchorFiber)
    change (((P.native.paying.testLaw anchor).map Prod.snd).map Prod.fst) =
      (((Q : Measure Ω.carrier).map (fun x => (Z x, centeredSelf D
        (freeQuantile D (anchor.2 P.native.slot)) (sample x)))).map Prod.fst) at he
    rw [Measure.map_map measurable_fst measurable_snd, Measure.map_map measurable_fst hReadPair] at he
    exact he.symm
  refine ⟨Ω, Q, sample, sample, Z, hSample, hSampleLaw, hSample, hSampleLaw, hZ, fun _ => hZLaw, ?_⟩
  intro y hy
  have hy' : y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor :=
    ⟨hy.1, hy.2.1 rfl, hy.2.2⟩
  simpa only [ite_true] using hPair y hy'

theorem selectedRawFixedJoint_of_onStem_at_preset
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) (hPrefix : key.freshPart = .prefix)
    (hMeet : ∀ y ∈ P.native.occupied, let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (later : Bool)
    (hPreset : ∀ y ∈ P.native.occupied, reservedOriginalMeetV2 key (P.native.source y) =
      if later then y.1.1 else y.1.2) :
    ReservedJointPrefixV2 P := by
  apply selectedRawFixedJoint_of_onStem domain P hPrefix hMeet
  intro anchor hAnchor y hy
  rw [hPreset y hy.1, hPreset anchor hAnchor, hy.2.1]

end SKUpper.Route
