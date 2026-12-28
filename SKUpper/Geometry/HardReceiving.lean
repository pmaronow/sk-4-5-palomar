module
public import SKUpper.Geometry.CutInputs
public import SKUpper.Geometry.FirstBranch
public import SKUpper.Geometry.Hierarchy
public import SKUpper.Geometry.Overlay

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace SKUpper.Geometry

theorem retainedIncreasing_le (D : Trial) (μ : Profile D.s) (C : CutData) :
    retainedIncreasing D μ C ≤ (freeMeasure D).restrict C.retained := by
  rw [← retained_branches D μ C]
  intro s
  rw [Measure.add_apply]
  exact le_add_self

theorem retainedIncreasing_atomless (D : Trial) (μ : Profile D.s) (C : CutData)
    [NullSingletonClass (freeMeasure D)] (q : Level) : retainedIncreasing D μ C {q} = 0 := by
  have h := (retainedIncreasing_le D μ C).trans Measure.restrict_le_self
  exact le_antisymm ((h {q}).trans_eq (measure_singleton q)) bot_le

theorem hardFreeRank_inverse (ranks : SKPortable.AtomlessQuantileOrderStatement)
    (D : Trial) [NullSingletonClass (freeMeasure D)] {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    cdf D (freeQuantile D w) - D.s = w := by
  have hw' : w ∈ Ioo 0 ((freeMeasure D).real univ) := by
    rwa [freeMeasure_real_univ_reserve]
  have hi := (ranks (freeMeasure D) (freeMeasure_univ_lt_top D)
    (fun _ => measure_singleton _) ).1 w hw'
  change (freeMeasure D).real (Iic (SKPortable.restrictedQuantile (freeMeasure D) w)) = w at hi
  rw [← freeQuantile_eq_restrictedQuantile D hw] at hi
  have hc := QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s
    (freeQuantile D w : ℝ) ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
    D.profile.property (freeQuantile D w).property
  exact hc.symm.trans hi

theorem hardFinalCarrier_eq_rankImage (ranks : SKPortable.AtomlessQuantileOrderStatement)
    (D : Trial) (μ : Profile D.s) (h : Hierarchy) [NullSingletonClass (freeMeasure D)] :
    hardFinalCarrier D μ h = freeQuantile D '' hardFinalRanks D μ h := by
  ext q
  constructor
  · rintro ⟨⟨hr, hw, hi, hq⟩, hk⟩
    exact ⟨cdf D q - D.s, ⟨hw, hi, hq.symm ▸ hr, hq.symm ▸ hk⟩, hq⟩
  · rintro ⟨w, ⟨hw, hi, hr, hk⟩, rfl⟩
    have hInv := hardFreeRank_inverse ranks D hw
    exact ⟨⟨hr, hInv.symm ▸ hw, hInv.symm ▸ hi, congrArg (freeQuantile D) hInv⟩, hk⟩

def buildHardHierarchyV2 (cutter : SKPortable.EndWindowCutterStatement)
    (windows : SKPortable.RankWindowLawStatement) (D : Trial) (μ : Profile D.s)
    (K : Constants D.β) (i : ℕ) (analytic : BandCutAnalyticInput D K i)
    (hρ : 0 < D.ρ) [NullSingletonClass (freeMeasure D)] : Hierarchy :=
  let C := buildTrialBandCuts D K i false analytic
  letI := retainedIncreasing_finite D μ C
  buildHardTrialHierarchy cutter windows D μ K i C (hardFirstParentIndices D μ C)
    (retainedIncreasing_atomless D μ C) (bottomWidth_pos D hρ) (bandScale_pos D hρ)
    (bandValue_pos D i)

def hardExtractionInputV2 (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (saved : Option Overlay) : ExtractionInput :=
  hardExtractionInput D μ h (hardFinalCarrier_measurable D μ h) saved (gapDepthV2 D)

def HardHierarchyCertificateV2 (cutter : SKPortable.EndWindowCutterStatement)
    (windows : SKPortable.RankWindowLawStatement) (D : Trial) (μ : Profile D.s)
    (K : Constants D.β) (i : ℕ) (analytic : BandCutAnalyticInput D K i)
    (hρ : 0 < D.ρ) [NullSingletonClass (freeMeasure D)]
    (h : Hierarchy) (saved : Option Overlay) (E : ExtractionInput) : Prop :=
  h = buildHardHierarchyV2 cutter windows D μ K i analytic hρ ∧
    E = hardExtractionInputV2 D μ h saved

theorem buildHardHierarchyV2_paidOn (cutter : SKPortable.EndWindowCutterStatement)
    (windows : SKPortable.RankWindowLawStatement) (D : Trial) (μ : Profile D.s)
    (K : Constants D.β) (i : ℕ) (analytic : BandCutAnalyticInput D K i)
    (hρ : 0 < D.ρ) [NullSingletonClass (freeMeasure D)] :
    let C := buildTrialBandCuts D K i false analytic
    let h := buildHardHierarchyV2 cutter windows D μ K i analytic hρ
    PaidOn (retainedIncreasing D μ C) (listedParts (h.bottom.map (finalCore h)))
      h.paidPieces h.charged := by
  let C := buildTrialBandCuts D K i false analytic
  let _ := retainedIncreasing_finite D μ C
  exact buildHardTrialHierarchy_paidOn cutter windows D μ K i C (hardFirstParentIndices D μ C)
    (retainedIncreasing_atomless D μ C) (bottomWidth_pos D hρ) (bandScale_pos D hρ)
    (bandValue_pos D i)

theorem hardExtractionInputV2_zero (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (saved : Option Overlay) (precision : ℝ) (hz : (hardExtractionInputV2 D μ h saved).measure = 0) :
    extractIndexedV2 D (hardExtractionInputV2 D μ h saved) precision =
      ⟨0, exteriorDepth D.N precision, saved, []⟩ :=
  extractIndexedV2_of_measure_zero hz

theorem hardFinalRanks_borel (D : Trial) (μ : Profile D.s) (h : Hierarchy) :
    MeasurableSet (hardFinalRanks D μ h) := by
  let inc : Set ℕ := {j | increasingBlock (atProfile D μ) j}
  let idx := fun w : ℝ => ⌊w / endpointWidth D.N⌋₊
  have hidx : Measurable idx := Nat.measurable_floor.comp (measurable_id.div_const _)
  have hq : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hKeep : MeasurableSet (listedParts (h.bottom.map (finalCore h))) := by
    apply listedParts_borel
    intro p hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact reserve_ownedLevels_measurable (finalInterval h c)
  have hm := (measurableSet_Ioo (a := (0 : ℝ)) (b := 1-D.s)).inter ((hidx (Set.to_countable inc).measurableSet).inter
    ((hq h.cuts.retainedBorel).inter (hq hKeep)))
  convert hm using 1
  ext w
  simp [hardFinalRanks, inc, idx]

theorem hardFinalMeasure_map_rank (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (saved : Option Overlay) :
    (hardExtractionInputV2 D μ h saved).measure =
      (volume.restrict (hardFinalRanks D μ h)).map (freeQuantile D) := by
  let inc : Set ℕ := {j | increasingBlock (atProfile D μ) j}
  let idx := fun w : ℝ => ⌊w / endpointWidth D.N⌋₊
  let f := freeQuantile D
  let mask := idx ⁻¹' inc ∩ f ⁻¹' h.cuts.retained
  let kept := listedParts (h.bottom.map (finalCore h))
  have hidx : Measurable idx := Nat.measurable_floor.comp (measurable_id.div_const _)
  have hq : Measurable f :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hKeep : MeasurableSet kept := by
    apply listedParts_borel
    intro p hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact reserve_ownedLevels_measurable (finalInterval h c)
  have hMask : MeasurableSet mask :=
    (hidx (Set.to_countable inc).measurableSet).inter (hq h.cuts.retainedBorel)
  change (((volume.restrict (Ioo 0 (1-D.s))).restrict mask).map f).restrict kept = _
  rw [Measure.restrict_map hq hKeep, Measure.restrict_restrict (hq hKeep),
    Measure.restrict_restrict ((hq hKeep).inter hMask)]
  congr 2
  ext w
  simp only [mem_inter_iff, hardFinalRanks, mem_ofPred_eq, mask, inc, idx, f, kept, mem_preimage]
  tauto

theorem hardExtractionInputV2_carried (ranks : SKPortable.AtomlessQuantileOrderStatement)
    (D : Trial) (μ : Profile D.s) (h : Hierarchy) (saved : Option Overlay)
    [NullSingletonClass (freeMeasure D)] :
    let E := hardExtractionInputV2 D μ h saved
    E.measure.restrict E.carrier = E.measure := by
  change (hardExtractionInputV2 D μ h saved).measure.restrict (hardFinalCarrier D μ h) = _
  rw [hardFinalMeasure_map_rank]
  apply Measure.restrict_eq_self_of_ae_mem
  have hn : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  apply (ae_map_iff hn.aemeasurable (p := fun q => q ∈ hardFinalCarrier D μ h)
    (hardFinalCarrier_measurable D μ h)).2
  filter_upwards [ae_restrict_mem (μ := volume) (hardFinalRanks_borel D μ h)] with w hw
  rw [hardFinalCarrier_eq_rankImage ranks D μ h]
  exact mem_image_of_mem _ hw

theorem buildHardHierarchyV2_conserves_band (cutter : SKPortable.EndWindowCutterStatement)
    (windows : SKPortable.RankWindowLawStatement) (D : Trial) (μ : Profile D.s)
    (K : Constants D.β) (i : ℕ) (analytic : BandCutAnalyticInput D K i)
    (hρ : 0 < D.ρ) (saved : Option Overlay) [NullSingletonClass (freeMeasure D)] :
    let C := buildTrialBandCuts D K i false analytic
    let h := buildHardHierarchyV2 cutter windows D μ K i analytic hρ
    let E := hardExtractionInputV2 D μ h saved
    cutOmitted D C + retainedConstant D μ C + h.charged + E.measure =
      (freeMeasure D).restrict (cdfBand D i) := by
  let C := buildTrialBandCuts D K i false analytic
  let h := buildHardHierarchyV2 cutter windows D μ K i analytic hρ
  let E := hardExtractionInputV2 D μ h saved
  have hC := buildTrialBandCuts_v2 D K i false analytic
  have hp := buildHardHierarchyV2_paidOn cutter windows D μ K i analytic hρ
  change cutOmitted D C + retainedConstant D μ C + h.charged + E.measure = _
  have he : h.charged + E.measure = retainedIncreasing D μ C := hp.2.2.2.2
  rw [add_assoc (cutOmitted D C + retainedConstant D μ C), he, add_assoc,
    retained_branches, hC.conserve, hC.domain_eq]

def hardExtractionInputOnHullV2 (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (hhull : h.cuts.physicalHull = occupiedHull h.cuts.ambient (fun q => (q : ℝ)))
    (saved : Option Overlay) : ExtractionInput :=
  extractionInputOnHull (hardExtractionInputV2 D μ h saved)
    (extractionPhysicalHull_closed h.cuts hhull).measurableSet

theorem hardExtractionInputOnHullV2_same_test (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (hhull : h.cuts.physicalHull = occupiedHull h.cuts.ambient (fun q => (q : ℝ)))
    (saved : Option Overlay) (precision : ℝ) :
    extractIndexedV2 D (hardExtractionInputOnHullV2 D μ h hhull saved) precision =
      extractIndexedV2 D (hardExtractionInputV2 D μ h saved) precision :=
  extractIndexedV2_onHull D _ _ precision

theorem hardExtractionInputOnHullV2_domain (ranks : SKPortable.AtomlessQuantileOrderStatement)
    (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ) (h : Hierarchy)
    (saved : Option Overlay) [NullSingletonClass (freeMeasure D)]
    (hCut : CutInputV2 D K i false h.cuts) (hTrace : HierarchyOn D μ h h.cuts)
    (hGap : ∀ q ∈ h.cuts.retained, D.ρ/2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1)
    (hNone : saved = none → (hardExtractionInputV2 D μ h saved).measure = 0)
    (hSaved : ∀ O, saved = some O → OverlayOnV2 D h.cuts (hierarchySources h) 0 0 O) :
    ExtractionDomainV2 D
      (hardExtractionInputOnHullV2 D μ h hCut.toCutInput.2.2.2.1 saved)
      i (hierarchySources h) 0 0 := by
  let C := h.cuts
  let E := hardExtractionInputV2 D μ h saved
  let F := hardExtractionInputOnHullV2 D μ h hCut.toCutInput.2.2.2.1 saved
  have hC := hCut.toCutInput
  have hB : E.measure ≤ (freeMeasure D).restrict C.retained :=
    Measure.restrict_le_self.trans (retainedIncreasing_le D μ C)
  have hRet : C.retained ⊆ bandAmbientSet D K i false ∩ freeSupport D ∩ physicalInterior := by
    rw [hC.2.2.1]
    exact Set.sdiff_subset
  have hElig : C.retained ⊆ cdfBand D i ∩ freeSupport D ∩ physicalInterior :=
    hRet.trans (fun _ hx => ⟨⟨bandAmbientSet_subset D K i false hx.1.1, hx.1.2⟩, hx.2⟩)
  have hdom : E.measure ≤ C.ambient := by
    rw [hC.2.1]
    exact hB.trans (Measure.restrict_mono (fun _ hq => (hRet hq).1.1) le_rfl)
  have hRetBand : C.retained ⊆ cdfBand D i ∩ physicalInterior :=
    fun _ hq => ⟨(hElig hq).1.1, (hElig hq).2⟩
  have hwide : E.measure ≤ (freeMeasure D).restrict (cdfBand D i ∩ physicalInterior) :=
    hB.trans (Measure.restrict_mono hRetBand le_rfl)
  have hphys : occupiedHull E.measure (fun q => (q : ℝ)) ⊆ C.physicalHull := by
    rw [hC.2.2.2.1]
    exact occupiedHull_mono_of_bounded hdom _ (fun q => q.property)
  have hmean : occupiedHull E.measure (expectedSelfOverlap D) ⊆ C.meanHull := by
    rw [hC.2.2.2.2.1]
    exact occupiedHull_mono_of_bounded hdom _ (fun q =>
      QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q)
  have hFin : C.ambient univ < ⊤ := by
    rw [hC.2.1]
    exact ((Measure.restrict_le_self : (freeMeasure D).restrict _ ≤ freeMeasure D) univ).trans_lt
      (freeMeasure_univ_lt_top D)
  have hClosed : C.ambient.restrict (closure (cdfBand D i)) = C.ambient := by
    rw [hC.2.1, Measure.restrict_restrict isClosed_closure.measurableSet]
    rw [inter_eq_right.mpr ((bandAmbientSet_subset D K i false).trans subset_closure)]
  have hR : ∀ q ∈ F.carrier, q ∈ C.retained := fun _ hq => hq.1.1.1
  have hb : F.measure.restrict F.carrier = F.measure :=
    extractionInputOnHull_carried E _ (hardExtractionInputV2_carried ranks D μ h saved) hphys
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOrd, hBottom, _, _, _, _⟩ := hTrace
  change ExtractionDomainV2 D F i (hierarchySources h) 0 0
  refine ⟨hwide, hb, fun q hq => hElig (hR q hq), rfl, ?_, ?_,
    fun I _ => reserve_ownedLevels_measurable I, ?_, ?_, hFin, hClosed, hC.2.2.2.1,
    hC.2.2.2.2.1, hphys, hmean, fun q hq => hGap q (hR q hq), hNone, ?_⟩
  · intro I hI
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hI
    have hi : finalCore h c ∈ h.bottom.map (finalCore h) := List.mem_map_of_mem hc
    refine ⟨Set.nonempty_iff_ne_empty.mpr (hOrd.1 _ hi).1, ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨path, hp, _, hLast, _, _⟩ := hBottom j c hj
    unfold hierarchySources
    apply List.mem_flatMap.mpr
    refine ⟨path, hp, ?_⟩
    simp only [hLast]
    by_cases hguard : h.guardBottom = true
    · rw [finalInterval, ite_eq_left hguard]
      cases c.guarded <;> simp
    · simp [finalInterval, hguard]
  · intro q
    exact le_antisymm ((hB.trans Measure.restrict_le_self) {q} |>.trans_eq (measure_singleton q)) bot_le
  · intro a b hn
    have ha : a.val < (h.bottom.map (finalInterval h)).length := a.isLt
    have hb : b.val < (h.bottom.map (finalInterval h)).length := b.isLt
    let a' : Fin (h.bottom.map (finalCore h)).length :=
      ⟨a.val, by simpa only [List.length_map] using ha⟩
    let b' : Fin (h.bottom.map (finalCore h)).length :=
      ⟨b.val, by simpa only [List.length_map] using hb⟩
    have hne : a' ≠ b' := fun he => hn (Fin.ext (congrArg (fun j => j.val) he))
    change Disjoint (ownedLevels (h.bottom.map (finalInterval h))[a.val])
      (ownedLevels (h.bottom.map (finalInterval h))[b.val])
    simpa only [a', b', List.getElem_map, finalCore] using hOrd.2.1 a' b' hne
  · intro q hq
    show q ∈ listedParts ((h.bottom.map (finalInterval h)).map ownedLevels)
    rw [List.map_map]
    exact hq.1.2
  · intro O ho
    have hh := hSaved O ho
    have hOn : OverlayOn D O := hh.2.2.2.2.2.2.2
    have hHull : ∀ q ∈ F.carrier, q ∈ extractionPhysicalHull O.cuts := by
      intro q hq
      rw [hh.1]
      exact hq.2
    refine ⟨hh, ?_, ?_⟩
    · intro q hq
      rw [hOn.2.2.2.2.2.2.1]
      exact Or.inl (Or.inr (hHull q hq))
    · intro p hp x hx y hy hxf _
      exact overlay_part_widths D O hOn p hp x hx y hy (hHull x hxf)

end SKUpper.Geometry
