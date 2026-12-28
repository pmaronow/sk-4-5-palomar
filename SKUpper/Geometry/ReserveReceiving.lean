module
public import SKUpper.Geometry.ReserveLedger

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace SKUpper

theorem occupiedHull_mono_of_bounded {η μ : Measure Level} (h : η ≤ μ)
    (f : Level → ℝ) (hf : ∀ q, f q ∈ Icc (0 : ℝ) 1) :
    occupiedHull η f ⊆ occupiedHull μ f := by
  by_cases hη : η = 0
  · simp [occupiedHull, hη]
  have hμ : μ ≠ 0 := fun hz => hη (le_antisymm (hz ▸ h) bot_le)
  have : NeBot (ae η) := ae_neBot.mpr hη
  have hb (ν : Measure Level) : IsBoundedUnder (· ≥ ·) (ae ν) f :=
    ⟨0, ae_of_all _ fun q => (hf q).1⟩
  have ht (ν : Measure Level) : IsBoundedUnder (· ≤ ·) (ae ν) f :=
    ⟨1, ae_of_all _ fun q => (hf q).2⟩
  have hlo := essInf_antitone_measure h.absolutelyContinuous (hb μ) (ht η).isCoboundedUnder_flip
  have hhi := essSup_mono_measure' h (hb η).isCoboundedUnder_flip (ht μ)
  rw [occupiedHull, ite_eq_right hη, occupiedHull, ite_eq_right hμ]
  exact Icc_subset_Icc hlo hhi

theorem reserveOverlay_axis_width (D : Trial) (O : Overlay) (h : OverlayOn D O)
    (p : Set Level) (hp : p ∈ O.parts) (x y : Level) (hx : x ∈ p) (hy : y ∈ p)
    (hullx : (x : ℝ) ∈ O.cuts.physicalHull) :
    |(x : ℝ)-y| ≤ endpointWidth D.N ∧ |cdf D x-cdf D y| ≤ endpointWidth D.N := by
  obtain ⟨hPhysical,hCDF,_,_,_,hRef⟩ := h
  have hSame := (hRef.2.2.2.1 p hp x hx y hy).1
  let hull : Set Level := {q : Level | (q : ℝ) ∈ O.cuts.physicalHull}
  have help (f : Level → ℝ) (origin : ℝ) (cs : List OwnedInterval)
      (hcs : AxisMeshOn hull f origin (endpointWidth D.N) cs) (hf : Monotone f)
      (hGs : ∀ c ∈ cs, ownedLevels c ∈ O.generators) :
      |f x-f y| ≤ endpointWidth D.N := by
    have hCover := hcs.2.2.2.1
    have hIn : x ∈ listedParts (cs.map ownedLevels) := hCover.symm ▸ hullx
    simp only [listedParts, mem_iUnion] at hIn
    obtain ⟨s,hs,hxs⟩ := hIn
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
    have hys := (hSame (ownedLevels c) (hGs c hc)).mp hxs
    have hx' := reserve_owned_bounds hxs
    have hy' := reserve_owned_bounds hys
    have hW := (hcs.2.2.2.2.2.2 c hc).2.2.2.2
    exact abs_le.mpr ⟨by linarith [hf hx'.1, hf hy'.2], by linarith [hf hy'.1, hf hx'.2]⟩
  exact ⟨help (fun q => (q : ℝ)) O.physicalOrigin O.physicalMesh hPhysical
    (fun _ _ h => h) (fun c hc => by
      simp only [Overlay.generators, List.mem_append, List.mem_map]
      exact Or.inr ⟨c, Or.inl (Or.inl hc), rfl⟩),
    help (fun q : Level => cdf D q) O.cdfOrigin O.cdfMesh hCDF
      (fun _ _ h => Paper.parisiCDF_monotone D.profile.val h)
      (fun c hc => by
        simp only [Overlay.generators, List.mem_append, List.mem_map]
        exact Or.inr ⟨c, Or.inl (Or.inr hc), rfl⟩)⟩

theorem constructedMiddleReserveInput_domain
    (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData) (G : ReserveGrid)
    (O : Option Overlay) (gapDepth : ℕ) (varianceCost : ℝ)
    (hCert : MiddleReserveCertificate D K i C G (constructedMiddleReserveInput C G O gapDepth) varianceCost)
    (hA : MeasurableSet (middleNear D i K.far))
    (hFreeAtomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hGap : ∀ q ∈ C.retained, D.ρ/2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1)
    (hBins : ∀ q ∈ C.retained, ∃ j < gapDepth, q ∈ gapDyad D j)
    (hNone : O = none → (constructedMiddleReserveInput C G O gapDepth).measure = 0)
    (hOverlay : ∀ P, O = some P → P.cuts = C ∧ P.coreSources = reserveCores G ∧ OverlayOn D P) :
    ReserveOn D i K C G (constructedMiddleReserveInput C G O gapDepth) varianceCost := by
  let E := constructedMiddleReserveInput C G O gapDepth
  let A := middleNear D i K.far
  have hCut : CutInput D A C := hCert.1
  have hbase : C.ambient = (freeMeasure D).restrict A := hCut.2.1
  have hRet (q : Level) (hq : q ∈ C.retained) :
      q ∈ cdfBand D i ∩ freeSupport D ∩ physicalInterior := by
    rw [hCut.2.2.1] at hq
    exact ⟨⟨hq.1.1.1.1.1, hq.1.1.2⟩, hq.1.2⟩
  have hCopy := hCert
  obtain ⟨_,_,_,_,hMesh,_,_,_,hHeavy,_,_,_,_⟩ := hCopy
  have hEnds (j : Fin G.cells.length) (R : ReserveCore) (h : G.heavy j = some R) :
      StrictEnds (reserveCellAt G j) R.kept R.deferredEnds := by
    have H := hHeavy j
    dsimp only at H
    split_ifs at H with hh
    · obtain ⟨R', hr, hw, _⟩ := H
      have hEq : R' = R := Option.some.inj (hr.symm.trans h)
      simpa only [reserveCellAt, hEq] using hw.1.2.2.2.2.2.2.2.2.2.2.1
    · rw [H] at h
      contradiction
  have hkept := reserveGridKept_borel G
  have hfull : E.measure ≤ C.ambient := Measure.restrict_le_self.trans Measure.restrict_le_self
  have hPair := reserveCores_pairwise G hMesh.2.2.1 hEnds
  have hCov : reserveGridKept G ⊆ {q : Level | (q : ℝ) ∈ C.physicalHull} :=
    (reserveCores_inside G hEnds).trans_eq hMesh.2.2.2.1
  have hSmall : C.ambient ≤ freeMeasure D := by
    rw [hbase]
    exact Measure.restrict_le_self
  refine ⟨hCert, ?_, fun P hp => (hOverlay P hp).2.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCut.2.2.2.1, hCut.2.2.2.2.1,
    ?_, ?_, ?_, ?_, hNone, ?_⟩
  · change (C.ambient.restrict (reserveGridKept G)).restrict C.retained ≤ _
    have hsub : C.retained ⊆ cdfBand D i ∩ physicalInterior :=
      fun q hq => ⟨(hRet q hq).1.1, (hRet q hq).2⟩
    exact Measure.restrict_mono hsub (Measure.restrict_le_self.trans hSmall)
  · change ((C.ambient.restrict (reserveGridKept G)).restrict C.retained).restrict
      (C.retained ∩ reserveGridKept G) = (C.ambient.restrict (reserveGridKept G)).restrict C.retained
    rw [Measure.restrict_restrict C.retainedBorel, Measure.restrict_restrict (C.retainedBorel.inter hkept)]
    simp
  · exact fun q hq => ⟨hq.1, hRet q hq.1⟩
  · intro q
    exact le_antisymm ((hfull.trans hSmall) {q} |>.trans_eq (hFreeAtomless q)) bot_le
  · exact fun I _ => reserve_ownedLevels_measurable I
  · intro a b h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hPair a.val b.val a.isLt b.isLt hlt
    · exact (List.pairwise_iff_getElem.mp hPair b.val a.val b.isLt a.isLt hgt).symm
  · exact fun _ hq => hq.2
  · change C.ambient univ < ⊤
    rw [hbase]
    let := freeMeasure_finite_reserve D
    exact measure_lt_top _ _
  · change C.ambient.restrict (closure (cdfBand D i)) = C.ambient
    rw [hbase]
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hA] with q hq
    exact subset_closure hq.1.1
  · change occupiedHull E.measure (fun q => (q : ℝ)) ⊆ C.physicalHull
    rw [hCut.2.2.2.1]
    exact occupiedHull_mono_of_bounded hfull (fun q => (q : ℝ)) (fun q => q.property)
  · change occupiedHull E.measure (expectedSelfOverlap D) ⊆ C.meanHull
    rw [hCut.2.2.2.2.1]
    exact occupiedHull_mono_of_bounded hfull (expectedSelfOverlap D) (fun q =>
      QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q)
  · exact fun q hq => hBins q hq.1
  · exact fun q hq => hGap q hq.1
  · intro P hP
    obtain ⟨hPc,hPk,hPo⟩ := hOverlay P hP
    refine ⟨hPc,hPo,?_,?_,?_⟩
    · intro I hI
      rwa [hPk]
    · intro q hq
      rw [hPo.2.2.2.2.2.2.1, hPc]
      exact Or.inl (Or.inr (hCov hq.2))
    · intro p hp x hxp y hyp hx _
      exact reserveOverlay_axis_width D P hPo p hp x y hxp hyp (hPc ▸ hCov hx.2)

end SKUpper
