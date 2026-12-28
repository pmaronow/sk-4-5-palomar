module
public import SKUpper.Geometry.CutInputs
public import SKUpper.Geometry.Extraction
public import SKUpper.Geometry.ReserveReceiving

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace SKUpper

structure MiddleReserveRankInputs : Prop where
  cutter : SKPortable.EndWindowCutterStatement
  windows : SKPortable.RankWindowLawStatement
  ranks : SKPortable.IntervalRestrictionRanksStatement
  slices : SKPortable.IntervalRestrictionSliceStatement

theorem middleReserveMass_pos (D : Trial) (K : Constants D.β) (i : ℕ) (hρ : 0 < D.ρ) :
    0 < reserveMass K.middleFraction (bandScale D.N D.ρ)
      (bandValue D.s i) (bottomWidth D.N D.ρ) := by
  have hc : 0 < K.middleFraction := K.positive.2.2.2.2.2.2.2.1
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hT : 0 < endpointWidth D.N := Real.rpow_pos_of_pos hN _
  have hu : 0 < bandScale D.N D.ρ := div_pos (pow_pos hT 2) (mul_pos (by norm_num) hρ)
  exact div_pos (mul_pos hc hu) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

def buildMiddleReserveGridV2 (R : MiddleReserveRankInputs)
    (D : Trial) (K : Constants D.β) (i : ℕ) (band : Geometry.BandCutAnalyticInput D K i)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hρ : 0 < D.ρ) :
    ReserveGrid :=
  middleReserveGrid R.cutter R.windows R.ranks D K i band.coordinate.monotone.measurable
    band.coordinate.monotone atomless (lt_min (Geometry.bandValue_pos D i) band.bottomPositive)
    (middleReserveMass_pos D K i hρ)

def middleReserveInputV2 (D : Trial) (C : CutData) (G : ReserveGrid) (saved : Option Overlay) :
    ExtractionInput :=
  constructedMiddleReserveInput C G saved (gapDepthV2 D)

private theorem reserveLegacyGapCover (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (hlo : D.ρ / 2 ≤ multiplierGap D q) (hhi : multiplierGap D q ≤ 1) :
    ∃ g < gapDepthV2 D + 1, q ∈ gapDyad D g := by
  obtain ⟨g, hgl, hgu⟩ := exists_nat_pow_near_of_lt_one ((half_pos hρ).trans_le hlo) hhi
    (by norm_num : 0 < (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow] at hgl hgu
  have hg : g < gapDepthV2 D + 1 := by
    by_contra! hg
    have hpow := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
      (show gapDepthV2 D < g by omega)
    have hl := inv_strictAnti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
    exact (not_lt_of_ge hlo) (hgu.trans_lt (hl.trans_le (gapDepthV2_lower hρ)))
  exact ⟨g, hg, hgl, hgu⟩

theorem middleReserveCores_nonempty
    {D : Trial} {K : Constants D.β} {i : ℕ} {C : CutData} {G : ReserveGrid}
    {E : ExtractionInput} {price : ℝ} (h : MiddleReserveCertificate D K i C G E price) :
    ∀ I ∈ reserveCores G, (ownedLevels I).Nonempty := by
  obtain ⟨_, _, _, _, _, _, _, _, hrows, _, _, _, _⟩ := h
  intro I hI
  obtain ⟨j, W, hW, rfl⟩ := (reserveCores_mem G I).mp hI
  have hrow := hrows j
  dsimp only at hrow
  split_ifs at hrow with hh
  · obtain ⟨W', hw', hwin, _⟩ := hrow
    have he : W' = W := Option.some.inj (hw'.symm.trans hW)
    subst W'
    obtain ⟨_, hmass, _, _, _, _, _, _, _, _, _, hkept, _⟩ := hwin.1
    exact nonempty_of_measureReal_ne_zero (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hmass) hkept))
  · rw [hrow] at hW
    contradiction

theorem middleReserveInputV2_domain
    (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData) (G : ReserveGrid)
    (saved : Option Overlay) (physicalOrigin cdfOrigin price : ℝ)
    (cert : MiddleReserveCertificate D K i C G (middleReserveInputV2 D C G saved) price)
    (hA : MeasurableSet (middleNear D i K.far))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hρ : 0 < D.ρ)
    (hGap : ∀ q ∈ C.retained, D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1)
    (hNone : saved = none → (middleReserveInputV2 D C G saved).measure = 0)
    (hSaved : ∀ O, saved = some O → OverlayOnV2 D C (reserveCores G) physicalOrigin cdfOrigin O) :
    ExtractionDomainV2 D (middleReserveInputV2 D C G saved) i (reserveCores G)
      physicalOrigin cdfOrigin := by

  have hOld := (constructedMiddleReserveInput_domain D K i C G saved (gapDepthV2 D + 1) price
    cert hA atomless hGap (fun q hq => reserveLegacyGapCover D hρ q (hGap q hq).1 (hGap q hq).2)
    hNone (fun O ho => by
      obtain ⟨hc, hs, _, _, _, _, _, hO⟩ := hSaved O ho
      exact ⟨hc, hs, hO⟩)).2.1
  obtain ⟨hη, hcar, hEligible, ha, hb, hdisj, hcov, hfin, hClosed, hp, hm, hph, hmh, _, hg, hn, hO⟩ := hOld
  refine ⟨hη, hcar, fun q hq => (hEligible hq).2, rfl, ?_, ha, hb, hdisj, hcov, hfin, hClosed,
    hp, hm, hph, hmh, hg, hn, ?_⟩
  · intro I hI
    exact ⟨middleReserveCores_nonempty cert I hI, hI⟩
  · intro O ho
    exact ⟨hSaved O ho, (hO O ho).2.2.2⟩

structure MiddleReserveV2 where
  grid : ReserveGrid
  input : ExtractionInput
  test : IndexedTest

def buildMiddleReserveV2 (R : MiddleReserveRankInputs)
    (D : Trial) (K : Constants D.β) (i : ℕ) (band : Geometry.BandCutAnalyticInput D K i)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hρ : 0 < D.ρ)
    (saved : Option Overlay) (precision : ℝ) : MiddleReserveV2 :=
  let C := Geometry.buildTrialBandCuts D K i true band
  let G := buildMiddleReserveGridV2 R D K i band atomless hρ
  let E := middleReserveInputV2 D C G saved
  ⟨G, E, extractIndexedV2 D E precision⟩

theorem buildMiddleReserveV2_on (R : MiddleReserveRankInputs)
    (D : Trial) (K : Constants D.β) (i : ℕ) (band : Geometry.BandCutAnalyticInput D K i)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hρ : 0 < D.ρ)
    (saved : Option Overlay) (physicalOrigin cdfOrigin precision : ℝ)
    (hI : Integrable (varianceIntegrand D) (Geometry.buildTrialBandCuts D K i true band).ambient)
    (hGap : ∀ q ∈ (Geometry.buildTrialBandCuts D K i true band).retained,
      D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1)
    (hNone : saved = none → (buildMiddleReserveV2 R D K i band atomless hρ saved precision).input.measure = 0)
    (hSaved : ∀ O, saved = some O →
      OverlayOnV2 D (Geometry.buildTrialBandCuts D K i true band)
        (reserveCores (buildMiddleReserveGridV2 R D K i band atomless hρ)) physicalOrigin cdfOrigin O) :
    let B := buildMiddleReserveV2 R D K i band atomless hρ saved precision
    let C := Geometry.buildTrialBandCuts D K i true band
    let G := B.grid
    Geometry.CutInputV2 D K i true C ∧
    MiddleReserveCertificate D K i C G B.input (integratedVariance D G.deferred) ∧
    ExtractionDomainV2 D B.input i (reserveCores G) physicalOrigin cdfOrigin ∧
    B.test.input = B.input.measure ∧ B.test.overlay = saved ∧ B.test.depth = exteriorDepth D.N precision := by
  let C := Geometry.buildTrialBandCuts D K i true band
  let G := buildMiddleReserveGridV2 R D K i band atomless hρ
  let E := middleReserveInputV2 D C G saved
  have hC := Geometry.buildTrialBandCuts_v2 D K i true band
  have hCert : MiddleReserveCertificate D K i C G E (integratedVariance D G.deferred) :=
    middleReserveGrid_certificate R.cutter R.windows R.ranks R.slices D K i C
      band.coordinate.monotone.measurable band.coordinate.monotone atomless
      (lt_min (Geometry.bandValue_pos D i) band.bottomPositive)
      (middleReserveMass_pos D K i hρ) hC.toCutInput rfl hI saved (gapDepthV2 D)
  have hDomain := middleReserveInputV2_domain D K i C G saved physicalOrigin cdfOrigin
    (integratedVariance D G.deferred) hCert
    (middleNear_reserve_borel D i K.far band.coordinate.monotone.measurable)
    atomless hρ hGap hNone hSaved
  exact ⟨hC, hCert, hDomain, extractIndexedV2_metadata hNone⟩

theorem buildMiddleReserveV2_zero (R : MiddleReserveRankInputs)
    (D : Trial) (K : Constants D.β) (i : ℕ) (band : Geometry.BandCutAnalyticInput D K i)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hρ : 0 < D.ρ)
    (saved : Option Overlay) (precision : ℝ)
    (hzero : (buildMiddleReserveV2 R D K i band atomless hρ saved precision).input.measure = 0) :
    let B := buildMiddleReserveV2 R D K i band atomless hρ saved precision
    B.test = ⟨0, exteriorDepth D.N precision, saved, []⟩ ∧
      orderedTest B.test = 0 ∧ diagonalTest B.test = 0 ∧ recoveryTerm D B.test = 0 ∧
        ∀ b : ℝ, orderedOverflow D (orderedTest B.test) b = 0 := by
  have ht : (buildMiddleReserveV2 R D K i band atomless hρ saved precision).test =
      ⟨0, exteriorDepth D.N precision, saved, []⟩ :=
    extractIndexedV2_of_measure_zero hzero
  dsimp only
  rw [ht]
  simp [orderedTest, diagonalTest, recoveryTerm, commonDifference, orderedOverflow]

theorem buildMiddleReserveV2_rectangle (R : MiddleReserveRankInputs)
    (D : Trial) (K : Constants D.β) (i : ℕ) (band : Geometry.BandCutAnalyticInput D K i)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hρ : 0 < D.ρ)
    (saved : Option Overlay) (precision : ℝ) (row : Rectangle)
    (hr : row ∈ (buildMiddleReserveV2 R D K i band atomless hρ saved precision).test.pieces) :
    let B := buildMiddleReserveV2 R D K i band atomless hρ saved precision
    ∃ O j W, saved = some O ∧ (reserveCoreOrigins B.grid)[row.core]? = some (j, W) ∧
      B.grid.heavy j = some W ∧ B.input.cores[row.core]? = some W.kept ∧
      row.piece = extractionPieceV2 D B.input O row.core row.part row.gapBin := by
  let B := buildMiddleReserveV2 R D K i band atomless hρ saved precision
  have hTest : B.test = extractIndexedV2 D B.input precision := rfl
  change row ∈ B.test.pieces at hr
  rw [hTest] at hr
  cases hO : saved with
  | none =>
    have hz : B.input.overlay = none := hO
    simp [extractIndexedV2, hz, emptyIndexedTest] at hr
  | some O =>
    have hOverlay : B.input.overlay = some O := hO
    obtain ⟨hc, _, _, _, hpiece⟩ := (extractIndexedV2_mem_iff hOverlay).mp hr
    have hSize : (reserveCoreOrigins B.grid).length = B.input.cores.length := by
      change _ = (reserveCores B.grid).length
      rw [← reserveCoreOrigins_kept B.grid, List.length_map]
    have hj : row.core < (reserveCoreOrigins B.grid).length := hSize.symm ▸ hc
    let origin := (reserveCoreOrigins B.grid)[row.core]'hj
    have hOrigin : (reserveCoreOrigins B.grid)[row.core]? = some (origin.1, origin.2) :=
      List.getElem?_eq_getElem hj
    obtain ⟨hHeavy, hCore⟩ := reserveCoreOrigins_get B.grid row.core origin.1 origin.2 hOrigin
    exact ⟨O, origin.1, origin.2, rfl, hOrigin, hHeavy, hCore, hpiece⟩

end SKUpper
