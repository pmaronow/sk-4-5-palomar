module

public import SKUpper.Definitions.Selection
public import SKUpper.Geometry.Cuts
public import SKPortable.RankSlices

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SKUpper

def gapDepthV2 (D : Trial) : ℕ := ⌈Real.logb 2 (2 / D.ρ)⌉₊

def gapDyadV2 (D : Trial) (g : ℕ) : Set Level :=
  {q | g < gapDepthV2 D ∧ multiplierGap D q ≤ ((2 : ℝ)^g)⁻¹ ∧
    if g + 1 = gapDepthV2 D then D.ρ / 2 ≤ multiplierGap D q
    else ((2 : ℝ)^(g+1))⁻¹ < multiplierGap D q}

theorem gapDepthV2_pos {D : Trial} (hρ : 0 < D.ρ) : 0 < gapDepthV2 D :=
  Nat.ceil_pos.2 (Real.logb_pos (by norm_num) ((lt_div_iff₀ hρ).2 (by linarith [D.timeRange.2])))

theorem gapDepthV2_lower {D : Trial} (hρ : 0 < D.ρ) :
    ((2 : ℝ)^gapDepthV2 D)⁻¹ ≤ D.ρ / 2 := by
  have hd : 2 / D.ρ ≤ (2 : ℝ)^gapDepthV2 D := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact Nat.le_ceil _
  have hi := inv_anti₀ (by positivity : 0 < (2 : ℝ) / D.ρ) hd
  simpa only [inv_div] using hi

theorem gapDyadV2_unique {D : Trial} {g h : ℕ} {q : Level}
    (hg : q ∈ gapDyadV2 D g) (hh : q ∈ gapDyadV2 D h) : g = h := by
  have exclude : ∀ a b, q ∈ gapDyadV2 D a → q ∈ gapDyadV2 D b → a < b → False := by
    intro a b ha hb hab
    change a < gapDepthV2 D ∧ multiplierGap D q ≤ ((2 : ℝ)^a)⁻¹ ∧ _ at ha
    change b < gapDepthV2 D ∧ multiplierGap D q ≤ ((2 : ℝ)^b)⁻¹ ∧ _ at hb
    have hnot : a + 1 ≠ gapDepthV2 D := by have := hb.1; omega
    have hl : ((2 : ℝ)^(a+1))⁻¹ < multiplierGap D q := by simpa [hnot] using ha.2.2
    exact hl.not_ge (hb.2.1.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hab)))
  exact le_antisymm (le_of_not_gt (exclude h g hh hg)) (le_of_not_gt (exclude g h hg hh))

theorem mem_gapDyadV2_of_gap_range {D : Trial} {q : Level} (hρ : 0 < D.ρ)
    (hl : D.ρ / 2 ≤ multiplierGap D q) (hu : multiplierGap D q ≤ 1) :
    ∃ g < gapDepthV2 D, q ∈ gapDyadV2 D g := by
  obtain ⟨g, hgl, hgu⟩ := exists_nat_pow_near_of_lt_one ((half_pos hρ).trans_le hl) hu
    (by norm_num : 0 < (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow] at hgl hgu
  by_cases hgd : g < gapDepthV2 D
  · exact ⟨g, hgd, hgd, hgu, by split <;> assumption⟩
  · let a := gapDepthV2 D - 1
    have ha : a + 1 = gapDepthV2 D := by have := gapDepthV2_pos hρ; omega
    have hlt : a < gapDepthV2 D := by omega
    have hag : a ≤ g := by omega
    exact ⟨a, hlt, hlt, hgu.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hag)), by simpa only [ite_eq_left ha] using hl⟩

theorem measurableSet_gapDyadV2 {D : Trial} (hg : Measurable (multiplierGap D)) (g : ℕ) :
    MeasurableSet (gapDyadV2 D g) := by
  have hc : MeasurableSet {q : Level | g < gapDepthV2 D} := MeasurableSet.const _
  have hu := measurableSet_le hg (measurable_const (a := ((2 : ℝ)^g)⁻¹))
  have he : MeasurableSet {q : Level | if g + 1 = gapDepthV2 D then D.ρ / 2 ≤ multiplierGap D q
      else ((2 : ℝ)^(g+1))⁻¹ < multiplierGap D q} := by
    by_cases h : g + 1 = gapDepthV2 D
    · simpa only [ite_eq_left h] using
        (measurableSet_le measurable_const hg : MeasurableSet {q | D.ρ / 2 ≤ multiplierGap D q})
    · simpa only [ite_eq_right h] using
        (measurableSet_lt measurable_const hg : MeasurableSet {q | ((2 : ℝ)^(g+1))⁻¹ < multiplierGap D q})
  exact hc.inter (hu.inter he)

theorem gap_ratio_mem_Icc {D : Trial} {g : ℕ} {x y : Level} (hρ : 0 < D.ρ)
    (hx : x ∈ gapDyadV2 D g) (hy : y ∈ gapDyadV2 D g) :
    multiplierGap D x / multiplierGap D y ∈ Icc (1/2 : ℝ) 2 := by
  let a := ((2 : ℝ)^(g+1))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hh : ((2 : ℝ)^g)⁻¹ = 2*a := by
    simp only [a, pow_succ, mul_inv_rev]
    ring_nf
  have hlow : ∀ {q}, q ∈ gapDyadV2 D g → a ≤ multiplierGap D q := by
    intro q hq
    have hp := hq.2.2
    split at hp
    next h =>
      have hb := gapDepthV2_lower hρ
      rw [← h] at hb
      exact hb.trans hp
    next => exact hp.le
  have hx' := hx.2.1
  have hy' := hy.2.1
  rw [hh] at hx' hy'
  have hpy := ha.trans_le (hlow hy)
  exact ⟨(le_div_iff₀ hpy).2 (by linarith [hlow hx, hy']),
    (div_le_iff₀ hpy).2 (by linarith [hlow hy, hx'])⟩

def extractionPieceV2 (D : Trial) (E : ExtractionInput) (O : Overlay) (c p g : ℕ) :=
  E.measure.restrict (((E.cores[c]?).map ownedLevels).getD ∅ ∩
    (O.parts[p]?).getD ∅ ∩ gapDyadV2 D g)

def extractionRowsV2 (η : Measure Level) (c p g J : ℕ) : List Rectangle :=
  if h : 0 < η.real univ then
    (List.range J).map fun k => ⟨c, p, g, k+1, by omega, η, h⟩
  else []

def extractIndexedV2 (D : Trial) (E : ExtractionInput) (precision : ℝ) : IndexedTest := by
  classical
  let J := exteriorDepth D.N precision
  match E.overlay with
  | none => exact emptyIndexedTest J
  | some O =>
    let rows : List Rectangle := (List.range E.cores.length).flatMap fun c =>
      (List.range O.parts.length).flatMap fun p =>
        (List.range E.gapDepth).flatMap fun g =>
          extractionRowsV2 (extractionPieceV2 D E O c p g) c p g J
    exact ⟨E.measure,J,some O,rows⟩

structure ExtractionRankDomain (D : Trial) (E : ExtractionInput) (i : ℕ) : Prop where
  submeasure : E.measure ≤ (freeMeasure D).restrict (cdfBand D i ∩ physicalInterior)
  carried : E.measure.restrict E.carrier = E.measure
  atomless : ∀ q : Level, E.measure {q} = 0
  coreBorel : ∀ I ∈ E.cores, MeasurableSet (ownedLevels I)
  coreDisjoint : ∀ i k : Fin E.cores.length, i ≠ k →
    Disjoint (ownedLevels E.cores[i.val]) (ownedLevels E.cores[k.val])
  coreCover : E.carrier ⊆ listedParts (E.cores.map ownedLevels)
  gapCover : ∀ q ∈ E.carrier, ∃ k < E.gapDepth, q ∈ gapDyadV2 D k
  noOverlay : E.overlay = none → E.measure = 0
  overlayData : ∀ O, E.overlay = some O → OrderedParts O.parts ∧
    E.carrier ⊆ listedParts O.parts ∧
    ∀ p ∈ O.parts, ∀ x ∈ p, ∀ y ∈ p, x ∈ E.carrier → y ∈ E.carrier →
      |(x : ℝ) - y| ≤ endpointWidth D.N ∧ |cdf D x - cdf D y| ≤ endpointWidth D.N

theorem exteriorDepth_pos {N : ℕ} {K : ℝ} (hN : 2 ≤ N) (hK : 0 < K) :
    0 < exteriorDepth N K := by
  have hnr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact Nat.ceil_pos.2 (mul_pos hK (Real.logb_pos (by norm_num) hnr))

def extractionInput (D : Trial) (η : Measure Level) (carrier : Set Level)
    (hcarrier : MeasurableSet carrier) (cores : List OwnedInterval) (cuts : CutData)
    (overlay : Option Overlay) : ExtractionInput :=
  ⟨η, carrier, hcarrier, cores, cuts, overlay, gapDepthV2 D⟩

theorem extractIndexedV2_metadata {D : Trial} {E : ExtractionInput} {K : ℝ}
    (h : E.overlay = none → E.measure = 0) :
    let X := extractIndexedV2 D E K
    X.input = E.measure ∧ X.overlay = E.overlay ∧ X.depth = exteriorDepth D.N K := by
  cases ho : E.overlay with
  | none => simp [extractIndexedV2, emptyIndexedTest, ho, h ho]
  | some O => simp [extractIndexedV2, ho]

theorem extractIndexedV2_of_measure_zero {D : Trial} {E : ExtractionInput} {K : ℝ}
    (h : E.measure = 0) :
    extractIndexedV2 D E K = ⟨0, exteriorDepth D.N K, E.overlay, []⟩ := by
  cases ho : E.overlay with
  | none => simp [extractIndexedV2, emptyIndexedTest, ho]
  | some O => simp [extractIndexedV2, ho, extractionRowsV2, extractionPieceV2, h]

theorem extractIndexedV2_mem_iff {D : Trial} {E : ExtractionInput} {O : Overlay}
    {K : ℝ} {R : Rectangle} (ho : E.overlay = some O) :
    R ∈ (extractIndexedV2 D E K).pieces ↔
      R.core < E.cores.length ∧ R.part < O.parts.length ∧ R.gapBin < E.gapDepth ∧
      R.rankIndex ≤ exteriorDepth D.N K ∧
      R.piece = extractionPieceV2 D E O R.core R.part R.gapBin := by
  simp only [extractIndexedV2, ho, extractionRowsV2, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨c, hc, p, hp, g, hg, hr⟩
    split at hr
    next hb =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      exact ⟨hc, hp, hg, by simpa using hj, rfl⟩
    next => simp at hr
  · rintro ⟨hc, hp, hg, hj, hb⟩
    refine ⟨R.core, hc, R.part, hp, R.gapBin, hg, ?_⟩
    have hpos : 0 < (extractionPieceV2 D E O R.core R.part R.gapBin).real univ :=
      hb ▸ R.piecePositive
    simp only [dite_eq_left hpos, List.mem_map, List.mem_range]
    have hjpos := R.positiveIndex
    refine ⟨R.rankIndex - 1, by omega, ?_⟩
    cases R
    simp_all

abbrev ExtractionSlot (E : ExtractionInput) (O : Overlay) :=
  Fin E.cores.length × Fin O.parts.length × Fin E.gapDepth

def extractionSlotSet (D : Trial) (E : ExtractionInput) (O : Overlay)
    (a : ExtractionSlot E O) : Set Level :=
  ownedLevels E.cores[a.1.val] ∩ O.parts[a.2.1.val] ∩ gapDyadV2 D a.2.2

theorem extractionPieceV2_eq_restrict_slot (D : Trial) (E : ExtractionInput) (O : Overlay)
    (a : ExtractionSlot E O) :
    extractionPieceV2 D E O a.1 a.2.1 a.2.2 = E.measure.restrict (extractionSlotSet D E O a) := by
  simp [extractionPieceV2, extractionSlotSet, a.1.isLt, a.2.1.isLt]

private theorem extraction_slot_measurable (D : Trial) (E : ExtractionInput) (O : Overlay)
    (hm : Measurable (multiplierGap D))
    (hc : ∀ I ∈ E.cores, MeasurableSet (ownedLevels I)) (a : ExtractionSlot E O) :
    MeasurableSet (extractionSlotSet D E O a) :=
  ((hc _ (List.getElem_mem _)).inter (O.partsBorel _ (List.getElem_mem _))).inter
    (measurableSet_gapDyadV2 hm _)

private theorem extraction_slots_disjoint (D : Trial) (E : ExtractionInput) (O : Overlay)
    (hc : ∀ i k : Fin E.cores.length, i ≠ k →
      Disjoint (ownedLevels E.cores[i.val]) (ownedLevels E.cores[k.val]))
    (hp : OrderedParts O.parts) : Pairwise (fun a b => Disjoint (extractionSlotSet D E O a) (extractionSlotSet D E O b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  rintro q ⟨⟨hac, hap⟩, hag⟩ ⟨⟨hbc, hbp⟩, hbg⟩
  have h₁ : a.1 = b.1 := by
    by_contra hn
    exact Set.disjoint_left.1 (hc _ _ hn) hac hbc
  have h₂ : a.2.1 = b.2.1 := by
    by_contra hn
    exact Set.disjoint_left.1 (hp.2.1 _ _ hn) hap hbp
  have h₃ : a.2.2 = b.2.2 := Fin.ext (gapDyadV2_unique hag hbg)
  exact hab (Prod.ext h₁ (Prod.ext h₂ h₃))

private theorem mem_listedParts_iff_get (parts : List (Set Level)) (q : Level) :
    q ∈ listedParts parts ↔ ∃ i : Fin parts.length, q ∈ parts[i.val] := by
  simp only [listedParts, mem_iUnion]
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
    change parts[i.val] = p at hi
    exact ⟨i, hi ▸ hq⟩
  · rintro ⟨i, hi⟩
    exact ⟨parts[i.val], List.getElem_mem _, hi⟩

theorem extractionPieceV2_partition
    {D : Trial} {E : ExtractionInput} {O : Overlay} {i : ℕ}
    (hm : Measurable (multiplierGap D)) (hE : ExtractionRankDomain D E i)
    (hO : E.overlay = some O) :
    ∑ a : ExtractionSlot E O, extractionPieceV2 D E O a.1 a.2.1 a.2.2 = E.measure := by
  rcases hE with ⟨_, hrestr, _, hcore, hcoreDisj, hcoreCover, hgap, _, hov⟩
  obtain ⟨hordered, hpartCover, _⟩ := hov O hO
  let A := extractionSlotSet D E O
  have hcovers : E.carrier ⊆ ⋃ a, A a := by
    intro q hq
    obtain ⟨c, hc⟩ := (mem_listedParts_iff_get (E.cores.map ownedLevels) q).1 (hcoreCover hq)
    obtain ⟨p, hp⟩ := (mem_listedParts_iff_get O.parts q).1 (hpartCover hq)
    obtain ⟨g, hgn, hg⟩ := hgap q hq
    have hcn : c.val < E.cores.length := by simpa using c.isLt
    have hc' : q ∈ ownedLevels E.cores[c.val] := by simpa using hc
    exact mem_iUnion.2 ⟨(⟨c.val, hcn⟩, p, ⟨g, hgn⟩), ⟨⟨hc', hp⟩, hg⟩⟩
  calc
    _ = ∑ a : ExtractionSlot E O, (E.measure.restrict E.carrier).restrict (A a) := by
      simp [hrestr, extractionPieceV2_eq_restrict_slot, A]
    _ = (E.measure.restrict E.carrier).restrict (⋃ a, A a) := by
      rw [Measure.restrict_iUnion (extraction_slots_disjoint D E O hcoreDisj hordered)
        (extraction_slot_measurable D E O hm hcore), Measure.sum_fintype]
    _ = E.measure := by
      rw [Measure.restrict_restrict (MeasurableSet.iUnion
        (extraction_slot_measurable D E O hm hcore)), inter_eq_right.mpr hcovers, hrestr]

def axisLatticeIndices (lower upper origin width : ℝ) : Finset ℤ :=
  (Finset.Icc ⌈(lower - origin) / width⌉ ⌊(upper - origin) / width⌋).filter fun k =>
    lower < origin + (k : ℝ) * width ∧ origin + (k : ℝ) * width < upper

def axisMeshPoints (hull : Set Level) (f : Level → ℝ)
    (origin width : ℝ) : Finset Level :=
  let a := sInf hull
  let b := sSup hull
  insert a (insert b ((axisLatticeIndices (f a) (f b) origin width).image fun k =>
    sInf {q ∈ hull | f q = origin + (k : ℝ) * width}))

def axisMeshCell (last a b : Level) : OwnedInterval :=
  ⟨min a b, max a b, min_le_max, true, decide (b = last)⟩

def axisMesh (hull : Set Level) (f : Level → ℝ) (origin width : ℝ) : List OwnedInterval :=
  if hull = ∅ then [] else
    let a := sInf hull
    let b := sSup hull
    if a = b then [axisMeshCell b a b] else
      let points := (axisMeshPoints hull f origin width).sort (· ≤ ·)
      List.zipWith (axisMeshCell b) points points.tail

theorem axisMesh_empty (f : Level → ℝ) (origin width : ℝ) :
    axisMesh ∅ f origin width = [] := by
  simp [axisMesh]

theorem axisMesh_singleton (q : Level) (f : Level → ℝ) (origin width : ℝ) :
    axisMesh {q} f origin width = [⟨q, q, le_rfl, true, true⟩] := by
  simp [axisMesh, axisMeshCell]

def ExtractionAxisMeshV2Statement : Prop :=
  ∀ (hull : Set Level) (f : Level → ℝ) (origin width : ℝ),
    IsCompact hull → Set.OrdConnected hull → ContinuousOn f hull →
    MonotoneOn f hull → 0 < width →
    AxisMeshOn hull f origin width (axisMesh hull f origin width) ∧
    ((axisMesh hull f origin width).length : ℝ) ≤
      2 + max 0 (f (sSup hull) - f (sInf hull)) / width

def extractionPhysicalHull (C : CutData) : Set Level :=
  {q : Level | (q : ℝ) ∈ C.physicalHull}

def ownedIntervalPositions (cells : List OwnedInterval) : Finset Level :=
  (cells.flatMap fun c => [c.lo, c.hi]).toFinset

theorem mem_ownedIntervalPositions {cells : List OwnedInterval} {q : Level} :
    q ∈ ownedIntervalPositions cells ↔ OwnedEnds cells q := by
  simp [ownedIntervalPositions, OwnedEnds]

def extractionOverlayDomain (C : CutData) (cores : List OwnedInterval) : Set Level :=
  C.domain ∪ extractionPhysicalHull C ∪ listedParts (cores.map ownedLevels)

def extractionOverlayGenerators (C : CutData) (physical mass cores : List OwnedInterval) :=
  C.nearGenerators ++ C.countedFarGenerators ++ (physical ++ mass ++ cores).map ownedLevels

def extractionOverlayRightAt (C : CutData) (q : Level) : Bool :=
  if q ∈ C.counted then C.rightAt q else true

def overlayFromMeshes (C : CutData) (physicalOrigin cdfOrigin : ℝ)
    (physical mass cores : List OwnedInterval) (hdom : IsIntervalPart (extractionOverlayDomain C cores)) :
    Overlay :=
  let extra := ownedIntervalPositions (physical ++ mass ++ cores)
  let counted := C.counted ∪ extra
  let generators := extractionOverlayGenerators C physical mass cores
  let rightAt := extractionOverlayRightAt C
  let domain := extractionOverlayDomain C cores
  { cuts := C
    positions := C.positions ∪ extra
    counted := counted
    countedSubset := Finset.union_subset_union C.countedSubset (Finset.Subset.refl extra)
    physicalOrigin := physicalOrigin
    cdfOrigin := cdfOrigin
    physicalMesh := physical
    cdfMesh := mass
    coreSources := cores
    parts := Geometry.ownedParts domain generators counted rightAt
    partsBorel := Geometry.ownedParts_borel hdom
    rightAt := rightAt
    owner := Geometry.ownedOwner domain generators counted rightAt }

theorem overlayFromMeshes_on (D : Trial) (C : CutData) (physicalOrigin cdfOrigin : ℝ)
    (physical mass cores : List OwnedInterval) (hdom : IsIntervalPart (extractionOverlayDomain C cores))
    (hp : AxisMeshOn (extractionPhysicalHull C) (fun q => (q : ℝ)) physicalOrigin
      (endpointWidth D.N) physical)
    (hm : AxisMeshOn (extractionPhysicalHull C) (fun q => cdf D q) cdfOrigin (endpointWidth D.N) mass)
    (hmem : Geometry.CutMembershipOn (extractionOverlayDomain C cores)
      (extractionOverlayGenerators C physical mass cores)
      (C.counted ∪ ownedIntervalPositions (physical ++ mass ++ cores))) :
    OverlayOn D (overlayFromMeshes C physicalOrigin cdfOrigin physical mass cores hdom) := by
  refine ⟨hp, hm, ?_, ?_, ?_, Geometry.ownedRefinement hdom hmem⟩
  · intro q
    exact Finset.mem_union.trans (or_congr_right mem_ownedIntervalPositions)
  · intro q
    exact Finset.mem_union.trans (or_congr_right mem_ownedIntervalPositions)
  · intro q hq
    change q ∈ C.counted at hq
    simp [overlayFromMeshes, extractionOverlayRightAt, hq]

theorem overlayFromMeshes_count (C : CutData) (physicalOrigin cdfOrigin : ℝ)
    (physical mass cores : List OwnedInterval) (hdom : IsIntervalPart (extractionOverlayDomain C cores)) :
    let O := overlayFromMeshes C physicalOrigin cdfOrigin physical mass cores hdom
    O.parts.length ≤ 2 * O.counted.card + 1 ∧ overlayCount O ≤ 2 + 3 * O.counted.card := by
  let O := overlayFromMeshes C physicalOrigin cdfOrigin physical mass cores hdom
  have h : O.parts.length ≤ 2 * O.counted.card + 1 := Geometry.ownedParts_count _ _ _ _
  change O.parts.length ≤ 2 * O.counted.card + 1 ∧ overlayCount O ≤ 2 + 3 * O.counted.card
  exact ⟨h, by unfold overlayCount; omega⟩

def buildExtractionOverlay (D : Trial) (C : CutData) (physicalOrigin cdfOrigin : ℝ)
    (cores : List OwnedInterval) (hdom : IsIntervalPart (extractionOverlayDomain C cores)) : Overlay :=
  overlayFromMeshes C physicalOrigin cdfOrigin
    (axisMesh (extractionPhysicalHull C) (fun q => (q : ℝ)) physicalOrigin (endpointWidth D.N))
    (axisMesh (extractionPhysicalHull C) (fun q => cdf D q) cdfOrigin (endpointWidth D.N)) cores hdom

theorem freeMeasure_univ_lt_top (D : Trial) : freeMeasure D univ < ⊤ := by
  exact (QuantitativeFollowup.parisiFreeMeasure_univ D.profile.val D.s).trans_lt ENNReal.ofReal_lt_top

theorem extractionMeasure_univ_lt_top {D : Trial} {E : ExtractionInput} {i : ℕ}
    (hE : ExtractionRankDomain D E i) : E.measure univ < ⊤ :=
  ((hE.submeasure.trans Measure.restrict_le_self) univ).trans_lt (freeMeasure_univ_lt_top D)

theorem extractionPieceV2_le (D : Trial) (E : ExtractionInput) (O : Overlay) (c p g : ℕ) :
    extractionPieceV2 D E O c p g ≤ E.measure := Measure.restrict_le_self

private theorem measure_eq_zero_of_real_univ_not_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hf : μ univ < ⊤) (h : ¬ 0 < μ.real univ) : μ = 0 := by
  have hzero : (μ univ).toReal = 0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
  exact Measure.measure_univ_eq_zero.1 ((ENNReal.toReal_eq_zero_iff _).1 hzero |>.resolve_right hf.ne)

private theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (f : β → M) (xs : List α) (g : α → List β) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  simp [List.flatMap, List.sum_flatten, List.map_flatten, Function.comp_def]

private theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  simpa [List.toFinset_range] using (List.sum_toFinset f List.nodup_range).symm

private theorem rectangleLaw_zero (j : ℕ) : rectangleLaw 0 j = 0 := by
  simp [rectangleLaw, dyadicSlice, rankSlice, sliceMass]

theorem orderedTest_eq_sum_truncations {D : Trial} {E : ExtractionInput} {O : Overlay}
    {K : ℝ} (hO : E.overlay = some O) (hfin : E.measure univ < ⊤) :
    orderedTest (extractIndexedV2 D E K) =
      ∑ a : ExtractionSlot E O, SKPortable.truncatedRectangleLaw
        (extractionPieceV2 D E O a.1 a.2.1 a.2.2) (exteriorDepth D.N K) := by
  simp only [orderedTest, extractIndexedV2, hO, extractionRowsV2, sum_map_flatMap, sum_map_range,
    Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro g _
  split
  next hb =>
    simp [List.map_map, Function.comp_def, sum_map_range, SKPortable.truncatedRectangleLaw]
    rfl
  next hb =>
    have hz := measure_eq_zero_of_real_univ_not_pos
      ((extractionPieceV2_le D E O c p g univ).trans_lt hfin) hb
    rw [hz]
    simp [SKPortable.truncatedRectangleLaw, show ∀ j, SKPortable.rectangleLaw 0 j = 0 from rectangleLaw_zero]

private theorem real_univ_sum {α I : Type*} [MeasurableSpace α] [Fintype I]
    (μ : I → Measure α) (hf : ∀ a, μ a univ < ⊤) :
    (∑ a, μ a).real univ = ∑ a, (μ a).real univ := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum (fun a _ => (hf a).ne)]
  rfl

theorem extraction_marginals_of_deps (ranks : SKPortable.RectangleTruncationStatement)
    {D : Trial} {E : ExtractionInput} {i : ℕ} {K : ℝ} (hN : 2 ≤ D.N) (hK : 0 < K)
    (hm : Measurable (multiplierGap D)) (hE : ExtractionRankDomain D E i) :
    let X := extractIndexedV2 D E K
    let π := orderedTest X
    π.map Prod.snd ≤ E.measure ∧ π.map Prod.fst ≤ (2 : ℝ≥0∞) • E.measure ∧
    E.measure.real univ - π.real univ = ((2 : ℝ)^X.depth)⁻¹ * E.measure.real univ ∧
    (π = 0 ↔ E.measure = 0) := by
  cases hO : E.overlay with
  | none =>
    have hz := hE.noOverlay hO
    simp [extractIndexedV2, emptyIndexedTest, orderedTest, hO, hz]
  | some O =>
    let J := exteriorDepth D.N K
    let η := fun a : ExtractionSlot E O => extractionPieceV2 D E O a.1 a.2.1 a.2.2
    let μ := fun a => SKPortable.truncatedRectangleLaw (η a) J
    have hfin : ∀ a, η a univ < ⊤ := fun a =>
      (extractionPieceV2_le D E O a.1 a.2.1 a.2.2 univ).trans_lt (extractionMeasure_univ_lt_top hE)
    have hs : ∑ a, η a = E.measure := extractionPieceV2_partition hm hE hO
    have ht := fun a => ranks (η a) J (hfin a)
    have hπ : orderedTest (extractIndexedV2 D E K) = ∑ a, μ a :=
      orderedTest_eq_sum_truncations hO (extractionMeasure_univ_lt_top hE)
    have hdepth : (extractIndexedV2 D E K).depth = J := by simp [extractIndexedV2, hO, J]
    simp only [hπ, hdepth]
    have hμ_snd : ∀ a, (μ a).map Prod.snd ≤ η a := by
      intro a s
      rw [← (ht a).1, Measure.add_apply]
      exact le_self_add
    have hμ_fst : ∀ a, (μ a).map Prod.fst ≤ (2 : ℝ≥0∞) • η a := fun a => (ht a).2.1
    have hμfin : ∀ a, μ a univ < ⊤ := fun a => (ht a).2.2.1.trans_lt ENNReal.ofReal_lt_top
    have hr : ∀ a, (μ a).real univ = (η a).real univ - SKPortable.sliceMass ((η a).real univ) J := by
      intro a
      rw [measureReal_def, (ht a).2.2.1, ENNReal.toReal_ofReal]
      have hb : 0 ≤ (η a).real univ := measureReal_nonneg
      have hpow : 1 ≤ (2 : ℝ)^J := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      exact sub_nonneg.mpr (div_le_self hb hpow)
    have hmass : E.measure.real univ - (∑ a, μ a).real univ =
        ((2 : ℝ)^J)⁻¹ * E.measure.real univ := by
      conv => lhs; lhs; rw [← hs, real_univ_sum η hfin]
      rw [real_univ_sum μ hμfin, ← Finset.sum_sub_distrib]
      calc
        _ = ∑ a, ((2 : ℝ)^J)⁻¹ * (η a).real univ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hr a]
          simp [SKPortable.sliceMass, div_eq_mul_inv, mul_comm]
        _ = _ := by rw [← Finset.mul_sum, ← real_univ_sum η hfin, hs]
    refine ⟨?_, ?_, hmass, ?_⟩
    · rw [Measure.map_finset_sum measurable_snd.aemeasurable, ← hs]
      exact Finset.sum_le_sum (fun a _ => hμ_snd a)
    · rw [Measure.map_finset_sum measurable_fst.aemeasurable, ← hs, Finset.smul_sum]
      exact Finset.sum_le_sum (fun a _ => hμ_fst a)
    · constructor
      · intro hz
        have hJ : 0 < J := exteriorDepth_pos hN hK
        have hpow : 1 < (2 : ℝ)^J := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hJ.ne'
        have hlt : ((2 : ℝ)^J)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).2 hpow
        have hb : ¬0 < E.measure.real univ := by
          intro hp
          simp [hz] at hmass
          nlinarith [mul_lt_mul_of_pos_right hlt hp]
        exact measure_eq_zero_of_real_univ_not_pos (extractionMeasure_univ_lt_top hE) hb
      · intro hz
        rw [← hπ, extractIndexedV2_of_measure_zero hz]
        rfl

private theorem terminal_mass (ν : Measure Level) (w : Level) (T : ℝ≥0∞) :
    let A := {q | q ≤ w ∧ ν (Icc q w) ≤ T}
    MeasurableSet A ∧ ν A ≤ T := by
  let A := {q | q ≤ w ∧ ν (Icc q w) ≤ T}
  change MeasurableSet A ∧ ν A ≤ T
  by_cases hA : A.Nonempty
  · by_cases hmin : sInf A ∈ A
    · have he : A = Icc (sInf A) w := by
        ext q
        exact ⟨fun hq => ⟨sInf_le hq, hq.1⟩,
          fun hq => ⟨hq.2, (measure_mono (Icc_subset_Icc_left hq.1)).trans hmin.2⟩⟩
      rw [he]
      exact ⟨measurableSet_Icc, hmin.2⟩
    · obtain ⟨v, hv, hvlim, hmem⟩ := exists_seq_tendsto_sInf hA (OrderBot.bddBelow A)
      have he : A = ⋃ n, Icc (v n) w := by
        ext q
        constructor
        · intro hq
          have hlt : sInf A < q := lt_of_le_of_ne (sInf_le hq) (fun h => hmin (h ▸ hq))
          obtain ⟨n, hn⟩ := ((tendsto_order.1 hvlim).2 q hlt).exists
          exact mem_iUnion.2 ⟨n, hn.le, hq.1⟩
        · intro hq
          obtain ⟨n, hn⟩ := mem_iUnion.1 hq
          exact ⟨hn.2, (measure_mono (Icc_subset_Icc_left hn.1)).trans (hmem n).2⟩
      have hmono : Monotone (fun n => Icc (v n) w) := fun _ _ h => Icc_subset_Icc_left (hv h)
      rw [he, hmono.measure_iUnion]
      exact ⟨MeasurableSet.iUnion fun _ => measurableSet_Icc, iSup_le fun n => (hmem n).2⟩
  · simp [Set.not_nonempty_iff_eq_empty.1 hA]

theorem extraction_fixed_crossing (ν : Measure Level) (π : Measure (Level × Level)) (T : ℝ≥0∞)
    (hη : π.map Prod.snd ≤ ν) (hν : ∀ᵐ z ∂π, ν (Icc z.2 z.1) ≤ T) (w : Level) :
    π {z | z.2 ≤ w ∧ w ≤ z.1} ≤ T := by
  let A := {q | q ≤ w ∧ ν (Icc q w) ≤ T}
  have ha : MeasurableSet A ∧ ν A ≤ T := terminal_mass ν w T
  have hs : {z | z.2 ≤ w ∧ w ≤ z.1} ≤ᵐ[π] Prod.snd ⁻¹' A := by
    filter_upwards [hν] with z hz hw
    exact ⟨hw.1, (measure_mono (Icc_subset_Icc_right hw.2)).trans hz⟩
  calc
    _ ≤ π (Prod.snd ⁻¹' A) := measure_mono_ae hs
    _ = (π.map Prod.snd) A := (Measure.map_apply measurable_snd ha.1).symm
    _ ≤ ν A := hη A
    _ ≤ T := ha.2

private theorem rectangleLaw_le_truncation (η : Measure Level) {j J : ℕ}
    (hj : 1 ≤ j) (hJ : j ≤ J) :
    rectangleLaw η j ≤ SKPortable.truncatedRectangleLaw η J := by
  intro s
  rw [SKPortable.truncatedRectangleLaw, Measure.finsetSum_apply]
  have hi : j - 1 ∈ Finset.range J := Finset.mem_range.2 (by omega)
  have he : j - 1 + 1 = j := by omega
  change SKPortable.rectangleLaw η j s ≤ _
  simpa only [he] using
    (Finset.single_le_sum (f := fun k => SKPortable.rectangleLaw η (k+1) s)
      (fun _ _ => zero_le) hi)

private theorem ae_list_sum_measures {α : Type*} [MeasurableSpace α] {P : α → Prop}
    (L : List (Measure α)) (h : ∀ μ ∈ L, ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂L.sum, P x := by
  induction L with
  | nil => simp
  | cons μ L ih =>
    rw [List.sum_cons, ae_add_measure_iff]
    exact ⟨h μ List.mem_cons_self, ih (fun ν hv => h ν (List.mem_cons_of_mem _ hv))⟩

private theorem extraction_rectangle_ae_slot
    (ranks : SKPortable.RectangleTruncationStatement)
    {D : Trial} {E : ExtractionInput} {O : Overlay} {i : ℕ}
    (hm : Measurable (multiplierGap D)) (hE : ExtractionRankDomain D E i)
    (a : ExtractionSlot E O) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ z ∂rectangleLaw (extractionPieceV2 D E O a.1 a.2.1 a.2.2) j,
      (z.1 ∈ extractionSlotSet D E O a ∧ z.1 ∈ E.carrier) ∧
      (z.2 ∈ extractionSlotSet D E O a ∧ z.2 ∈ E.carrier) := by
  let A := extractionSlotSet D E O a
  let η := extractionPieceV2 D E O a.1 a.2.1 a.2.2
  let μ := rectangleLaw η j
  have hfin : η univ < ⊤ :=
    (extractionPieceV2_le D E O a.1 a.2.1 a.2.2 univ).trans_lt (extractionMeasure_univ_lt_top hE)
  have hcarried : ∀ᵐ q ∂E.measure, q ∈ E.carrier := by
    rw [← hE.carried]
    exact ae_restrict_mem E.carrierBorel
  have hs : MeasurableSet A := extraction_slot_measurable D E O hm hE.coreBorel a
  have ha : ∀ᵐ q ∂η, q ∈ A ∧ q ∈ E.carrier := by
    have hp : ∀ᵐ q ∂η, q ∈ A := by
      change ∀ᵐ q ∂extractionPieceV2 D E O a.1 a.2.1 a.2.2, q ∈ A
      rw [extractionPieceV2_eq_restrict_slot]
      exact ae_restrict_mem hs
    exact hp.and (ae_mono (extractionPieceV2_le D E O a.1 a.2.1 a.2.2) hcarried)
  have hle : μ ≤ SKPortable.truncatedRectangleLaw η j := rectangleLaw_le_truncation η hj le_rfl
  have ht := ranks η j hfin
  have hsnd : μ.map Prod.snd ≤ η := by
    apply (Measure.map_mono hle measurable_snd).trans
    intro s
    exact (show _ ≤ _ from le_self_add (b := (SKPortable.rankSlice η
      (η.real univ - SKPortable.sliceMass (η.real univ) j) (η.real univ)) s)).trans_eq
      (by simpa only [Measure.add_apply] using congrArg (fun μ : Measure Level => μ s) ht.1)
  have hfst : μ.map Prod.fst ≤ (2 : ℝ≥0∞) • η :=
    (Measure.map_mono hle measurable_fst).trans ht.2.1
  have hmeas : MeasurableSet {q | q ∈ A ∧ q ∈ E.carrier} := hs.inter E.carrierBorel
  have hae₁ := (ae_map_iff measurable_fst.aemeasurable hmeas).1
    (ae_mono hfst (Measure.ae_smul_measure ha (2 : ℝ≥0∞)))
  have hae₂ := (ae_map_iff measurable_snd.aemeasurable hmeas).1 (ae_mono hsnd ha)
  exact hae₁.and hae₂

theorem extraction_strip_of_deps (ranks : SKPortable.RectangleTruncationStatement)
    (strictOrder : SKPortable.RectangleStrictOrderStatement)
    {D : Trial} {E : ExtractionInput} {i : ℕ} {K : ℝ}
    (hρ : 0 < D.ρ) (hm : Measurable (multiplierGap D))
    (hCDF : ∀ x y : Level, x ≤ y → (freeMeasure D).real (Icc x y) ≤ cdf D y - cdf D x)
    (hE : ExtractionRankDomain D E i) :
    ∀ᵐ z ∂orderedTest (extractIndexedV2 D E K), z.2 < z.1 ∧
      (z.1 : ℝ) - (z.2 : ℝ) ≤ endpointWidth D.N ∧
      (freeMeasure D).real (Icc z.2 z.1) ≤ endpointWidth D.N ∧
      multiplierGap D z.1 / multiplierGap D z.2 ∈ Icc (1/2 : ℝ) 2 := by
  cases hO : E.overlay with
  | none => simp [extractIndexedV2, emptyIndexedTest, orderedTest, hO]
  | some O =>
    unfold orderedTest
    apply ae_list_sum_measures
    intro μ hμ
    obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hμ
    obtain ⟨hc, hp, hg, _, hpiece⟩ := (extractIndexedV2_mem_iff hO).1 hR
    let a : ExtractionSlot E O := (⟨R.core, hc⟩, ⟨R.part, hp⟩, ⟨R.gapBin, hg⟩)
    have hη : R.piece = extractionPieceV2 D E O a.1 a.2.1 a.2.2 := hpiece
    rw [hη]
    have hrwise := extraction_rectangle_ae_slot ranks hm hE a R.positiveIndex
    have hfin : R.piece univ < ⊤ := by
      rw [hpiece]
      exact (extractionPieceV2_le D E O R.core R.part R.gapBin univ).trans_lt (extractionMeasure_univ_lt_top hE)
    have hnull : ∀ q : Level, R.piece {q} = 0 := by
      intro q
      rw [hpiece]
      exact le_antisymm ((extractionPieceV2_le D E O R.core R.part R.gapBin {q}).trans_eq
        (hE.atomless q)) bot_le
    have hstrict := (strictOrder R.piece R.rankIndex hfin R.piecePositive hnull R.positiveIndex).1
    change ∀ᵐ z ∂rectangleLaw R.piece R.rankIndex, z.2 < z.1 at hstrict
    rw [hη] at hstrict
    have hov := hE.overlayData O hO
    filter_upwards [hrwise, hstrict] with z hz hlt
    have hf := hov.2.2 (O.parts[a.2.1.val]) (List.getElem_mem _) z.1 hz.1.1.1.2 z.2
      hz.2.1.1.2 hz.1.2 hz.2.2
    exact ⟨hlt, (le_abs_self _).trans hf.1, (hCDF z.2 z.1 hlt.le).trans
      ((le_abs_self _).trans hf.2), gap_ratio_mem_Icc hρ hz.1.1.2 hz.2.1.2⟩

def OverlayOnV2 (D : Trial) (C : CutData) (sources : List OwnedInterval)
    (physicalOrigin cdfOrigin : ℝ) (O : Overlay) : Prop :=
  O.cuts = C ∧ O.coreSources = sources ∧
  O.physicalOrigin = physicalOrigin ∧ O.cdfOrigin = cdfOrigin ∧
  (∀ I ∈ sources, (ownedLevels I).Nonempty) ∧ Geometry.CountedFarOnV2 C ∧
  ContinuousOn (fun q : Level => cdf D q) (extractionPhysicalHull C) ∧ OverlayOn D O

def ExtractionDomainV2 (D : Trial) (E : ExtractionInput) (i : ℕ)
    (sources : List OwnedInterval) (physicalOrigin cdfOrigin : ℝ) : Prop :=
  E.measure ≤ (freeMeasure D).restrict (cdfBand D i ∩ physicalInterior) ∧
  E.measure.restrict E.carrier = E.measure ∧
  E.carrier ⊆ cdfBand D i ∩ freeSupport D ∩ physicalInterior ∧
  E.gapDepth = gapDepthV2 D ∧
  (∀ I ∈ E.cores, (ownedLevels I).Nonempty ∧ I ∈ sources) ∧
  (∀ q : Level, E.measure {q} = 0) ∧
  (∀ I ∈ E.cores, MeasurableSet (ownedLevels I)) ∧
  (∀ c d : Fin E.cores.length, c ≠ d →
    Disjoint (ownedLevels E.cores[c.val]) (ownedLevels E.cores[d.val])) ∧
  E.carrier ⊆ listedParts (E.cores.map ownedLevels) ∧
  E.cuts.ambient univ < ⊤ ∧ E.cuts.ambient.restrict (closure (cdfBand D i)) = E.cuts.ambient ∧
  E.cuts.physicalHull = occupiedHull E.cuts.ambient (fun q => (q : ℝ)) ∧
  E.cuts.meanHull = occupiedHull E.cuts.ambient (expectedSelfOverlap D) ∧
  occupiedHull E.measure (fun q => (q : ℝ)) ⊆ E.cuts.physicalHull ∧
  occupiedHull E.measure (expectedSelfOverlap D) ⊆ E.cuts.meanHull ∧
  (∀ q ∈ E.carrier, D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1) ∧
  (E.overlay = none → E.measure = 0) ∧
  ∀ O, E.overlay = some O →
    OverlayOnV2 D E.cuts sources physicalOrigin cdfOrigin O ∧
    E.carrier ⊆ listedParts O.parts ∧
    ∀ p ∈ O.parts, ∀ x ∈ p, ∀ y ∈ p, x ∈ E.carrier → y ∈ E.carrier →
      |(x : ℝ) - y| ≤ endpointWidth D.N ∧ |cdf D x - cdf D y| ≤ endpointWidth D.N

theorem ExtractionDomainV2.ranks {D : Trial} {E : ExtractionInput} {i : ℕ}
    {sources : List OwnedInterval} {physicalOrigin cdfOrigin : ℝ}
    (hE : ExtractionDomainV2 D E i sources physicalOrigin cdfOrigin) (hρ : 0 < D.ρ) :
    ExtractionRankDomain D E i := by
  rcases hE with ⟨hη, hc, _, hd, _, ha, hb, hdisj, hcov, _, _, _, _, _, _, hg, hn, hO⟩
  refine ⟨hη, hc, ha, hb, hdisj, hcov, ?_, hn, ?_⟩
  · intro q hq
    rw [hd]
    exact mem_gapDyadV2_of_gap_range hρ (hg q hq).1 (hg q hq).2
  · intro O ho
    obtain ⟨h, hcovO, hw⟩ := hO O ho
    have hOld : OverlayOn D O := h.2.2.2.2.2.2.2
    exact ⟨hOld.2.2.2.2.2.1, hcovO, hw⟩

theorem extraction_overlay_count {D : Trial} {C : CutData} {O : Overlay}
    {sources : List OwnedInterval} {physicalOrigin cdfOrigin : ℝ}
    (hO : OverlayOnV2 D C sources physicalOrigin cdfOrigin O) :
    O.parts.length ≤ 2 * O.counted.card + 1 := by
  have h : OverlayOn D O := hO.2.2.2.2.2.2.2
  exact Geometry.ownedRefinement_count h.2.2.2.2.2

theorem buildExtractionOverlay_on_of_deps (axis : ExtractionAxisMeshV2Statement)
    (D : Trial) (C : CutData) (physicalOrigin cdfOrigin : ℝ) (cores : List OwnedInterval)
    (hdom : IsIntervalPart (extractionOverlayDomain C cores))
    (hcompact : IsCompact (extractionPhysicalHull C))
    (hinterval : Set.OrdConnected (extractionPhysicalHull C))
    (hcont : ContinuousOn (fun q : Level => cdf D q) (extractionPhysicalHull C))
    (hmon : MonotoneOn (fun q : Level => cdf D q) (extractionPhysicalHull C))
    (hpos : 0 < endpointWidth D.N)
    (hcores : ∀ I ∈ cores, (ownedLevels I).Nonempty) (hcount : Geometry.CountedFarOnV2 C)
    (hintervals : ∀ p ∈ (buildExtractionOverlay D C physicalOrigin cdfOrigin cores hdom).generators,
      IsIntervalPart p)
    (hends : Geometry.generatorPositions (buildExtractionOverlay D C physicalOrigin cdfOrigin cores hdom).generators ⊆
      (buildExtractionOverlay D C physicalOrigin cdfOrigin cores hdom).counted) :
    OverlayOnV2 D C cores physicalOrigin cdfOrigin (buildExtractionOverlay D C physicalOrigin cdfOrigin cores hdom) := by
  have hp := (axis (extractionPhysicalHull C) (fun q => (q : ℝ)) physicalOrigin (endpointWidth D.N)
    hcompact hinterval continuous_subtype_val.continuousOn (fun _ _ _ _ h => h) hpos).1
  have hm := (axis (extractionPhysicalHull C) (fun q => cdf D q) cdfOrigin (endpointWidth D.N)
    hcompact hinterval hcont hmon hpos).1
  exact ⟨rfl, rfl, rfl, rfl, hcores, hcount, hcont,
    overlayFromMeshes_on D C physicalOrigin cdfOrigin _ _ cores hdom hp hm
      (Geometry.cutMembershipOn_of_ends hintervals hends)⟩

private theorem measure_le_of_interval_bounds (ν : Measure Level) (A : Set Level) (T : ℝ≥0∞)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → ν (Icc x y) ≤ T) : ν A ≤ T := by
  by_cases hn : A.Nonempty
  · have hlo : ∃ f : ℕ → Level, Antitone f ∧ (∀ n, f n ∈ A) ∧
        ∀ x ∈ A, ∃ n, f n ≤ x := by
      by_cases hm : sInf A ∈ A
      · exact ⟨fun _ => sInf A, fun _ _ _ => le_rfl, fun _ => hm, fun x hx => ⟨0, sInf_le hx⟩⟩
      · obtain ⟨f, hf, hlim, hmem⟩ := exists_seq_tendsto_sInf hn (OrderBot.bddBelow A)
        refine ⟨f, hf, hmem, fun x hx => ?_⟩
        have hlt : sInf A < x := lt_of_le_of_ne (sInf_le hx) (fun hh => hm (hh ▸ hx))
        obtain ⟨n, hnx⟩ := ((tendsto_order.1 hlim).2 x hlt).exists
        exact ⟨n, hnx.le⟩
    have hhi : ∃ g : ℕ → Level, Monotone g ∧ (∀ n, g n ∈ A) ∧
        ∀ x ∈ A, ∃ n, x ≤ g n := by
      by_cases hm : sSup A ∈ A
      · exact ⟨fun _ => sSup A, fun _ _ _ => le_rfl, fun _ => hm, fun x hx => ⟨0, le_sSup hx⟩⟩
      · obtain ⟨g, hg, hlim, hmem⟩ := exists_seq_tendsto_sSup hn (OrderTop.bddAbove A)
        refine ⟨g, hg, hmem, fun x hx => ?_⟩
        have hlt : x < sSup A := lt_of_le_of_ne (le_sSup hx) (fun hh => hm (hh ▸ hx))
        obtain ⟨n, hnx⟩ := ((tendsto_order.1 hlim).1 x hlt).exists
        exact ⟨n, hnx.le⟩
    obtain ⟨f, hf, hfm, hfl⟩ := hlo
    obtain ⟨g, hg, hgm, hgl⟩ := hhi
    have hcover : A ⊆ ⋃ n, Icc (f n) (g n) := by
      intro x hx
      obtain ⟨n, hx₁⟩ := hfl x hx
      obtain ⟨m, hx₂⟩ := hgl x hx
      exact mem_iUnion.2 ⟨max n m, (hf (le_max_left _ _)).trans hx₁,
        hx₂.trans (hg (le_max_right _ _))⟩
    have hmono : Monotone (fun n => Icc (f n) (g n)) :=
      fun _ _ hnm => Icc_subset_Icc (hf hnm) (hg hnm)
    apply (measure_mono hcover).trans
    rw [hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    by_cases hx : f n ≤ g n
    · exact h _ (hfm n) _ (hgm n) hx
    · simp [Icc_eq_empty hx]
  · simp [Set.not_nonempty_iff_eq_empty.1 hn]

theorem extractionPieceV2_mass_bound {D : Trial} {E : ExtractionInput} {O : Overlay} {i : ℕ}
    (hCDF : ∀ x y : Level, x ≤ y → (freeMeasure D).real (Icc x y) ≤ cdf D y - cdf D x)
    (hE : ExtractionRankDomain D E i) (hO : E.overlay = some O) (a : ExtractionSlot E O) :
    (extractionPieceV2 D E O a.1 a.2.1 a.2.2).real univ ≤ endpointWidth D.N := by
  let ν := freeMeasure D
  let A := extractionSlotSet D E O a
  have hT : 0 ≤ endpointWidth D.N := Real.rpow_nonneg (by positivity) _
  have hf : ∀ s, ν s ≠ ⊤ := fun s => ((measure_mono (subset_univ s)).trans_lt
    (freeMeasure_univ_lt_top D)).ne
  have hpair : ∀ x ∈ A ∩ E.carrier, ∀ y ∈ A ∩ E.carrier, x ≤ y →
      ν (Icc x y) ≤ ENNReal.ofReal (endpointWidth D.N) := by
    rintro x ⟨hx, hxc⟩ y ⟨hy, hyc⟩ hxy
    have hw := (hE.overlayData O hO).2.2 _ (List.getElem_mem a.2.1.isLt)
      y hy.1.2 x hx.1.2 hyc hxc
    exact (ENNReal.le_ofReal_iff_toReal_le (hf _) hT).2
      ((hCDF x y hxy).trans ((le_abs_self _).trans hw.2))
  have hμ : E.measure.restrict A univ ≤ ν (A ∩ E.carrier) := by
    rw [← hE.carried, Measure.restrict_restrict' E.carrierBorel, Measure.restrict_apply_univ]
    exact (hE.submeasure.trans Measure.restrict_le_self) _
  rw [extractionPieceV2_eq_restrict_slot, measureReal_def]
  change (E.measure.restrict A univ).toReal ≤ endpointWidth D.N
  have hu := hμ.trans (measure_le_of_interval_bounds ν (A ∩ E.carrier) _ hpair)
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu) ENNReal.ofReal_ne_top).2 hu
    |>.trans_eq (ENNReal.toReal_ofReal hT)

private theorem flatMap_select_range {α : Type*} (f : ℕ → List α) {n j : ℕ} (hj : j < n) :
    (List.range n).flatMap (fun k => if k = j then f k else []) = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : (List.range n).flatMap (fun k => if k = n then f k else []) = [] := by
      apply List.flatMap_eq_nil_iff.2
      intro k hk
      simp [(List.mem_range.1 hk).ne]
    rw [List.range_succ, List.flatMap_append]
    by_cases he : j = n
    · subst j
      simp [h]
    · have hj' : j < n := by omega
      simp [ih hj', Ne.symm he]

private theorem filter_extractionRowsV2 (η : Measure Level) (a b d J c p g : ℕ) :
    (extractionRowsV2 η a b d J).filter
      (fun R => decide (R.core = c ∧ R.part = p ∧ R.gapBin = g)) =
    if a = c then if b = p then if d = g then extractionRowsV2 η a b d J else [] else [] else [] := by
  by_cases ha : a = c <;> by_cases hb : b = p <;> by_cases hd : d = g <;>
    simp [extractionRowsV2, ha, hb, hd] <;>
    intro r h k hk hr <;> subst r <;> simp_all

private theorem extractIndexedV2_filter {D : Trial} {E : ExtractionInput} {O : Overlay}
    {K : ℝ} (hO : E.overlay = some O) {c p g : ℕ}
    (hc : c < E.cores.length) (hp : p < O.parts.length) (hg : g < E.gapDepth) :
    (extractIndexedV2 D E K).pieces.filter
      (fun R => decide (R.core = c ∧ R.part = p ∧ R.gapBin = g)) =
    extractionRowsV2 (extractionPieceV2 D E O c p g) c p g (exteriorDepth D.N K) := by
  simp only [extractIndexedV2, hO, List.filter_flatMap, filter_extractionRowsV2]
  have hcollapse : ∀ a b,
      ((List.range E.gapDepth).flatMap fun d => if a = c then if b = p then
          if d = g then extractionRowsV2 (extractionPieceV2 D E O a b d) a b d (exteriorDepth D.N K)
          else [] else [] else []) =
        if a = c then if b = p then
          extractionRowsV2 (extractionPieceV2 D E O a b g) a b g (exteriorDepth D.N K)
        else [] else [] := by
    intro a b
    by_cases ha : a = c <;> by_cases hb : b = p <;> simp [ha, hb, flatMap_select_range _ hg]
  simp_rw [hcollapse]
  have hcollapse' : ∀ a,
      ((List.range O.parts.length).flatMap fun b => if a = c then
        if b = p then extractionRowsV2 (extractionPieceV2 D E O a b g) a b g (exteriorDepth D.N K)
        else [] else []) = if a = c then
          extractionRowsV2 (extractionPieceV2 D E O a p g) a p g (exteriorDepth D.N K) else [] := by
    intro a
    by_cases ha : a = c <;> simp [ha, flatMap_select_range _ hp]
  simp_rw [hcollapse', flatMap_select_range _ hc]

theorem extraction_residual_of_deps (ranks : SKPortable.RectangleTruncationStatement)
    (partition : SKPortable.DyadicRankPartitionStatement)
    {D : Trial} {E : ExtractionInput} {O : Overlay} {i : ℕ} {K : ℝ}
    (hE : ExtractionRankDomain D E i) (hO : E.overlay = some O) {c p g : ℕ}
    (hc : c < E.cores.length) (hp : p < O.parts.length) (hg : g < E.gapDepth) :
    let X := extractIndexedV2 D E K
    let η := extractionPieceV2 D E O c p g
    let b := η.real univ
    let residual := rankSlice η (b - b/(2:ℝ)^X.depth) b
    let rows := X.pieces.filter (fun r => decide (r.core = c ∧ r.part = p ∧ r.gapBin = g))
    (rows.map (fun r => (rectangleLaw r.piece r.rankIndex).map Prod.snd)).sum + residual = η ∧
      residual.real univ = b/(2:ℝ)^X.depth := by
  let J := exteriorDepth D.N K
  let η := extractionPieceV2 D E O c p g
  let b := η.real univ
  have hfin : η univ < ⊤ :=
    (extractionPieceV2_le D E O c p g univ).trans_lt (extractionMeasure_univ_lt_top hE)
  have hdepth : (extractIndexedV2 D E K).depth = J := by simp [extractIndexedV2, hO, J]
  simp only [hdepth, extractIndexedV2_filter hO hc hp hg]
  have hassoc : ((extractionRowsV2 η c p g J).map
      (fun r => (rectangleLaw r.piece r.rankIndex).map Prod.snd)).sum =
      (SKPortable.truncatedRectangleLaw η J).map Prod.snd := by
    unfold extractionRowsV2
    split
    · rw [SKPortable.truncatedRectangleLaw, Measure.map_finset_sum measurable_snd.aemeasurable]
      simp [List.map_map, Function.comp_def, sum_map_range]
      rfl
    · rename_i hn
      have hz := measure_eq_zero_of_real_univ_not_pos hfin hn
      rw [hz]
      simp [SKPortable.truncatedRectangleLaw, show ∀ j, SKPortable.rectangleLaw 0 j = 0 from rectangleLaw_zero]
  change _ + rankSlice η (b - b / (2 : ℝ)^J) b = η ∧ _
  rw [hassoc]
  refine ⟨(ranks η J hfin).1, ?_⟩
  change (rankSlice η (b - b / (2 : ℝ)^J) b).real univ = _
  rw [measureReal_def, show (rankSlice η (b - b / (2 : ℝ)^J) b) univ =
    ENNReal.ofReal (b / (2 : ℝ)^J) from (partition η J hfin).2.2,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg (by positivity))]

def ExtractionParityAssemblyStatement : Prop :=
  SKPortable.RectangleMassMarginalsStatement → SKPortable.RectangleParityScheduleStatement →
  ∀ (D : Trial) (E : ExtractionInput) (i : ℕ) (K : ℝ),
    ExtractionRankDomain D E i → OrderedParityLists (extractIndexedV2 D E K)

def ExtractionGeometryStatementV2 : Prop :=
  ∀ (D : Trial) (E : ExtractionInput) (i : ℕ) (K : ℝ),
    2 ≤ D.N → 0 < D.ρ → 0 < K → Measurable (multiplierGap D) →
    (∀ x y : Level, x ≤ y → (freeMeasure D).real (Icc x y) ≤ cdf D y - cdf D x) →
    ∀ (sources : List OwnedInterval) (physicalOrigin cdfOrigin : ℝ),
    ExtractionDomainV2 D E i sources physicalOrigin cdfOrigin →
    let X := extractIndexedV2 D E K
    let π := orderedTest X
    X.input = E.measure ∧ X.overlay = E.overlay ∧ X.depth = exteriorDepth D.N K ∧
    π.map Prod.snd ≤ E.measure ∧ π.map Prod.fst ≤ (2:ℝ≥0∞) • E.measure ∧
    E.measure.real univ - π.real univ = ((2:ℝ)^X.depth)⁻¹ * E.measure.real univ ∧
    (∀ᵐ z ∂π, z.2 < z.1 ∧ (z.1:ℝ)-(z.2:ℝ) ≤ endpointWidth D.N ∧
      (freeMeasure D).real (Icc z.2 z.1) ≤ endpointWidth D.N ∧
      multiplierGap D z.1 / multiplierGap D z.2 ∈ Icc (1/2:ℝ) 2) ∧
    (∀ w : Level, π.real {z | z.2 ≤ w ∧ w ≤ z.1} ≤ endpointWidth D.N) ∧
    (π = 0 ↔ E.measure = 0) ∧
    (∀ R ∈ X.pieces,
      (rectangleLaw R.piece R.rankIndex).real univ = sliceMass (R.piece.real univ) R.rankIndex ∧
      sliceMass (R.piece.real univ) R.rankIndex ≤ 2 * endpointWidth D.N) ∧
    (∀ O, E.overlay = some O → ∀ c p g : ℕ, c < E.cores.length → p < O.parts.length →
      g < E.gapDepth →
      let η := extractionPieceV2 D E O c p g
      let b := η.real univ
      let residual := rankSlice η (b - b/(2:ℝ)^X.depth) b
      let rows := X.pieces.filter (fun r => decide (r.core = c ∧ r.part = p ∧ r.gapBin = g))
      (rows.map (fun r => (rectangleLaw r.piece r.rankIndex).map Prod.snd)).sum + residual = η ∧
      residual.real univ = b/(2:ℝ)^X.depth) ∧
    (∀ O, E.overlay = some O → O.parts.length ≤ 2 * O.counted.card + 1) ∧
    OrderedParityLists X

private theorem extractionGeometryV2_of_parity
    (partition : SKPortable.DyadicRankPartitionStatement)
    (mass : SKPortable.RectangleMassMarginalsStatement)
    (strict : SKPortable.RectangleStrictOrderStatement)
    (ranks : SKPortable.RectangleTruncationStatement)
    (schedule : SKPortable.RectangleParityScheduleStatement)
    (parity : ExtractionParityAssemblyStatement) : ExtractionGeometryStatementV2 := by
  intro D E i K hN hρ hK hm hCDF sources physicalOrigin cdfOrigin hE
  have h := hE.ranks hρ
  obtain ⟨hi, ho, hd⟩ := extractIndexedV2_metadata (D := D) (K := K) h.noOverlay
  obtain ⟨hsnd, hfst, htail, hzero⟩ := extraction_marginals_of_deps ranks hN hK hm h
  have hstrip := extraction_strip_of_deps (K := K) ranks strict hρ hm hCDF h
  refine ⟨hi, ho, hd, hsnd, hfst, htail, hstrip, ?_, hzero, ?_, ?_, ?_, parity mass schedule D E i K h⟩
  · intro w
    let π := orderedTest (extractIndexedV2 D E K)
    let T := endpointWidth D.N
    have hT : 0 ≤ T := Real.rpow_nonneg (by positivity) _
    have hν : ∀ᵐ z ∂π, (freeMeasure D) (Icc z.2 z.1) ≤ ENNReal.ofReal T := by
      filter_upwards [hstrip] with z hz
      exact (ENNReal.le_ofReal_iff_toReal_le
        (((measure_mono (subset_univ _)).trans_lt (freeMeasure_univ_lt_top D)).ne) hT).2 hz.2.2.1
    have hw := extraction_fixed_crossing (freeMeasure D) π (ENNReal.ofReal T)
      (hsnd.trans (h.submeasure.trans Measure.restrict_le_self)) hν w
    exact ENNReal.toReal_le_of_le_ofReal hT hw
  · intro R hR
    cases hO : E.overlay with
    | none => simp [extractIndexedV2, hO, emptyIndexedTest] at hR
    | some O =>
      obtain ⟨hc, hp, hg, _, hpiece⟩ := (extractIndexedV2_mem_iff hO).1 hR
      let a : ExtractionSlot E O := (⟨R.core, hc⟩, ⟨R.part, hp⟩, ⟨R.gapBin, hg⟩)
      have hb := extractionPieceV2_mass_bound hCDF h hO a
      have hr : R.piece.real univ ≤ endpointWidth D.N := hpiece ▸ hb
      have hf : R.piece univ < ⊤ := by
        rw [hpiece]
        exact (extractionPieceV2_le D E O R.core R.part R.gapBin univ).trans_lt (extractionMeasure_univ_lt_top h)
      have hpow : 1 ≤ (2 : ℝ)^R.rankIndex := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      constructor
      · rw [measureReal_def, show rectangleLaw R.piece R.rankIndex univ =
          ENNReal.ofReal (sliceMass (R.piece.real univ) R.rankIndex) from
          (mass R.piece R.rankIndex hf R.piecePositive R.positiveIndex).2.2.1]
        exact ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg (by positivity))
      · have hle := (div_le_self (show 0 ≤ R.piece.real univ from measureReal_nonneg) hpow).trans hr
        have hT : 0 ≤ endpointWidth D.N := Real.rpow_nonneg (by positivity) _
        exact hle.trans (by linarith)
  · intro O hO c p g hc hp hg
    exact extraction_residual_of_deps ranks partition h hO hc hp hg
  · intro O hO
    have hov := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 O hO
    exact extraction_overlay_count hov.1

private theorem extraction_piece_support_of_part {D : Trial} {E : ExtractionInput} {O : Overlay}
    (c : Fin E.cores.length) (p : Fin O.parts.length) (g : Fin E.gapDepth) :
    (extractionPieceV2 D E O c p g).support ⊆ closure O.parts[p.val] := by
  rw [extractionPieceV2_eq_restrict_slot D E O (c, p, g)]
  intro q hq
  apply closure_mono (s := extractionSlotSet D E O (c, p, g)) (t := O.parts[p.val]) _
    (Measure.support_restrict_subset hq).1
  exact fun _ h => h.1.2

private theorem closure_orderedParts {parts : List (Set Level)} (h : OrderedParts parts)
    {a b : Fin parts.length} (hab : a < b) {x y : Level}
    (hx : x ∈ closure parts[a.val]) (hy : y ∈ closure parts[b.val]) : x ≤ y := by
  have hleft : parts[a.val] ⊆ Iic y := by
    intro z hz
    have hright : parts[b.val] ⊆ Ici z := fun _ hw => h.2.2 a b hab z hz _ hw
    exact closure_minimal hright isClosed_Ici hy
  exact closure_minimal hleft isClosed_Iic hx

theorem extractionParityAssembly : ExtractionParityAssemblyStatement := by
  intro mass schedule D E i K hE
  let X := extractIndexedV2 D E K
  let I := Fin X.pieces.length
  let row : I → Rectangle := fun a => X.pieces[a.val]
  have hR (a : I) : row a ∈ X.pieces := List.getElem_mem a.isLt
  have hfin (a : I) : (row a).piece univ < ⊤ := by
    cases ho : E.overlay with
    | none => simpa [X, extractIndexedV2, ho, emptyIndexedTest] using hR a
    | some O =>
      rw [((extractIndexedV2_mem_iff ho).1 (hR a)).2.2.2.2]
      exact (extractionPieceV2_le D E O _ _ _ univ).trans_lt (extractionMeasure_univ_lt_top hE)
  let _ : ∀ a : I, IsProbabilityMeasure (representativeLaw (row a)) := fun a =>
    (mass _ _ (hfin a) (row a).piecePositive (row a).positiveIndex).2.2.2
  let P := representativeLists X
  have hP : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Measure.pi fun a : I => representativeLaw (row a))
    infer_instance
  have hmap (a : I) : P.map (Function.eval a) = representativeLaw (row a) :=
    (measurePreserving_eval (μ := fun a : I => representativeLaw (row a)) a).map_eq
  refine ⟨hP, ?_⟩
  change ∀ᵐ r ∂P, ∀ a b : I, (row a).core = (row b).core → (row a).gapBin = (row b).gapBin →
    (row a).rankIndex % 2 = (row b).rankIndex % 2 →
      ((row a).part < (row b).part ∨ ((row a).part = (row b).part ∧
        (row a).rankIndex < (row b).rankIndex)) → (r a).1 ≤ (r b).2
  simp only [ae_all_iff]
  intro a b hcore hgap hpar hlt
  cases ho : E.overlay with
  | none => simpa [X, extractIndexedV2, ho, emptyIndexedTest] using hR a
  | some O =>
    obtain ⟨haC, haP, haG, _, haη⟩ := (extractIndexedV2_mem_iff ho).1 (hR a)
    obtain ⟨hbC, hbP, hbG, _, hbη⟩ := (extractIndexedV2_mem_iff ho).1 (hR b)
    let ix : Fin 2 → I := ![a,b]
    let η := fun p => extractionPieceV2 D E O (row a).core p (row a).gapBin
    let piece := fun k => (row (ix k)).part
    let index := fun k => (row (ix k)).rankIndex
    let sample := fun (k : Fin 2) (r : I → Level × Level) => r (ix k)
    have hη (k : Fin 2) : (row (ix k)).piece = η (piece k) := by
      fin_cases k
      · exact haη
      · simpa [η, piece, ix, ← hcore, ← hgap] using hbη
    have h01 : (0 : Fin 2) < 1 := by decide
    have hpieces : ∀ k l : Fin 2, k < l → piece k ≤ piece l := by
      intro k l hkl
      fin_cases k <;> fin_cases l <;> simp at hkl
      change (row a).part ≤ (row b).part
      exact hlt.elim Nat.le_of_lt (fun h => h.1.le)
    have hind : ∀ k l : Fin 2, k < l → piece k = piece l → index k < index l ∧ index k % 2 = index l % 2 := by
      intro k l hkl he
      fin_cases k <;> fin_cases l <;> simp at hkl
      change (row a).part = (row b).part at he
      exact ⟨hlt.resolve_left (Nat.not_lt_of_ge he.ge) |>.2, hpar⟩
    have hsup : ∀ k l : Fin 2, k < l → piece k < piece l →
        ∀ x ∈ (η (piece k)).support, ∀ y ∈ (η (piece l)).support, x ≤ y := by
      intro k l hkl hp x hx y hy
      fin_cases k <;> fin_cases l <;> simp at hkl
      change (row a).part < (row b).part at hp
      have hx' := extraction_piece_support_of_part (D := D) (E := E) (O := O)
        ⟨(row a).core, haC⟩ ⟨(row a).part, haP⟩ ⟨(row a).gapBin, haG⟩ hx
      have hy' := extraction_piece_support_of_part (D := D) (E := E) (O := O)
        ⟨(row a).core, haC⟩ ⟨(row b).part, hbP⟩ ⟨(row a).gapBin, haG⟩ hy
      exact closure_orderedParts (hE.overlayData O ho).1 hp hx' hy'
    have hlaw (k : Fin 2) : (η (piece k)) univ < ⊤ ∧ 0 < (η (piece k)).real univ ∧
        (∀ q : Level, (η (piece k)) {q} = 0) ∧ 1 ≤ index k ∧ Measurable (sample k) ∧
        P.map (sample k) = SKPortable.normalizedRectangleLaw (η (piece k)) (index k) := by
      rw [← hη k]
      refine ⟨hfin (ix k), (row (ix k)).piecePositive, ?_, (row (ix k)).positiveIndex,
        measurable_pi_apply (ix k), hmap (ix k)⟩
      intro q
      rw [hη k]
      exact le_antisymm ((extractionPieceV2_le D E O _ _ _ {q}).trans_eq (hE.atomless q)) bot_le
    filter_upwards [schedule P 2 η piece index sample hlaw hpieces hind hsup] with r hr
    exact hr.2 0 1 h01

theorem extractionGeometryV2_of_deps :
    SKPortable.DyadicRankPartitionStatement →
    SKPortable.RectangleMassMarginalsStatement →
    SKPortable.RectangleStrictOrderStatement →
    SKPortable.RectangleTruncationStatement →
    SKPortable.RectangleParityScheduleStatement → ExtractionGeometryStatementV2 := by
  intro partition mass strict ranks schedule
  exact extractionGeometryV2_of_parity partition mass strict ranks schedule extractionParityAssembly

private theorem extraction_positive_core_unique {D : Trial} {E : ExtractionInput} {O : Overlay}
    {i : ℕ} {sources : List OwnedInterval} {physicalOrigin cdfOrigin : ℝ}
    (hE : ExtractionDomainV2 D E i sources physicalOrigin cdfOrigin) (hO : E.overlay = some O)
    (c d : Fin E.cores.length) (p : Fin O.parts.length) (g k : Fin E.gapDepth)
    (hcg : 0 < (extractionPieceV2 D E O c p g).real univ)
    (hdk : 0 < (extractionPieceV2 D E O d p k).real univ) : c = d := by
  have hsrc := hE.2.2.2.2.1
  have hdisj := hE.2.2.2.2.2.2.2.1
  have hov := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 O hO).1
  have hOld : OverlayOn D O := hov.2.2.2.2.2.2.2
  have hgenerator : ownedLevels E.cores[d.val] ∈ O.generators := by
    have hs : E.cores[d.val] ∈ O.coreSources := hov.2.1.symm ▸ (hsrc _ (List.getElem_mem d.isLt)).2
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ hs))
  rw [extractionPieceV2_eq_restrict_slot D E O (c,p,g)] at hcg
  rw [extractionPieceV2_eq_restrict_slot D E O (d,p,k)] at hdk
  have hnonempty : ∀ A : Set Level, 0 < (E.measure.restrict A).real univ → A.Nonempty := by
    intro A hp
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.1 h] at hp
  obtain ⟨x, hx⟩ := hnonempty _ hcg
  obtain ⟨y, hy⟩ := hnonempty _ hdk
  have hsame := (hOld.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem p.isLt) x hx.1.2 y hy.1.2).1
  by_contra hcd
  exact Set.disjoint_left.1 (hdisj c d hcd) hx.1.1 ((hsame _ hgenerator).2 hy.1.1)

theorem extraction_rectangle_count {D : Trial} {E : ExtractionInput} {i : ℕ} {K : ℝ}
    {O : Overlay} {sources : List OwnedInterval} {physicalOrigin cdfOrigin : ℝ}
    (hE : ExtractionDomainV2 D E i sources physicalOrigin cdfOrigin)
    (hO : E.overlay = some O) :
    (extractIndexedV2 D E K).pieces.length ≤ O.parts.length * gapDepthV2 D * exteriorDepth D.N K := by
  let J := exteriorDepth D.N K
  let pos := fun c p g => 0 < (extractionPieceV2 D E O c p g).real univ
  let w := fun c p g => (extractionRowsV2 (extractionPieceV2 D E O c p g) c p g J).length
  have hw (c p g : ℕ) : w c p g = if pos c p g then J else 0 := by
    dsimp only [w, pos, extractionRowsV2]
    split <;> simp
  have hbound (c p : ℕ) : (∑ g ∈ Finset.range E.gapDepth, w c p g) ≤ E.gapDepth * J := by
    calc
      _ ≤ ∑ g ∈ Finset.range E.gapDepth, J := by
        apply Finset.sum_le_sum
        intro g _
        rw [hw]
        split <;> omega
      _ = _ := by simp
  have hpbound (p : ℕ) (hp : p ∈ Finset.range O.parts.length) :
      (∑ c ∈ Finset.range E.cores.length, ∑ g ∈ Finset.range E.gapDepth, w c p g) ≤ E.gapDepth * J := by
    by_cases H : ∃ c ∈ Finset.range E.cores.length, ∃ g ∈ Finset.range E.gapDepth, pos c p g
    · obtain ⟨c, hc, g, hg, hpos⟩ := H
      rw [Finset.sum_eq_single c]
      · exact hbound c p
      · intro d hd hdc
        apply Finset.sum_eq_zero
        intro k hk
        rw [hw, ite_eq_right]
        intro hdk
        have h := extraction_positive_core_unique hE hO
          ⟨d, Finset.mem_range.1 hd⟩ ⟨c, Finset.mem_range.1 hc⟩ ⟨p, Finset.mem_range.1 hp⟩
          ⟨k, Finset.mem_range.1 hk⟩ ⟨g, Finset.mem_range.1 hg⟩ hdk hpos
        exact (hdc (congrArg Fin.val h)).elim
      · exact fun hn => (hn hc).elim
    · have hzero : (∑ c ∈ Finset.range E.cores.length, ∑ g ∈ Finset.range E.gapDepth, w c p g) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        apply Finset.sum_eq_zero
        intro g hg
        rw [hw, ite_eq_right (fun hg' => H ⟨c,hc,g,hg,hg'⟩)]
      rw [hzero]
      exact Nat.zero_le _
  have hlen : (extractIndexedV2 D E K).pieces.length =
      ∑ c ∈ Finset.range E.cores.length, ∑ p ∈ Finset.range O.parts.length,
        ∑ g ∈ Finset.range E.gapDepth, w c p g := by
    simp only [extractIndexedV2, hO, List.length_flatMap, sum_map_range, w, J]
  calc
    _ = ∑ p ∈ Finset.range O.parts.length, ∑ c ∈ Finset.range E.cores.length,
        ∑ g ∈ Finset.range E.gapDepth, w c p g := hlen.trans Finset.sum_comm
    _ ≤ ∑ p ∈ Finset.range O.parts.length, E.gapDepth * J := Finset.sum_le_sum hpbound
    _ = _ := by simp [hE.2.2.2.1, J, Nat.mul_assoc]

end SKUpper
