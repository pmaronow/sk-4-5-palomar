module
public import SKUpper.Assemblies.VI.ReservedRawFixedJointSectionV1
public import SKUpper.Statements.VI.ReservedClassSevenRawPrefixGroupingV4
import all SKUpper.Assemblies.VI.ReservedRawFixedJointSectionV1
import all SKUpper.Assemblies.VI.ReservedPairedSlotBoundsV4

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper SKUpper.Marked
open scoped BigOperators ENNReal Classical

namespace SKUpper.Route

structure RawFixedJointCoverGroupV1 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a)
    (J : ℕ) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount) (band n : ℕ) where
  index : Fin n ↪ Fin (cover.count true J)
  sameKey : ∀ j, (cover.pieces true J (index j)).key = key
  sameSlot : ∀ j, (sameKey j ▸ (cover.pieces true J (index j)).term.native.slot : Fin key.rankCount) = slot
  sameBand : ∀ j, (cover.pieces true J (index j)).bands
    (cover.pieces true J (index j)).term.native.slot = band
  route : ∀ j, (cover.pieces true J (index j)).route = .fixedJoint

def rawFixedJointMatchingCoverIndices {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a) (J : ℕ)
    (key : ReservedSourceKeyV2) (slot : Fin key.rankCount) (band : ℕ)
    (family : Finset (Fin (cover.count true J))) : Finset (Fin (cover.count true J)) :=
  family.filter fun j =>
    let P := cover.pieces true J j
    ∃ h : P.key = key, (h ▸ P.term.native.slot : Fin key.rankCount) = slot ∧
      P.bands P.term.native.slot = band ∧ P.route = .fixedJoint

def rawFixedJointMatchingCoverGroup {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C V a) (J : ℕ)
    (key : ReservedSourceKeyV2) (slot : Fin key.rankCount) (band : ℕ)
    (family : Finset (Fin (cover.count true J))) :
    RawFixedJointCoverGroupV1 cover J key slot band
      (rawFixedJointMatchingCoverIndices cover J key slot band family).card := by
  let S := rawFixedJointMatchingCoverIndices cover J key slot band family
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have h (j : Fin S.card) := (Finset.mem_filter.mp (e j).property).2
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun j => (h j).choose,?_,?_,?_⟩
  · exact fun j => (h j).choose_spec.1
  · exact fun j => (h j).choose_spec.2.1
  · exact fun j => (h j).choose_spec.2.2

namespace RawFixedJointCoverGroupV1

variable {D : Trial} {π : Measure (Level × Level)} {i J band n : ℕ} {C V a : ℝ}
  {cover : ReservedReceiverCoverV2 D π i C V a} {key : ReservedSourceKeyV2}
  {slot : Fin key.rankCount} (group : RawFixedJointCoverGroupV1 cover J key slot band n)

def piece (j : Fin n) : ReservedPairedNativePieceV3 D π a true cover.paired key :=
  group.sameKey j ▸ (cover.pieces true J (group.index j)).term

def nativeLabel (j : Fin n) (y : key.Labels) : (cover.pieces true J (group.index j)).key.Labels :=
  (group.sameKey j).symm ▸ y

private theorem piece_slot_aux {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key key' : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key') (e : key' = key) :
    (e ▸ P : ReservedPairedNativePieceV3 D π a true paired key).native.slot =
        (e ▸ P.native.slot : Fin key.rankCount) := by cases e; rfl

theorem piece_slot (j : Fin n) : (group.piece j).native.slot = slot :=
  (piece_slot_aux _ _).trans (group.sameSlot j)

private theorem piece_occupied_aux {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key key' : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key') (e : key' = key) :
    (e ▸ P : ReservedPairedNativePieceV3 D π a true paired key).native.occupied =
        (e ▸ P.native.occupied : Set key.Labels) := by cases e; rfl

theorem disjoint_piece : Pairwise fun j k =>
    Disjoint (group.piece j).native.occupied (group.piece k).native.occupied := by
  obtain ⟨part,hpart⟩ := cover.partition true J key
  have hEq (j : Fin n) : part.piece (group.index j) = (group.piece j).native.occupied := by
    have hj := hpart (group.index j)
    change (if h : (cover.pieces true J (group.index j)).key = key then
      part.piece (group.index j) = h ▸ (cover.pieces true J (group.index j)).term.native.occupied
      else part.piece (group.index j) = ∅) at hj
    rw [dite_eq_left (group.sameKey j)] at hj
    exact hj.trans (piece_occupied_aux _ _).symm
  intro j k hjk
  rw [← hEq j, ← hEq k]
  exact part.disjoint_piece (fun h => hjk (group.index.injective h))

private theorem native_transport_aux {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key key' : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key') (e : key' = key) (y : key.Labels) :
    let y' : key'.Labels := e.symm ▸ y
    let Q : ReservedPairedNativePieceV3 D π a true paired key := e ▸ P
    (y' ∈ P.native.occupied ↔ y ∈ Q.native.occupied) ∧ y'.1 = y.1 ∧
    P.native.paying.coefficient y' = Q.native.paying.coefficient y ∧
    P.native.paying.testLaw y' = Q.native.paying.testLaw y := by cases e; simp

theorem native_transport (j : Fin n) (y : key.Labels) :
    let P := (cover.pieces true J (group.index j)).term
    let y' := group.nativeLabel j y
    (y' ∈ P.native.occupied ↔ y ∈ (group.piece j).native.occupied) ∧ y'.1 = y.1 ∧
    P.native.paying.coefficient y' = (group.piece j).native.paying.coefficient y ∧
    P.native.paying.testLaw y' = (group.piece j).native.paying.testLaw y :=
  native_transport_aux _ _ _

private theorem native_coordinates_aux {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key k₀ k₁ : ReservedSourceKeyV2}
    (P₀ : ReservedPairedNativePieceV3 D π a true paired k₀)
    (P₁ : ReservedPairedNativePieceV3 D π a true paired k₁)
    (e₀ : k₀ = key) (e₁ : k₁ = key) (slot : Fin key.rankCount)
    (h₀ : (e₀ ▸ P₀.native.slot : Fin key.rankCount) = slot)
    (h₁ : (e₁ ▸ P₁.native.slot : Fin key.rankCount) = slot)
    (base : key.Labels) (w₀ w : ℝ) :
    let e := e₁.trans e₀.symm
    let anchor : k₀.Labels := e₀.symm ▸ rawFixedJointSectionLabel base slot w₀
    let y : k₁.Labels := e₁.symm ▸ rawFixedJointSectionLabel base slot w
    let used : k₀.Labels := e ▸ y
    (e ▸ P₁.native.slot : Fin k₀.rankCount) = P₀.native.slot ∧
    used.2 P₀.native.slot = w ∧
    ∀ j, j ≠ P₀.native.slot → used.2 j = anchor.2 j := by
  cases e₀
  cases e₁
  subst slot
  refine ⟨h₁, by simp [rawFixedJointSectionLabel], ?_⟩
  intro j hj
  simp [rawFixedJointSectionLabel,hj]

theorem native_coordinates (j₀ j : Fin n) (base : key.Labels) (w₀ w : ℝ) :
    let P₀ := cover.pieces true J (group.index j₀)
    let P := cover.pieces true J (group.index j)
    let e := (group.sameKey j).trans (group.sameKey j₀).symm
    let anchor := group.nativeLabel j₀ (rawFixedJointSectionLabel base slot w₀)
    let y := group.nativeLabel j (rawFixedJointSectionLabel base slot w)
    let used : P₀.key.Labels := e ▸ y
    (e ▸ P.term.native.slot : Fin P₀.key.rankCount) = P₀.term.native.slot ∧
    used.2 P₀.term.native.slot = w ∧
    ∀ j', j' ≠ P₀.term.native.slot → used.2 j' = anchor.2 j' :=
  native_coordinates_aux _ _ _ _ slot (group.sameSlot j₀) (group.sameSlot j) base w₀ w

end RawFixedJointCoverGroupV1

private theorem rawJointTerminal_memLp {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} (ha : 0 ≤ a) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key)
    {y : key.Labels} (hy : y ∈ P.native.occupied)
    {Ω : ReservedMeasuredTypeV2} (Q : ProbabilityMeasure Ω.carrier)
    {Z : Ω.carrier → ℝ} (hZ : Measurable Z)
    (hLaw : Q.toMeasure.map Z = (P.native.paying.testLaw y).map (fun x => x.2.1)) :
    MemLp Z 2 Q.toMeasure := by
  let M := P.native.source y
  let X := M.reservedSummand
  let read := fun z : ObservedTreeSample D.N M.second.arity 3 =>
    P.native.test y (z.1, z.2.1 ∘ P.native.draw y, z.2.2)
  have hread : Measurable read := Marked.measurable_sourceObservationRead P.native.source
    P.native.draw P.native.test (P.native.testMeasurable y hy)
  have hNative : ∀ z, |(read z).2.1| ≤ 8 := by
    intro z
    rw [show (read z).2.1 = (reservedReplacementPair (D := D) y.1.2 a X
      key.originalFirst key.freshPart true z).1 from congrArg Prod.fst (P.tests y hy z)]
    let O := if key.originalFirst then X.first else X.second
    let w : Fin 3 := if key.originalFirst then 1 else 2
    have hP : |physicalProtectedPart y.1.2 X z .whole| ≤ 2 :=
      centeredPairClip_abs_leV4 D _ _ _
    have hO := physicalPairPart_abs_leV4 D X.history.original O z.1 z.2.1 (z.2.2 w) .prefix
    have hU := reservedWholeSlot_abs_leV4 a ha y.1.2 X key.originalFirst z
    change |physicalProtectedPart y.1.2 X z .whole *
      physicalPairPart D X.history.original O z.1 z.2.1 (z.2.2 w) .prefix -
        reservedWholeSlot a y.1.2 X key.originalFirst z| ≤ 8
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul hP hO (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hSet : MeasurableSet {u : ℝ | |u| ≤ 8} := measurableSet_le measurable_id.abs measurable_const
  have hNativeAE : ∀ᵐ x ∂P.native.paying.testLaw y, |x.2.1| ≤ 8 :=
    (ae_map_iff hread.aemeasurable (measurable_snd.fst hSet)).2 (.of_forall hNative)
  have hZAe : ∀ᵐ x ∂Q.toMeasure, |Z x| ≤ 8 := by
    rw [← ae_map_iff hZ.aemeasurable hSet, hLaw]
    exact (ae_map_iff measurable_snd.fst.aemeasurable hSet).2 hNativeAE
  exact MemLp.of_bound hZ.aestronglyMeasurable 8
    (hZAe.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)

private theorem rawFixedJointSquare_on_model {D : Trial} {q : Level}
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) (y : key.Labels)
    {Z : RawFixedJointSample D → ℝ} (hZ : Measurable Z)
    (hMarginal : (rawFixedJointModelLaw D q).map Z = (P.native.paying.testLaw y).map
      (fun x => x.2.1)) :
    (∫ x, (Z x)^2 ∂rawFixedJointModelLaw D q) =
      ∫ x, (x.2.1)^2 ∂P.native.paying.testLaw y := by
  have hSquare : Measurable (fun r : ℝ => r ^ 2) := measurable_id.pow_const 2
  rw [← integral_map hZ.aemeasurable hSquare.aestronglyMeasurable, hMarginal,
    integral_map measurable_snd.fst.aemeasurable hSquare.aestronglyMeasurable]

variable {D : Trial} {K : Constants D.β} {tag : TrialClass}
  {π : Measure (Level × Level)} {i J band n : ℕ} {C V a : ℝ}
  {cover : ReservedReceiverCoverV2 D π i C V a} {key : ReservedSourceKeyV2}
  {slot : Fin key.rankCount} (group : RawFixedJointCoverGroupV1 cover J key slot band n)
  (base : key.Labels) {o : Level} {B : ℝ}

theorem rawFixedJointRankCellOn_of_nonzero
    (domain : sourceTestDomain D K tag) (ha : 0 ≤ a)
    (hqo : base.1.2 ≤ o) (hPrefix : key.freshPart = .prefix) (hB : 0 ≤ B)
    (hOriginal : ∀ j w, let y := rawFixedJointSectionLabel base slot w
      y ∈ (group.piece j).native.occupied → reservedOriginalMeetV2 key ((group.piece j).native.source y) = o)
    (hMeet : ∀ j w, let y := rawFixedJointSectionLabel base slot w
      y ∈ (group.piece j).native.occupied → let M := (group.piece j).native.source y
      let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (hBound : ∀ j w, rawFixedJointSectionLabel base slot w ∈ (group.piece j).native.occupied →
      |(group.piece j).native.paying.coefficient (rawFixedJointSectionLabel base slot w)| ≤ B)
    (w₀ : ℝ) (hNonzero : rawFixedJointSectionWeight group.piece base slot w₀ ≠ 0) :
    ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint base.1,
      cell.band = band ∧ cell.bound = B ∧ cell.weight = rawFixedJointSectionWeight group.piece base slot ∧
      cell.value = (∫ w, rawFixedJointSectionWeight group.piece base slot w *
        (∫ x, rawFixedJointExterior D a base.1.2 o (rawFixedJointModelRead D base.1.2 o base.1.2 x) *
          centeredSelf D (freeQuantile D w) x.1 ∂rawFixedJointModelLaw D base.1.2)
        ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)) ∧
      (∫ x, (cell.terminal x)^2 ∂cell.law.toMeasure) =
        ∫ x, (x.2.1)^2 ∂(cover.pieces true J cell.anchorPiece).term.native.paying.testLaw cell.anchor := by
  have hNative := rawFixedJointSectionWeight_native group.piece base slot domain hqo hPrefix
    group.piece_slot group.disjoint_piece hOriginal hMeet
  obtain ⟨j₀,hj₀,-,-⟩ := hNative w₀ hNonzero
  let y₀ := rawFixedJointSectionLabel base slot w₀
  let anchorPiece := cover.pieces true J (group.index j₀)
  let anchor := group.nativeLabel j₀ y₀
  obtain ⟨hOcc₀,hExterior₀,-,hLaw₀⟩ := group.native_transport j₀ y₀
  have hAnchor : anchor ∈ anchorPiece.term.native.occupied := hOcc₀.2 hj₀
  let q := base.1.2
  let Z := fun x : RawFixedJointSample D =>
    rawFixedJointExterior D a q o (rawFixedJointModelRead D q o q x)
  have hZ : Measurable Z := (measurable_rawFixedJointExterior D a q o).comp
    (measurable_rawFixedJointModelRead D q o q)
  let f₀ := freeQuantile D (y₀.2 (group.piece j₀).native.slot)
  have hPair := rawFixedJointPair_on_model domain (group.piece j₀) hPrefix hj₀ (hMeet j₀ w₀ hj₀)
    (q := q) (f := f₀) rfl (hOriginal j₀ w₀ hj₀) rfl hqo
  have hS : Measurable (fun x : RawFixedJointSample D => centeredSelf D f₀ x.1) :=
    ((QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
      (oldTimeBound D) f₀).sub_const _).comp measurable_fst
  have hMarginal : (rawFixedJointModelLaw D q).map Z =
      (anchorPiece.term.native.paying.testLaw anchor).map (fun x => x.2.1) := by
    have hh := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map Prod.fst) hPair
    rw [Measure.map_map measurable_fst measurable_snd, Measure.map_map measurable_fst (hZ.prodMk hS)] at hh
    exact hh.symm.trans (congrArg (fun μ => μ.map (fun x => x.2.1)) hLaw₀.symm)
  let model : ReservedMeasuredTypeV2 := ⟨RawFixedJointSample D,inferInstance⟩
  let μ : ProbabilityMeasure model.carrier := ⟨rawFixedJointModelLaw D q,inferInstance⟩
  have hSquare := rawFixedJointSquare_on_model anchorPiece.term anchor hZ hMarginal
  have hAnchorPrefix : anchorPiece.key.freshPart = .prefix :=
    (congrArg ReservedSourceKeyV2.freshPart (group.sameKey j₀)).trans hPrefix
  let cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint base.1 := {
    anchorPiece := group.index j₀
    anchor := anchor
    anchorOccupied := hAnchor
    anchorExterior := hExterior₀
    anchorRoute := group.route j₀
    anchorPrefix := hAnchorPrefix
    model := model
    law := μ
    sample := Prod.fst
    sampleMeasurable := measurable_fst
    sampleLaw := rawFixedJointModelLaw_map_fst D q
    terminal := Z
    terminalMeasurable := hZ
    terminalMemLp := rawJointTerminal_memLp ha anchorPiece.term hAnchor μ hZ hMarginal
    terminalSquare := hSquare.le
    projection := none
    projectionMode := by simp
    band := band
    weight := rawFixedJointSectionWeight group.piece base slot
    weightMeasurable := rawFixedJointSectionWeight_measurable _ _ _
    bound := B
    boundNonneg := hB
    weightBound := rawFixedJointSectionWeight_bound _ _ _ hB group.disjoint_piece hBound
    native := by
      intro w hw
      obtain ⟨j,hj,hWeight,hIntegral⟩ := hNative w hw
      let y := rawFixedJointSectionLabel base slot w
      let P := cover.pieces true J (group.index j)
      obtain ⟨hOcc,hExterior,hCoefficient,hLaw⟩ := group.native_transport j y
      obtain ⟨hSlot,hRead,hOther⟩ := group.native_coordinates j₀ j base w₀ w
      have hP : P.key.freshPart = .prefix :=
        (congrArg ReservedSourceKeyV2.freshPart (group.sameKey j)).trans hPrefix
      refine ⟨group.index j, (group.sameKey j).trans (group.sameKey j₀).symm,
        group.nativeLabel j y, hOcc.2 hj, group.route j, hP, hExterior,
        hSlot, group.sameBand j, hRead, hOther, hWeight.trans hCoefficient.symm, ?_⟩
      change (∫ x, x.2.1 * x.2.2 ∂P.term.native.paying.testLaw (group.nativeLabel j y)) =
        ∫ x, Z x * centeredSelf D (freeQuantile D w) x.1 ∂rawFixedJointModelLaw D q
      rw [hLaw]
      exact hIntegral
  }
  exact ⟨cell,rfl,rfl,rfl,rfl,hSquare⟩

theorem rawFixedJointRankCellOn_of_section_value_ne_zero
    (domain : sourceTestDomain D K tag) (ha : 0 ≤ a)
    (hqo : base.1.2 ≤ o) (hPrefix : key.freshPart = .prefix) (hB : 0 ≤ B)
    (hOriginal : ∀ j w, let y := rawFixedJointSectionLabel base slot w
      y ∈ (group.piece j).native.occupied → reservedOriginalMeetV2 key ((group.piece j).native.source y) = o)
    (hMeet : ∀ j w, let y := rawFixedJointSectionLabel base slot w
      y ∈ (group.piece j).native.occupied → let M := (group.piece j).native.source y
      let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (hBound : ∀ j w, rawFixedJointSectionLabel base slot w ∈ (group.piece j).native.occupied →
      |(group.piece j).native.paying.coefficient (rawFixedJointSectionLabel base slot w)| ≤ B)
    :
    let ν := (freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)
    (∀ j, Integrable (rawFixedJointSectionIntegrand group.piece base slot j) ν) →
    (∑ j, ∫ w, rawFixedJointSectionIntegrand group.piece base slot j w ∂ν) ≠ 0 →
    ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint base.1,
      cell.bound = B ∧ cell.value = ∑ j, ∫ w, rawFixedJointSectionIntegrand group.piece base slot j w ∂ν := by
  intro ν hInt hActive
  have hEq := rawFixedJointSection_integral group.piece base slot domain hqo hPrefix group.piece_slot
    hOriginal hMeet ν hInt
  obtain ⟨w,hw⟩ : ∃ w, rawFixedJointSectionWeight group.piece base slot w ≠ 0 := by
    by_contra! hn
    exact hActive (by rw [hEq]; simp only [hn, zero_mul, integral_zero])
  obtain ⟨cell,-,hb,-,hv,-⟩ :=
    rawFixedJointRankCellOn_of_nonzero group base domain ha hqo hPrefix hB hOriginal hMeet hBound w hw
  exact ⟨cell,hb,hv.trans hEq.symm⟩

end SKUpper.Route
