module
public import SKUpper.Statements.II.BandThermalTraceLogSquared
public import SKUpper.Statements.II.UnaryPin
public import SKUpper.Statements.II.ReceivingRuleV4
public import SKUpper.Statements.III.ReceiveProjectionKernels
public import SKUpper.Statements.VI.ReservedClassSevenPartsV2

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open QuantitativePaper
open scoped BigOperators ENNReal

namespace SKUpper

private theorem clip_abs_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_diff_abs_le (b x y : ℝ) : |clip b x - clip b y| ≤ |x - y| := by
  unfold clip
  calc
    _ ≤ |min b x - min b y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min b x - min b y))] using
        (abs_max_sub_max_le_max (-b) (min b x) (-b) (min b y))
    _ ≤ _ := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
        (abs_min_sub_min_le_max b x b y)

private theorem abs_sub_clip {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    |x - clip b x| = max 0 (|x| - b) := by
  by_cases hu : b ≤ x
  · have hx : 0 ≤ x := hb.trans hu
    rw [clip, min_eq_left hu, max_eq_right (by linarith), abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr hu), max_eq_right (sub_nonneg.mpr hu)]
  by_cases hl : x ≤ -b
  · have hx : x ≤ 0 := by linarith
    rw [clip, min_eq_right (by linarith), max_eq_left hl, abs_of_nonpos hx,
      abs_of_nonpos (sub_nonpos.mpr hl), max_eq_right (by linarith)]
    ring
  rw [clip, min_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero,
    max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))]

private theorem abs_le_of_clip_changed {b x r : ℝ} (hb : 0 ≤ b)
    (hd : clip b (x + r) ≠ clip b x) : |x| ≤ b + |r| := by
  apply abs_le.mpr
  constructor <;> by_contra! h
  · have hx : x ≤ -b := by linarith [abs_nonneg r]
    have hr : x + r ≤ -b := by linarith [le_abs_self r]
    exact hd (by simp only [clip, min_eq_right (show x + r ≤ b by linarith),
      min_eq_right (show x ≤ b by linarith), max_eq_left hr, max_eq_left hx])
  · have hx : b ≤ x := by linarith [abs_nonneg r]
    have hr : b ≤ x + r := by linarith [neg_abs_le r]
    exact hd (by simp only [clip, min_eq_left hx, min_eq_left hr])

public theorem reservedRawSlotBoundV2 (D : Trial) (q : Level) {a : ℝ}
    (ha : signedMesh D ≤ a) (x y r : ℝ) :
    |(clip (signedMesh D) (x + r) - clipMean D q) * y - reservedClip D q a x y| ≤
      7 * a * |r| + signedMesh D * max 0 (|y| - (2 * |x| + a)) := by
  let b := signedMesh D
  let c := 2 * |x| + a
  let d := clip b (x + r) - clip b x
  have hb : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha₀ : 0 ≤ a := hb.trans ha
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd₁ : |d| ≤ |r| := by simpa [d] using clip_diff_abs_le b (x + r) x
  have hd₂ : |d| ≤ 2 * b := by
    exact (abs_sub _ _).trans (by linarith [clip_abs_le hb (x + r), clip_abs_le hb x])
  have hterm : |d| * |clip c y| ≤ 7 * a * |r| := by
    by_cases hd : clip b (x + r) = clip b x
    · simp only [d, hd, sub_self, abs_zero, zero_mul]
      positivity
    have hx := abs_le_of_clip_changed hb hd
    calc
      _ ≤ |d| * c := mul_le_mul_of_nonneg_left (clip_abs_le hc y) (abs_nonneg _)
      _ ≤ |d| * ((2 * b + a) + 2 * |r|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        dsimp [c]
        linarith
      _ = (2 * b + a) * |d| + 2 * |r| * |d| := by ring
      _ ≤ (2 * b + a) * |r| + 2 * |r| * (2 * b) := by gcongr
      _ ≤ 7 * a * |r| := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg r)]
  have hsplit : (clip b (x + r) - clipMean D q) * y - reservedClip D q a x y =
      d * clip c y + clip b (x + r) * (y - clip c y) := by
    change (clip b (x + r) - clipMean D q) * y -
      (clip b x * clip c y - clipMean D q * y) = _
    dsimp [d]
    ring
  change |(clip b (x + r) - clipMean D q) * y - reservedClip D q a x y| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_clip hc]
  exact add_le_add hterm (mul_le_mul_of_nonneg_right (clip_abs_le hb _) (le_max_left _ _))

private theorem enteringSelf_mem_Icc (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : enteringSelf D q g x ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  rw [enteringSelf, ← EuclideanSpace.real_norm_sq_eq]
  refine ⟨by dsimp only [mem_Icc] at *; positivity, (div_le_one₀ hn).mpr ?_⟩
  calc
    _ ≤ (Real.sqrt (D.N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D)
          q (g, 0) (WithLp.toLp 2 x)) 2
    _ = D.N := Real.sq_sqrt hn.le

private theorem prefixPart_abs_le_one (D : Trial) {n : ℕ} (G : OriginalTree n)
    (ab : Fin n × Fin n) (g : Couplings D.N) (σ : Fin n → Configuration D.N)
    (x : Fin D.N → ℝ) : |physicalPairPart D G ab g σ x .prefix| ≤ 1 := by
  have h₁ := enteringSelf_mem_Icc D (pairMeet G ab) g x
  have h₂ := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D) (pairMeet G ab)
  change 0 ≤ expectedSelfOverlap D (pairMeet G ab) ∧
    expectedSelfOverlap D (pairMeet G ab) ≤ 1 at h₂
  rw [physicalPairPart, abs_le]
  exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

private theorem overrun_min_radius {a x y : ℝ} (hy : |y| ≤ 1) :
    max 0 (|y| - (2 * |x| + min a 1)) = max 0 (|y| - 2 * |x| - a) := by
  by_cases ha : a ≤ 1
  · rw [min_eq_left ha]
    congr 1
    ring
  rw [min_eq_right (le_of_not_ge ha), max_eq_left (by linarith [abs_nonneg x]),
    max_eq_left (by linarith [abs_nonneg x])]

public theorem reservedReplacementPair_rawAbs_leV2 {D : Trial} {H : HistoryTree 4}
    (q : Level) {a : ℝ} (ha : signedMesh D ≤ a) (X : ConnectedSummand H)
    (originalFirst : Bool) (fresh : OverlapPart) (z : ObservedTreeSample D.N X.arity 3) :
    let x := enteringSelf D q z.1 (z.2.2 0) - expectedSelfOverlap D q
    let r := overlap D.N (z.2.1 (X.original 2)) (z.2.1 (X.original 3)) -
      enteringSelf D q z.1 (z.2.2 0)
    let y := if originalFirst then
      physicalPairPart D X.history.original X.first z.1 z.2.1 (z.2.2 1) .prefix
    else physicalPairPart D X.history.original X.second z.1 z.2.1 (z.2.2 2) .prefix
    |(reservedReplacementPair q (min a 1) X originalFirst fresh true z).1| ≤
      7 * min a 1 * |r| + signedMesh D * max 0 (|y| - 2 * |x| - a) := by
  intro x r y
  have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast Nat.one_le_of_lt D.positiveSize
  have hb : signedMesh D ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hy : |y| ≤ 1 := by
    cases originalFirst
    · exact prefixPart_abs_le_one D X.history.original X.second z.1 z.2.1 (z.2.2 2)
    · exact prefixPart_abs_le_one D X.history.original X.first z.1 z.2.1 (z.2.2 1)
  have hx : x + r = overlap D.N (z.2.1 (X.original 2)) (z.2.1 (X.original 3)) -
      expectedSelfOverlap D q := by dsimp [x, r]; ring
  have hpart : physicalPairPart D X.history.original (if originalFirst then X.first else X.second)
      z.1 z.2.1 (z.2.2 (if originalFirst then 1 else 2)) .prefix = y := by
    cases originalFirst <;> rfl
  have hslot : reservedWholeSlot (min a 1) q X originalFirst z =
      reservedClip D q (min a 1) x y := rfl
  change |(clip (signedMesh D)
      (overlap D.N (z.2.1 (X.original 2)) (z.2.1 (X.original 3)) - expectedSelfOverlap D q) -
        clipMean D q) * physicalPairPart D X.history.original
      (if originalFirst then X.first else X.second) z.1 z.2.1
      (z.2.2 (if originalFirst then 1 else 2)) .prefix -
        reservedWholeSlot (min a 1) q X originalFirst z| ≤ _
  rw [← hx, hpart, hslot]
  simpa only [overrun_min_radius hy] using
    reservedRawSlotBoundV2 D q (le_min ha hb) x y r

set_option maxHeartbeats 600000 in

public theorem reservedPairedNativePiece_price_eq_momentsV2 {D : Trial}
    {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key) :
    P.price = ∫ y, P.native.paying.coefficient y *
      reservedReplacementMoment (D := D) y.1.2 a (P.native.source y).reservedSummand key.originalFirst
        key.freshPart rawError ∂P.native.paying.law := by
  unfold ReservedPairedNativePieceV3.price
  apply integral_congr_ae
  have hocc : ∀ᵐ y ∂P.native.paying.law, y ∈ P.native.occupied :=
    ae_restrict_mem P.native.occupiedMeasurable
  filter_upwards [hocc] with y hy
  congr 1
  let M := P.native.source y
  let read := fun z : ObservedTreeSample D.N M.second.arity 3 =>
    P.native.test y (z.1, z.2.1 ∘ P.native.draw y, z.2.2)
  have hread : Measurable read :=
    Marked.measurable_sourceObservationRead P.native.source P.native.draw P.native.test
      (P.native.testMeasurable y hy)
  have hproduct : Measurable (fun z : PUnit × ℝ × ℝ => z.2.1 * z.2.2) :=
    measurable_snd.fst.mul measurable_snd.snd
  change (∫ z, z.2.1 * z.2.2 ∂(observedTreeLaw (physicalRow D) M.second.after.original
    (P.native.draw y ∘ P.native.path) (P.native.mark y)).map read) = _
  rw [integral_map hread.aemeasurable hproduct.aestronglyMeasurable, P.paths y hy, P.marks y hy]
  change (∫ z, (read z).2.1 * (read z).2.2 ∂physicalSummandLaw D M.reservedSummand 2 3) = _
  unfold reservedReplacementMoment
  apply integral_congr_ae
  exact Eventually.of_forall fun z =>
    congrArg (fun w : ℝ × ℝ => w.1 * w.2) (P.tests y hy z)

public theorem reservedFixedRetainedPairingV2 {I Ω Γ B : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] {R : RetainedData I Ω Γ B} {S : Set I}
    {Y : I → Ω → ℝ} {Z : Γ → ℝ} {v : I → B → ℝ}
    (h : FixedReceiverOn R S Y Z v) {i : I} (hi : i ∈ S)
    {w : B → ℝ} (hw : Measurable w) (hW : Measurable[R.actualField i] (w ∘ R.observe i))
    (hY : Integrable (fun x => w (R.observe i x) * Y i x) (R.actual : Measure Ω)) :
    (∫ x, w (R.observe i x) * Y i x ∂(R.actual : Measure Ω)) =
      ∫ x, w (R.represent i x) * (R.model : Measure Γ)[Z | R.modelPrefix (R.departure i)] x
        ∂(R.model : Measure Γ) := by
  let P := (R.actual : Measure Ω)
  let Q := (R.model : Measure Γ)
  obtain ⟨hmap, hYi, ha, hm⟩ := h.2.2.2.2.2 i hi
  have hobs : Measurable (R.observe i) :=
    R.observedMeasurable.comp (measurable_const.prodMk measurable_id)
  have hrep : Measurable (R.represent i) :=
    R.representedMeasurable.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (v i) := h.2.2.2.1.comp (measurable_const.prodMk measurable_id)
  let f : B → ℝ := fun b => w b * v i b
  have hf : Measurable f := hw.mul hv
  calc
    _ = ∫ x, P[(w ∘ R.observe i) * Y i | R.actualField i] x ∂P :=
      (integral_condExp (R.actualSub i)).symm
    _ = ∫ x, f (R.observe i x) ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable hY hYi
      exact integral_congr_ae (hpull.trans (ha.mono fun _ hx => congrArg (_ * ·) hx))
    _ = ∫ b, f b ∂P.map (R.observe i) := (integral_map hobs.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x, f (R.represent i x) ∂Q := by
      rw [hmap, integral_map hrep.aemeasurable hf.aestronglyMeasurable]
    _ = _ := integral_congr_ae (hm.mono fun _ hx => congrArg (_ * ·) hx.symm)

public theorem reservedJointRawPrefix_fiberPriceV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {P : ReservedPairedNativePieceV3 D π a true paired key}
    (h : ReservedJointPrefixV2 P) {anchor : key.Labels} (ha : anchor ∈ P.native.occupied) :
    ∃ (Ω : ReservedMeasuredTypeV2) (Q : ProbabilityMeasure Ω.carrier)
      (sample : Ω.carrier → Sample D) (Z : Ω.carrier → ℝ),
      Measurable sample ∧ (Q : Measure Ω.carrier).map sample = physicalLaw D ∧ Measurable Z ∧
      (Q : Measure Ω.carrier).map Z = (P.native.paying.testLaw anchor).map (fun x => x.2.1) ∧
      ∀ y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor,
        (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
          ∫ x, Z x * centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x) ∂(Q : Measure Ω.carrier) := by
  obtain ⟨Ω, Q, originalSample, sample, Z, _, _, hs, hlaw, hZ, hZlaw, hpair⟩ := h anchor ha
  refine ⟨Ω, Q, sample, Z, hs, hlaw, hZ, hZlaw rfl, ?_⟩
  intro y hy
  have hy' : y ∈ {w ∈ P.native.occupied | (true = true → w.1 = anchor.1) ∧
      ∀ j, j ≠ P.native.slot → w.2 j = anchor.2 j} := ⟨hy.1, fun _ => hy.2.1, hy.2.2⟩
  have hf : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := measurable_fst.mul measurable_snd
  have hself : Measurable (centeredSelf D (freeQuantile D (y.2 P.native.slot))) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
      (oldTimeBound D) _).sub measurable_const
  have hread : Measurable (fun x =>
      (Z x, centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x))) :=
    hZ.prodMk (hself.comp hs)
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have he := hpair y hy'
  simp only [ite_true] at he
  rw [he, integral_map hread.aemeasurable hf.aestronglyMeasurable]

public theorem reservedBandThermalNorm_leV2 {D : Trial} {A : ℝ} (hA : 0 ≤ A)
    (hρ : 0 < D.ρ)
    (trace : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      A * logSize D.N ^ 2 / (signedMass D * cdf D q ^ 2))
    {i : ℕ} {q : Level} (hq : IsPrescribed D q) (hband : q ∈ cdfBand D i) :
    Real.sqrt (physicalThermalSquare D q) ≤
      Real.sqrt A * logSize D.N / (Real.sqrt (signedMass D) * signedBand D i) := by
  have hlog : 0 ≤ logSize D.N := by
    unfold logSize
    have hn := Nat.cast_nonneg (α := ℝ) D.N
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith)]
  have hM : 0 < signedMass D := by
    have hN := D.positiveSize
    have hβ := D.positiveBeta
    unfold signedMass clockMass fieldSpeed
    positivity
  have hv : 0 < signedBand D i := by
    have hs := D.floorRange.1
    unfold signedBand bandValue
    positivity
  have hvcdf : signedBand D i ≤ cdf D q := hband.2.1
  have hlong : 0 ≤ longitudinal D q := integral_nonneg fun _ => sq_nonneg _
  have hthermal := (le_add_of_nonneg_left (a := physicalThermalSquare D q) hlong).trans
    (trace q hq.1)
  calc
    _ ≤ Real.sqrt (A * logSize D.N ^ 2 / (signedMass D * cdf D q ^ 2)) :=
      Real.sqrt_le_sqrt hthermal
    _ = Real.sqrt A * logSize D.N / (Real.sqrt (signedMass D) * cdf D q) := by
      rw [Real.sqrt_div (mul_nonneg hA (sq_nonneg _)), Real.sqrt_mul hA,
        Real.sqrt_mul hM.le, Real.sqrt_sq hlog, Real.sqrt_sq (hv.le.trans hvcdf)]
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hlog)
      (mul_pos (Real.sqrt_pos.2 hM) hv) (mul_le_mul_of_nonneg_left hvcdf (Real.sqrt_nonneg _))

private theorem cover_variations_le {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C₀ C V a : ℝ} {cover : ReservedReceiverCoverV2 D π i C₀ V a}
    (h : ReservedCoverOccurrenceV2 cover C) (rawError : Bool) (K : ℕ) :
    (∑ j, (cover.pieces rawError K j).term.variation) ≤ ENNReal.ofReal C • π := by
  have hbase := (h.base rawError K).1
  change (∑ j, if (cover.pieces rawError K j).key.tied then 0 else
      (cover.pieces rawError K j).term.variation) +
    (∑ j, if (cover.pieces rawError K j).key.tied then
      (cover.pieces rawError K j).term.variation else 0) ≤ _ at hbase
  rw [← Finset.sum_add_distrib] at hbase
  simpa only [ite_add_ite, zero_add, add_zero, ite_self] using hbase

private theorem centeredSelf_joint_measurable (D : Trial) :
    Measurable (Function.uncurry (centeredSelf D)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro x
    exact (((QuantitativePaper.continuous_vectorMeasureSpinMean_path D.profile.val D.β
      (oldTime D) (oldTimeBound D) x.1).norm.pow 2).div_const _).sub
      (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D)
        D.s (oldTimeBound D))
  · intro q
    exact (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
      (oldTimeBound D) q).sub measurable_const

private theorem centeredSelf_abs_le_one (D : Trial) (q : Level) (x : Sample D) :
    |centeredSelf D q x| ≤ 1 := by
  have hs : 0 ≤ selfOverlap D q x ∧ selfOverlap D q x ≤ 1 :=
    QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize D.profile.val
      D.β (oldTime D) (oldTimeBound D) q x
  have hm : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val
      D.β (oldTime D) D.s (oldTimeBound D) q
  rw [centeredSelf, abs_le]
  exact ⟨by linarith [hs.1, hm.2], by linarith [hm.1, hs.2]⟩

public theorem reservedRawFiber_unaryPriceV2 (pin : UnaryPinStatement) {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (hD : SectionFive D K tag) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (sample : Ω → Sample D),
        Measurable sample → (Q : Measure Ω).map sample = physicalLaw D →
        ∀ (i : ℕ) (Z : Ω → ℝ) (f : Level → ℝ) (B : ℝ),
          MemLp Z 2 (Q : Measure Ω) → Measurable f → (∀ q, |f q| ≤ B) →
          let ν := (freeMeasure D).restrict (cdfBand D i)
          |∫ x, (∫ q, f q * centeredSelf D q (sample x) ∂ν) * Z x ∂(Q : Measure Ω)| ≤
            Real.sqrt 2 * C * logSize D.N ^ k * B / Real.sqrt (signedMass D) *
              Real.sqrt (∫ x, (Z x)^2 ∂(Q : Measure Ω)) := by
  obtain ⟨C, k, hC, hk, hpin⟩ := pin D.β hD.1
  refine ⟨C, k, hC, hk, ?_⟩
  intro Ω _ Q sample hs hmap i Z f B hZ hf hbound ν
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hb := (abs_nonneg (f 0)).trans (hbound 0)
  have hfLp : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hbound q)
  have hp := ((hpin D K tag rfl hD.2.1 hD).2.2.2 i f hfLp).2.2 B hb
    (Eventually.of_forall hbound)
  let A : Level × Sample D → ℝ := fun z => f z.1 * centeredSelf D z.1 z.2
  have hA : Measurable A := (hf.comp measurable_fst).mul (centeredSelf_joint_measurable D)
  let H : Sample D → ℝ := fun x => ∫ q, A (q,x) ∂ν
  have hH : Measurable H := hA.stronglyMeasurable.integral_prod_left'.measurable
  have hHbound (x : Sample D) : ‖H x‖ ≤ B * ν.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun q => by
      simp only [A, Real.norm_eq_abs, abs_mul]
      simpa only [mul_one] using mul_le_mul (hbound q) (centeredSelf_abs_le_one D q x)
        (abs_nonneg _) hb)
  have hcomp : MemLp (fun x => H (sample x)) 2 (Q : Measure Ω) :=
    MemLp.of_bound (hH.comp hs).aestronglyMeasurable (B * ν.real univ)
      (Eventually.of_forall fun x => hHbound (sample x))
  have hsq : (∫ x, H (sample x) ^ 2 ∂(Q : Measure Ω)) = ∫ x, H x ^ 2 ∂physicalLaw D := by
    rw [← hmap, integral_map hs.aemeasurable (hH.pow_const 2).aestronglyMeasurable]
  have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh' : MemLp (fun x => |H (sample x)|) (ENNReal.ofReal 2) (Q : Measure Ω) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hcomp.norm
  have hz' : MemLp (fun x => |Z x|) (ENNReal.ofReal 2) (Q : Measure Ω) := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hZ.norm
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _) hh' hz'
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, hsq] at hCauchy
  change |∫ x, H (sample x) * Z x ∂(Q : Measure Ω)| ≤ _
  calc
    _ ≤ ∫ x, |H (sample x) * Z x| ∂(Q : Measure Ω) := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (∫ x, H x ^ 2 ∂physicalLaw D) * Real.sqrt (∫ x, Z x ^ 2 ∂(Q : Measure Ω)) := by
      simpa only [abs_mul] using hCauchy
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.1 (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
private theorem overrun_measurable (D : Trial) (a : ℝ) : Measurable (reservedOverrunNorm D a) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D)
  let x : (Level × Level) × Sample D → ℝ := fun z => centeredSelf D z.1.1 z.2
  let y : (Level × Level) × Sample D → ℝ := fun z => centeredSelf D z.1.2 z.2
  have hx : Measurable x := by
    let select : (Level × Level) × Sample D → Level × Sample D := fun z => (z.1.1,z.2)
    have hm : Measurable select := measurable_fst.fst.prodMk measurable_snd
    change Measurable (Function.uncurry (centeredSelf D) ∘ select)
    exact (centeredSelf_joint_measurable D).comp hm
  have hy : Measurable y := by
    let select : (Level × Level) × Sample D → Level × Sample D := fun z => (z.1.2,z.2)
    have hm : Measurable select := measurable_fst.snd.prodMk measurable_snd
    change Measurable (Function.uncurry (centeredSelf D) ∘ select)
    exact (centeredSelf_joint_measurable D).comp hm
  have hu : Measurable fun z => (max 0 (|x z| - 2 * |y z| - a)) ^ 2 :=
    (measurable_const.max ((hx.abs.sub (hy.abs.const_mul 2)).sub_const a)).pow_const 2
  exact Real.continuous_sqrt.measurable.comp
    (hu.stronglyMeasurable.integral_prod_right' (ν := physicalLaw D)).measurable

private theorem overrun_sq (D : Trial) (a : ℝ) (z : Level × Level) :
    reservedOverrunNorm D a z ^ 2 =
      ∫ x, (max 0 (|centeredSelf D z.1 x| - 2 * |centeredSelf D z.2 x| - a)) ^ 2
        ∂physicalLaw D :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem overrun_le_one (D : Trial) {a : ℝ} (ha : 0 ≤ a) (z : Level × Level) :
    reservedOverrunNorm D a z ≤ 1 := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D)
  have h₁ : ∀ x : Sample D,
      max 0 (|centeredSelf D z.1 x| - 2 * |centeredSelf D z.2 x| - a) ≤ 1 := by
    intro x
    have hx := centeredSelf_abs_le_one D z.1 x
    have hy := abs_nonneg (centeredSelf D z.2 x)
    exact max_le zero_le_one (by linarith)
  have h₂ : reservedOverrunNorm D a z ^ 2 ≤ 1 := by
    rw [overrun_sq]
    have h : (∫ x, (max 0 (|centeredSelf D z.1 x| - 2 * |centeredSelf D z.2 x| - a)) ^ 2
          ∂physicalLaw D) ≤ (∫ _ : Sample D, (1 : ℝ) ∂physicalLaw D) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
        (Eventually.of_forall fun x => by
          simpa only [one_pow] using pow_le_pow_left₀ (le_max_left _ _) (h₁ x) 2)
    simpa using h
  have hpos : 0 ≤ reservedOverrunNorm D a z := Real.sqrt_nonneg _
  nlinarith

public theorem reservedOverrunNorm_integral_leV2 (D : Trial) {a : ℝ} (ha : 0 ≤ a)
    (π : Measure (Level × Level)) [IsFiniteMeasure π] :
    Integrable (reservedOverrunNorm D a) π ∧
      (∫ z, reservedOverrunNorm D a z ∂π) ≤
        Real.sqrt (π.real univ) * Real.sqrt (orderedOverflow D π a) := by
  have hpos : ∀ z, 0 ≤ reservedOverrunNorm D a z := fun _ => Real.sqrt_nonneg _
  have hLp : MemLp (reservedOverrunNorm D a) 2 π :=
    MemLp.of_bound (overrun_measurable D a).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos z)]
        exact overrun_le_one D ha z)
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hlp' : MemLp (reservedOverrunNorm D a) (ENNReal.ofReal 2) π := by simpa using hLp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp (μ := π)
    (f := fun _ => (1 : ℝ)) (g := reservedOverrunNorm D a)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall hpos)
    (memLp_const _) hlp'
  refine ⟨hLp.integrable (by norm_num), ?_⟩
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
    Real.rpow_two, ← Real.sqrt_eq_rpow, overrun_sq, orderedOverflow] using h

public theorem reservedRawNativeRouteV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {i J : ℕ} {C V : ℝ} (piece : ReservedCoverPieceV2 D π a paired true i J C V)
    (h : piece.term.native.paying.law ≠ 0) :
    piece.route = .fixedJoint ∨ piece.route = .fixed ∨
      piece.route = .jointThermal ∨ piece.route = .tiny := by
  rcases piece with ⟨key, term, bands, freeOccurrence, route, tinyRoute, selected, parent, hr⟩
  dsimp only at h ⊢
  simp only [ite_eq_right h] at hr
  cases route <;> first
  | decide
  | exact Bool.noConfusion hr.1

set_option maxHeartbeats 1200000 in

public theorem reservedFixedRawFiber_pairingV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {P : ReservedPairedNativePieceV3 D π a true paired key}
    {J : ℕ} {C V : ℝ} {selected parent : Option ℕ → ℕ → Measure (Level × Level)}
    (fixed : ReservedFixedV2 P true J C V selected parent)
    {anchor : key.Labels} (ha : anchor ∈ P.native.occupied) :
    ∃ (Γ : ReservedMeasuredTypeV2) (Q : ProbabilityMeasure Γ.carrier)
      (sample : Γ.carrier → Sample D) (Z : Γ.carrier → ℝ)
      (past : Level → MeasurableSpace Γ.carrier) (departure : key.Labels → Level),
      Measurable sample ∧ (Q : Measure Γ.carrier).map sample = physicalLaw D ∧ Measurable Z ∧
      (∫ x, (Z x)^2 ∂(Q : Measure Γ.carrier)) ≤
        (∫ x, (x.2.1)^2 ∂P.native.paying.testLaw anchor) ∧
      ∀ y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor,
        (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
          ∫ x, centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x) *
            (Q : Measure Γ.carrier)[Z | past (departure y)] x ∂(Q : Measure Γ.carrier) := by
  obtain ⟨B, S, _, _, _, _, _, _, hfiber⟩ := fixed
  obtain ⟨Ω, Γ, E, plan, R, F, X, H, G, v, outside, grid, sample, ε, T,
    hf, _, hbound, _, _, _, _, _, houtside, hsample, hmap, hsquare, hdata⟩ := hfiber anchor ha
  let Z := G.terminal ∘ H.sample
  refine ⟨Γ, R.model, sample, Z, R.modelPrefix, R.departure, hsample, hmap,
    hbound.modelTerminalMeasurable.comp H.sampleMeasurable, ?_, ?_⟩
  · simpa only [Z, Function.comp_apply, ite_true] using hsquare
  intro y hy
  have hyF : y ∈ F.piece := hf.symm ▸ hy
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hW, hX, hRep⟩ := hdata y hy
  let μ := (R.actual : Measure Ω.carrier)
  let ν := (R.model : Measure Γ.carrier)
  let w : B.carrier → ℝ := outside y
  have hw : Measurable w := houtside.comp (measurable_const.prodMk measurable_id)
  have hobs : Measurable (R.observe y) := R.observedMeasurable.comp (measurable_const.prodMk measurable_id)
  have hrep : Measurable (R.represent y) := R.representedMeasurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hdataLaw, hyInt, _, _⟩ := hbound.receiver.2.2.2.2.2 y hyF
  have hbounded : ∀ᵐ x ∂ν, |w (R.represent y x)| ≤ 1 := Eventually.of_forall fun x => by
    simpa only [w, hRep x, ite_true] using
      centeredSelf_abs_le_one D (freeQuantile D (y.2 P.native.slot)) (sample x)
  have hmSet : MeasurableSet {b | |w b| ≤ 1} := measurableSet_le hw.abs measurable_const
  have hbMap := (ae_map_iff hrep.aemeasurable hmSet).2 hbounded
  have hbAct : ∀ᵐ x ∂μ, |w (R.observe y x)| ≤ 1 :=
    (ae_map_iff hobs.aemeasurable hmSet).1 (hdataLaw.symm ▸ hbMap)
  have hInt : Integrable (fun x => w (R.observe y x) * X.terminal y x) μ :=
    hyInt.bdd_mul (hw.comp hobs).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hbAct)
  have hpair := reservedFixedRetainedPairingV2 hbound.receiver hyF hw hW hInt
  let prod : B.carrier × ℝ × ℝ → ℝ := fun z => z.2.1 * z.2.2
  have hprod : Measurable prod := measurable_snd.fst.mul measurable_snd.snd
  have htests : Measurable (X.tests y) := X.measurable_tests.comp (measurable_const.prodMk measurable_id)
  have hread : Measurable fun x => (R.observe y x, X.first y x, X.terminal y x) :=
    hobs.prodMk (htests.fst.prodMk htests.snd)
  have hReadLaw := hbound.orderedJointLaw y hyF
  change μ.map (fun x => (R.observe y x, X.first y x, X.terminal y x)) =
    (S.native.paying.testLaw y).map (reservedFixedReadOrderV2 true) at hReadLaw
  change (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) = _
  calc
    _ = ∫ x, prod x ∂S.native.paying.testLaw y := (S.testProduct_integral hy.1).symm
    _ = ∫ x, prod x ∂(S.native.paying.testLaw y).map (reservedFixedReadOrderV2 true) := by
      rw [integral_map (measurable_reservedFixedReadOrderV2 true).aemeasurable hprod.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => mul_comm _ _
    _ = ∫ x, X.first y x * X.terminal y x ∂μ := by
      rw [← hReadLaw, integral_map hread.aemeasurable hprod.aestronglyMeasurable]
    _ = ∫ x, w (R.observe y x) * X.terminal y x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => congrArg (· * X.terminal y x) (hX x).symm)
    _ = _ := hpair.trans (integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (· * ν[Z | R.modelPrefix (R.departure y)] x) (by simpa only [w, ite_true] using hRep x)))

public theorem reservedTinyRawPiece_mass_leV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {i J : ℕ} {C V : ℝ} (piece : ReservedCoverPieceV2 D π a paired true i J C V)
    (hC : 0 ≤ C) (hr : piece.route = .tiny) :
    piece.term.native.paying.law.real univ ≤ 2 * C * bandValue D.s (piece.bands piece.term.native.slot) := by
  classical
  rcases piece with ⟨key, term, bands, freeOccurrence, route, tinyRoute, selected, parent, hrecv⟩
  change route = .tiny at hr
  subst route
  let μ := term.native.paying.law
  let b := bands term.native.slot
  let ν := (freeMeasure D).restrict (cdfBand D b)
  change μ.real univ ≤ 2 * C * bandValue D.s b
  by_cases he : μ = 0
  · rw [he, measureReal_zero]
    have hs := D.floorRange.1
    unfold bandValue
    positivity
  change (if μ = 0 then selected = 0 ∧ parent = 0 else
    (∀ depth j, selected depth j = term.variation ∧ parent depth j = term.variation) ∧
      ν.real univ ≤ 2 * bandValue D.s b) at hrecv
  simp only [ite_eq_right he] at hrecv
  have hband : ν.real univ ≤ 2 * bandValue D.s b := hrecv.2
  have : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  have hocc := freeOccurrence term.native.slot
  have hq : Measurable (freeQuantile D ∘ fun z : key.Labels => z.2 term.native.slot) :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hocc.1
  have hm := hocc.2.2 univ
  rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ, Measure.smul_apply, smul_eq_mul] at hm
  have ht : ENNReal.ofReal C * ν univ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hmass : μ.real univ ≤ C * ν.real univ := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono ht hm
  calc
    _ ≤ C * ν.real univ := hmass
    _ ≤ C * (2 * bandValue D.s b) := mul_le_mul_of_nonneg_left hband hC
    _ = _ := by ring

private theorem sum_integral_le_of_measure_le {I X : Type} [Fintype I] [MeasurableSpace X]
    {μ : I → Measure X} {ν : Measure X} (h : ∑ i, μ i ≤ ν) {f : X → ℝ}
    (hpos : ∀ x, 0 ≤ f x) (hf : Integrable f ν) :
    (∑ i, ∫ x, f x ∂μ i) ≤ ∫ x, f x ∂ν := by
  classical
  have hμ (i : I) : μ i ≤ ν :=
    (Finset.single_le_sum (fun j _ => Measure.zero_le (μ j)) (Finset.mem_univ i)).trans h
  rw [← integral_finsetSum_measure (fun i _ => hf.mono_measure (hμ i))]
  exact integral_mono_measure h (Eventually.of_forall hpos) hf

public theorem reservedRawNativePriceV2_of_cover_estimates {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {π : Measure (Level × Level)} {i J : ℕ} {C₀ C G V a L E : ℝ}
    (hC : 0 < C) (hdom : ReservedExteriorDomainV2 D K tag i π C G) (ha : signedMesh D ≤ a)
    (cover : ReservedReceiverCoverV2 D π i C₀ V (min a 1))
    (phase : ReservedPairedPhaseExhaustionV3 (cover.nativePieces true J))
    (occ : ReservedCoverOccurrenceV2 cover C) (hL : 0 ≤ L)
    (error : Fin (cover.count true J) → ℝ) (herror : (∑ j, error j) ≤ E)
    (localPrice : ∀ j, let piece := cover.pieces true J j
      |piece.term.price| ≤ L * (∫ z, a / (signedMass D * signedBand D i) +
        signedMesh D / Real.sqrt (signedMass D) * reservedOverrunNorm D a z
        ∂piece.term.variation) + error j) :
    |reservedReplacementIntegral D π (min a 1) true| ≤
      (C * max C (Real.sqrt C)) * L * reservedCone D i π a + E := by
  let M := signedMass D
  let v := signedBand D i
  let T := signedMesh D
  let H := reservedOverrunNorm D a
  let B : Level × Level → ℝ := fun z => a / (M * v) + T / Real.sqrt M * H z
  have hρ := hdom.2.1
  have hv : 0 < v := hdom.2.2.1
  have hM : 0 < M := by
    have hN := D.positiveSize
    have hβ := D.positiveBeta
    dsimp [M, signedMass, clockMass, fieldSpeed]
    positivity
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha₀ := hT.trans ha
  have hH (z : Level × Level) : 0 ≤ H z := Real.sqrt_nonneg _
  have hB (z : Level × Level) : 0 ≤ B z :=
    add_nonneg (div_nonneg ha₀ (mul_nonneg hM.le hv.le))
      (mul_nonneg (div_nonneg hT (Real.sqrt_nonneg _)) (hH z))
  have hfin := phase.finite
  obtain ⟨hHi, hHint⟩ := reservedOverrunNorm_integral_leV2 D ha₀ π
  have hBi : Integrable B π := (integrable_const _).add (hHi.const_mul _)
  have hdomMass : π.real univ ≤ C * v := hdom.2.2.2.2.1
  have hO : 0 ≤ orderedOverflow D π a :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hIntegral : (∫ z, H z ∂π) ≤ Real.sqrt C * Real.sqrt (v * orderedOverflow D π a) := by
    calc
      _ ≤ Real.sqrt (π.real univ) * Real.sqrt (orderedOverflow D π a) := hHint
      _ ≤ Real.sqrt (C * v) * Real.sqrt (orderedOverflow D π a) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdomMass) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hC.le, Real.sqrt_mul hv.le, mul_assoc]
  have hMain : a / (M * v) * π.real univ ≤ C * (a / M) := by
    calc
      _ ≤ a / (M * v) * (C * v) := mul_le_mul_of_nonneg_left hdomMass (by positivity)
      _ = _ := by field_simp [hM.ne', hv.ne']
  have hOver : T / Real.sqrt M * (∫ z, H z ∂π) ≤
      Real.sqrt C * (T * Real.sqrt (v * orderedOverflow D π a / M)) := by
    calc
      _ ≤ T / Real.sqrt M * (Real.sqrt C * Real.sqrt (v * orderedOverflow D π a)) :=
        mul_le_mul_of_nonneg_left hIntegral (by positivity)
      _ = _ := by
        rw [Real.sqrt_div (mul_nonneg hv.le hO)]
        ring
  have hConeInt : (∫ z, B z ∂π) ≤ max C (Real.sqrt C) * reservedCone D i π a := by
    change (∫ z, a / (M * v) + T / Real.sqrt M * H z ∂π) ≤ _
    rw [integral_add (integrable_const _) (hHi.const_mul _), integral_const_mul,
      integral_const, smul_eq_mul, mul_comm (π.real univ)]
    change _ ≤ max C (Real.sqrt C) * (a / M + T * Real.sqrt (v * orderedOverflow D π a / M))
    rw [mul_add]
    exact add_le_add (hMain.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (hOver.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  let μ := fun j : Fin (cover.count true J) => (cover.pieces true J j).term.variation
  have hcharge : (∑ j, ∫ z, B z ∂μ j) ≤ C * (∫ z, B z ∂π) := by
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul] using
      sum_integral_le_of_measure_le (cover_variations_le occ true J) hB
        (hBi.smul_measure ENNReal.ofReal_ne_top)
  have hsplit : reservedReplacementIntegral D π (min a 1) true =
      ∑ j, (cover.pieces true J j).term.price := reservedReplacementIntegral_eq_pairedPricesV3 phase
  rw [hsplit]
  calc
    _ ≤ ∑ j, |(cover.pieces true J j).term.price| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (L * (∫ z, B z ∂μ j) + error j) := Finset.sum_le_sum (fun j _ => localPrice j)
    _ = L * (∑ j, ∫ z, B z ∂μ j) + ∑ j, error j := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ L * (C * (max C (Real.sqrt C) * reservedCone D i π a)) + E :=
      add_le_add (mul_le_mul_of_nonneg_left (hcharge.trans
        (mul_le_mul_of_nonneg_left hConeInt hC.le)) hL) herror
    _ = _ := by ring

end SKUpper
