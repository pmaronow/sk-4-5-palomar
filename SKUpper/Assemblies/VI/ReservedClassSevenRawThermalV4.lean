module

public import SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3
public import SKUpper.Assemblies.VI.ReservedClassSevenFreshV2
import all SKUpper.Assemblies.VI.ReservedClassSevenFreshV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal
namespace SKUpper

def reservedProtectedThermalReadV4 {D : Trial} {H : HistoryTree 4}
    (q : Level) (X : ConnectedSummand H) (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  overlap D.N (y.2.1 (X.original 2)) (y.2.1 (X.original 3)) -
    enteringSelf D q y.1 (y.2.2 0)

def reservedOriginalOverrunReadV4 {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool)
    (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  let original := if originalFirst then X.first else X.second
  let slot : Fin 3 := if originalFirst then 1 else 2
  let B := physicalPairPart D X.history.original original y.1 y.2.1 (y.2.2 slot) .prefix
  let Q := enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q
  max 0 (|B| - 2 * |Q| - a)

theorem reservedOriginalOverrunRead_eq_zeroV4 {D : Trial} {H : HistoryTree 4}
    (q : Level) {a : ℝ} (ha : 0 ≤ a) (X : ConnectedSummand H) (originalFirst : Bool)
    (y : ObservedTreeSample D.N X.arity 3)
    (mark : pairMeet X.history.original (if originalFirst then X.first else X.second) = q)
    (field : y.2.2 (if originalFirst then 1 else 2) = y.2.2 0) :
    reservedOriginalOverrunReadV4 (D := D) q a X originalFirst y = 0 := by
  dsimp only [reservedOriginalOverrunReadV4, physicalPairPart]
  rw [mark, field, max_eq_left]
  linarith only [ha, abs_nonneg (enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q)]

def reservedObservationL2V4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ y, (f y)^2 ∂μ)

private theorem ReservedBoundedObs.memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (h : ReservedBoundedObs f) :
    MemLp f 2 μ := by
  obtain ⟨hm, C, hC⟩ := h
  exact MemLp.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private theorem ReservedBoundedObs.abs {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (h : ReservedBoundedObs f) :
    ReservedBoundedObs (fun x => |f x|) := by
  obtain ⟨hm, C, hC⟩ := h
  exact ⟨hm.abs, C, fun x => by simpa only [abs_abs] using hC x⟩

private theorem reservedSchwarzV4 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ y, |f y| * |g y| ∂μ) ≤ reservedObservationL2V4 μ f * reservedObservationL2V4 μ g := by
  have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hf' : MemLp (fun y => |f y|) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hf.norm
  have hg' : MemLp (fun y => |g y|) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _) hf' hg'
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, reservedObservationL2V4] using h

private theorem reservedOriginalOverrun_boundedV4 {D : Trial} {H : HistoryTree 4}
    (q : Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool) :
    ReservedBoundedObs (reservedOriginalOverrunReadV4 (D := D) q a X originalFirst) := by
  let B := fun y : ObservedTreeSample D.N X.arity 3 => physicalPairPart D X.history.original
    (if originalFirst then X.first else X.second) y.1 y.2.1
      (y.2.2 (if originalFirst then 1 else 2)) .prefix
  let Q := fun y : ObservedTreeSample D.N X.arity 3 =>
    enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q
  obtain ⟨hB, C, bC⟩ := reservedSummand_partBound D (l := 3) X.history.original
    (if originalFirst then X.first else X.second) (if originalFirst then 1 else 2) .prefix
  obtain ⟨hQ, R, bR⟩ := (reservedSummand_enteringBound D (k := X.arity) q (0 : Fin 3)).sub
    (ReservedBoundedObs.const (expectedSelfOverlap D q))
  change ReservedBoundedObs (fun y => max 0 (|B y| - 2*|Q y| - a))
  refine ⟨measurable_const.max ((hB.abs.sub (hQ.abs.const_mul 2)).sub_const a), C+|a|, ?_⟩
  intro y
  apply (abs_of_nonneg (le_max_left _ _)).trans_le
  have hb : |B y| ≤ C := bC y
  exact max_le (by linarith [abs_nonneg (B y), abs_nonneg a])
    (by linarith [abs_nonneg (Q y), neg_abs_le a])

theorem reservedReplacementMoment_rawThermal_abs_leV4 (rows : RowKernelStatement)
    {D : Trial} {H : HistoryTree 4} (q : Level) {a : ℝ} (ha : signedMesh D ≤ a)
    (X : ConnectedSummand H) (originalFirst : Bool) :
    let μ := physicalSummandLaw D X 2 3
    |reservedReplacementMoment (D := D) q (min a 1) X originalFirst .thermal true| ≤
      (7 * min a 1 * reservedObservationL2V4 μ (reservedProtectedThermalReadV4 q X) +
        signedMesh D * reservedObservationL2V4 μ (reservedOriginalOverrunReadV4 q a X originalFirst)) *
      reservedObservationL2V4 μ (reservedClassSevenFreshV2 X originalFirst .thermal) := by
  intro μ
  let G := X.history.original
  let P := reservedProtectedThermalReadV4 (D := D) q X
  let H := reservedOriginalOverrunReadV4 (D := D) q a X originalFirst
  let F := reservedClassSevenFreshV2 (D := D) X originalFirst .thermal
  have hraw : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    (rows D.N _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2 G.depth G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  have hP : ReservedBoundedObs P := (reservedSummand_overlapBound D (X.original 2, X.original 3)).sub
    (reservedSummand_enteringBound D q 0)
  have hH : ReservedBoundedObs H := reservedOriginalOverrun_boundedV4 q a X originalFirst
  have hF : ReservedBoundedObs F := reservedSummand_partBound D G
    (if originalFirst then X.second else X.first) (if originalFirst then 2 else 1) .thermal
  have hPF : Integrable (fun y => |P y| * |F y|) μ := (hP.abs.mul hF.abs).integrable
  have hHF : Integrable (fun y => |H y| * |F y|) μ := (hH.abs.mul hF.abs).integrable
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 0 ≤ 7 * min a 1 := mul_nonneg (by norm_num) (le_min (hT.trans ha) zero_le_one)
  let C : ObservedTreeSample D.N X.arity 3 → ℝ := fun y =>
    (reservedReplacementPair (D := D) q (min a 1) X originalFirst .thermal true y).1
  have hBound (y : ObservedTreeSample D.N X.arity 3) :
      |C y| ≤ (7 * min a 1) * |P y| + signedMesh D * |H y| := by
    rw [abs_of_nonneg (show 0 ≤ H y from le_max_left _ _)]
    cases originalFirst <;> exact reservedReplacementPair_rawAbs_leV2 q ha X _ .thermal y
  change |∫ y, C y * F y ∂μ| ≤ _
  calc
    _ ≤ ∫ y, |C y * F y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (7*min a 1) * (|P y| * |F y|) + signedMesh D * (|H y| * |F y|) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => abs_nonneg _
      · exact (hPF.const_mul _).add (hHF.const_mul _)
      · exact Eventually.of_forall fun y => by
          dsimp only
          rw [abs_mul, ← mul_assoc, ← mul_assoc, ← add_mul]
          exact mul_le_mul_of_nonneg_right (hBound y) (abs_nonneg _)
    _ = (7*min a 1) * (∫ y, |P y| * |F y| ∂μ) +
        signedMesh D * (∫ y, |H y| * |F y| ∂μ) := by
      rw [integral_add (hPF.const_mul _) (hHF.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (7*min a 1) * (reservedObservationL2V4 μ P * reservedObservationL2V4 μ F) +
        signedMesh D * (reservedObservationL2V4 μ H * reservedObservationL2V4 μ F) :=
      add_le_add (mul_le_mul_of_nonneg_left (reservedSchwarzV4 hP.memLp_two hF.memLp_two) hA)
        (mul_le_mul_of_nonneg_left (reservedSchwarzV4 hH.memLp_two hF.memLp_two) hT)
    _ = _ := by ring

structure ReservedRawThermalExteriorNormsOnV4 {D : Trial} {H : HistoryTree 4}
    (z : Level × Level) (a : ℝ) (X : ConnectedSummand H) (originalFirst : Bool) : Prop where
  protectedSquare : (∫ y, (reservedProtectedThermalReadV4 (D := D) z.2 X y)^2
      ∂physicalSummandLaw D X 2 3) ≤ physicalThermalSquare D z.2
  overrunSquare : (∫ y, (reservedOriginalOverrunReadV4 (D := D) z.2 a X originalFirst y)^2
      ∂physicalSummandLaw D X 2 3) ≤ (reservedOverrunNorm D a z)^2

def reservedRawThermalExteriorEnvelopeV4 (D : Trial) (a : ℝ) (z : Level × Level) : ℝ :=
  7 * min a 1 * Real.sqrt (physicalThermalSquare D z.2) + signedMesh D * reservedOverrunNorm D a z

theorem reservedRawThermalExteriorEnvelope_nonnegV4 {D : Trial} {a : ℝ} (ha : signedMesh D ≤ a)
    (z : Level × Level) : 0 ≤ reservedRawThermalExteriorEnvelopeV4 D a z := by
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_min (hT.trans ha) zero_le_one))
    (Real.sqrt_nonneg _)) (mul_nonneg hT (Real.sqrt_nonneg _))

theorem reservedReplacementMoment_rawThermal_le_envelopeV4 (rows : RowKernelStatement)
    {D : Trial} {H : HistoryTree 4} (z : Level × Level) {a : ℝ} (ha : signedMesh D ≤ a)
    (X : ConnectedSummand H) (originalFirst : Bool)
    (norms : ReservedRawThermalExteriorNormsOnV4 (D := D) z a X originalFirst)
    {B : ℝ} (fresh : reservedObservationL2V4 (physicalSummandLaw D X 2 3)
      (reservedClassSevenFreshV2 X originalFirst .thermal) ≤ B) :
    |reservedReplacementMoment (D := D) z.2 (min a 1) X originalFirst .thermal true| ≤
      reservedRawThermalExteriorEnvelopeV4 D a z * B := by
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 0 ≤ 7 * min a 1 := mul_nonneg (by norm_num) (le_min (hT.trans ha) zero_le_one)
  have hP := Real.sqrt_le_sqrt norms.protectedSquare
  have hO := Real.sqrt_le_sqrt norms.overrunSquare
  rw [Real.sqrt_sq (show 0 ≤ reservedOverrunNorm D a z from Real.sqrt_nonneg _)] at hO
  apply (reservedReplacementMoment_rawThermal_abs_leV4 rows z.2 ha X originalFirst).trans
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hP hA) (mul_le_mul_of_nonneg_left hO hT))
    fresh (Real.sqrt_nonneg _) (reservedRawThermalExteriorEnvelope_nonnegV4 ha z)

theorem reservedClassSevenFreshThermal_norm_le_twoV4 (rows : RowKernelStatement)
    {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H) (originalFirst : Bool) :
    reservedObservationL2V4 (physicalSummandLaw D X 2 3)
      (reservedClassSevenFreshV2 X originalFirst .thermal) ≤ 2 := by
  let μ := physicalSummandLaw D X 2 3
  let G := X.history.original
  let pair := if originalFirst then X.second else X.first
  let slot : Fin 3 := if originalFirst then 2 else 1
  let F := reservedClassSevenFreshV2 (D := D) X originalFirst .thermal
  have hraw : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    (rows D.N _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2 G.depth G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  have hf (y : ObservedTreeSample D.N X.arity 3) : |F y| ≤ 2 := by
    have hs := reservedEnteringSelf_bounds D (pairMeet G pair) y.1 (y.2.2 slot)
    have ho := abs_vectorOverlap_le_one D.positiveSize (y.2.1 pair.1) (y.2.1 pair.2)
    change |overlap D.N (y.2.1 pair.1) (y.2.1 pair.2) - enteringSelf D (pairMeet G pair) y.1 (y.2.2 slot)| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hs.1]; linarith only [ho, hs.2])
  have hsq : (∫ y, (F y)^2 ∂μ) ≤ ∫ _ : ObservedTreeSample D.N X.arity 3, (4 : ℝ) ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
      (Eventually.of_forall fun y => by
        dsimp only
        simpa only [sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using
          pow_le_pow_left₀ (abs_nonneg (F y)) (hf y) 2)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsq
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by norm_num)

def reservedRawThermalPayingMarkV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key)
    (y : key.Labels) : (Level × Level) × Level :=
  (y.1, freeQuantile D (y.2 P.native.slot))

def reservedRawThermalJointVariationV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key) :
    Measure ((Level × Level) × Level) :=
  (SignedMeasure.totalVariation (P.native.paying.law.withDensityᵥ P.native.paying.coefficient)).map
    (reservedRawThermalPayingMarkV4 P)

private theorem reservedRawThermalPayingMark_measurableV4 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key) :
    Measurable (reservedRawThermalPayingMarkV4 P) :=
  measurable_fst.prodMk
    ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
      ((measurable_pi_apply P.native.slot).comp measurable_snd))

theorem reservedRawThermalJointVariation_map_originalV4 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key) :
    (reservedRawThermalJointVariationV4 P).map Prod.fst = P.variation := by
  unfold reservedRawThermalJointVariationV4 ReservedPairedNativePieceV3.variation
  rw [Measure.map_map measurable_fst (reservedRawThermalPayingMark_measurableV4 P)]
  rfl

theorem reservedRawThermalPiece_abs_le_jointVariationV4 (rows : RowKernelStatement)
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    (thermal : key.freshPart = .thermal) (ha : signedMesh D ≤ a)
    (norms : ∀ y ∈ P.native.occupied,
      ReservedRawThermalExteriorNormsOnV4 (D := D) y.1 a (P.native.source y).reservedSummand key.originalFirst)
    (F : Level → ℝ)
    (fresh : ∀ y ∈ P.native.occupied,
      let X := (P.native.source y).reservedSummand
      reservedObservationL2V4 (physicalSummandLaw D X 2 3)
        (reservedClassSevenFreshV2 X key.originalFirst .thermal) ≤ F ((reservedRawThermalPayingMarkV4 P y).2))
    (measured : Measurable (fun z : (Level × Level) × Level =>
      reservedRawThermalExteriorEnvelopeV4 D a z.1 * F z.2))
    (integrable : Integrable (fun z : (Level × Level) × Level =>
      reservedRawThermalExteriorEnvelopeV4 D a z.1 * F z.2) (reservedRawThermalJointVariationV4 P)) :
    |P.price| ≤ ∫ z, reservedRawThermalExteriorEnvelopeV4 D a z.1 * F z.2
      ∂reservedRawThermalJointVariationV4 P := by
  let μ := P.native.paying.law
  let c := P.native.paying.coefficient
  let mark := reservedRawThermalPayingMarkV4 P
  let W := fun z : (Level × Level) × Level => reservedRawThermalExteriorEnvelopeV4 D a z.1 * F z.2
  let J := fun y : key.Labels => reservedReplacementMoment (D := D) y.1.2 (min a 1)
    (P.native.source y).reservedSummand key.originalFirst .thermal true
  have hmark : Measurable mark := reservedRawThermalPayingMark_measurableV4 P
  have hDensity : SignedMeasure.totalVariation (μ.withDensityᵥ c) = μ.withDensity (fun y => ‖c y‖ₑ) := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ P.integrableCoefficient]
  have hInt : Integrable (W ∘ mark) (SignedMeasure.totalVariation (μ.withDensityᵥ c)) :=
    integrable.comp_measurable hmark
  have hc : Measurable (fun y => ‖c y‖ₑ) := P.measurableCoefficient.enorm
  have hTop : ∀ᵐ y ∂μ, ‖c y‖ₑ < ⊤ := Eventually.of_forall fun _ => enorm_lt_top
  have hBoundInt : Integrable (fun y => |c y| * W (mark y)) μ := by
    rw [hDensity] at hInt
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
      Function.comp_def] using (integrable_withDensity_iff_integrable_smul' hc hTop).mp hInt
  rw [reservedPairedNativePiece_price_eq_momentsV2 P, thermal]
  change |∫ y, c y * J y ∂μ| ≤ ∫ z, W z ∂reservedRawThermalJointVariationV4 P
  calc
    _ ≤ ∫ y, |c y * J y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |c y| * W (mark y) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hBoundInt ?_
      filter_upwards [ae_restrict_mem (μ := P.native.base.prod
        (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) P.native.occupiedMeasurable] with y hy
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (reservedReplacementMoment_rawThermal_le_envelopeV4 rows y.1 ha _ _ (norms y hy) (fresh y hy))
        (abs_nonneg _)
    _ = _ := by
      unfold reservedRawThermalJointVariationV4
      change _ = ∫ z, W z ∂((SignedMeasure.totalVariation (μ.withDensityᵥ c)).map mark)
      rw [integral_map hmark.aemeasurable measured.aestronglyMeasurable, hDensity,
        integral_withDensity_eq_integral_toReal_smul hc hTop]
      simp only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      rfl

theorem reservedRawThermalExteriorEnvelope_integral_leV4 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {a A C G : ℝ} (dom : ReservedExteriorDomainV2 D K tag i π C G)
    (ha : signedMesh D ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (trace : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      A * logSize D.N^2 / (signedMass D * cdf D q^2))
    (measured : Measurable (physicalThermalSquare D)) :
    Integrable (reservedRawThermalExteriorEnvelopeV4 D a) π ∧
    (∫ z, reservedRawThermalExteriorEnvelopeV4 D a z ∂π) ≤
      7 * C * Real.sqrt A * logSize D.N * (a / Real.sqrt (signedMass D)) +
        signedMesh D * Real.sqrt (C * signedBand D i * orderedOverflow D π a) := by
  let M := signedMass D
  let v := signedBand D i
  let T := signedMesh D
  let B := Real.sqrt A * logSize D.N / (Real.sqrt M * v)
  let F : Level × Level → ℝ := fun z => Real.sqrt (physicalThermalSquare D z.2)
  let O := reservedOverrunNorm D a
  have hρ := dom.2.1
  have hv : 0 < v := dom.2.2.1
  have hM : 0 < M := by
    have hN := D.positiveSize
    have hβ := D.positiveBeta
    dsimp [M, signedMass, clockMass, fieldSpeed]
    positivity
  have hL : 0 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith [Nat.cast_nonneg (α := ℝ) D.N])]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha0 : 0 ≤ a := hT.trans ha
  have hcap : 0 ≤ 7 * min a 1 := mul_nonneg (by norm_num) (le_min ha0 zero_le_one)
  have hF : ∀ᵐ z ∂π, F z ≤ B := by
    filter_upwards [dom.2.2.2.2.2.1] with z hz
    exact reservedBandThermalNorm_leV2 hA hρ trace hz.2.1 hz.2.2.2.1
  have hinF : Integrable F π :=
    Integrable.of_bound (measured.sqrt.comp measurable_snd).aestronglyMeasurable B
      (hF.mono fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hz)
  have hNorm : (∫ z, F z ∂π) ≤ B * (C * v) := by
    calc
      _ ≤ ∫ _ : Level × Level, B ∂π :=
        integral_mono_ae hinF (integrable_const _) hF
      _ = B * π.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left dom.2.2.2.2.1 hB
  have hMain : 7 * min a 1 * (∫ z, F z ∂π) ≤ 7 * C * Real.sqrt A * logSize D.N * (a / Real.sqrt M) := by
    calc
      _ ≤ 7 * min a 1 * (B * (C * v)) := mul_le_mul_of_nonneg_left hNorm hcap
      _ ≤ 7 * a * (B * (C * v)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
          (mul_nonneg hB (mul_nonneg hC hv.le))
      _ = _ := by dsimp [B]; field_simp [(Real.sqrt_pos.2 hM).ne', hv.ne']
  obtain ⟨hinO, hO⟩ := reservedOverrunNorm_integral_leV2 D ha0 π
  have hTail : (∫ z, O z ∂π) ≤ Real.sqrt (C * v * orderedOverflow D π a) := by
    calc
      _ ≤ Real.sqrt (π.real univ) * Real.sqrt (orderedOverflow D π a) := hO
      _ ≤ Real.sqrt (C * v) * Real.sqrt (orderedOverflow D π a) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt dom.2.2.2.2.1) (Real.sqrt_nonneg _)
      _ = _ := (Real.sqrt_mul (mul_nonneg hC hv.le) _).symm
  change Integrable (fun z => 7 * min a 1 * F z + T * O z) π ∧
    (∫ z, 7 * min a 1 * F z + T * O z ∂π) ≤ _
  refine ⟨(hinF.const_mul _).add (hinO.const_mul _), ?_⟩
  rw [integral_add (hinF.const_mul _) (hinO.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add hMain (mul_le_mul_of_nonneg_left hTail hT)

end SKUpper
