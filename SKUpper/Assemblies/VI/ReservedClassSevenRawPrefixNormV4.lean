module
public import SKUpper.Assemblies.VI.ReservedClassSevenOriginalOverrunV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawThermalV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3
import all SKUpper.Assemblies.VI.ReservedClassSevenFreshV2
import all SKUpper.Assemblies.VI.ReservedReplacementTransportV11

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped ENNReal
namespace SKUpper

private theorem observationL2_eq_lpNormV4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    reservedObservationL2V4 μ f = lpNorm f 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [reservedObservationL2V4, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
    sq_abs, Real.sqrt_eq_rpow]
  norm_num

private theorem rawPrefixFirstSlot_normV4 (rows : RowKernelStatement)
    {D : Trial} {H : HistoryTree 4} (q : Level) {a : ℝ} (ha : signedMesh D ≤ a)
    (X : ConnectedSummand H) (originalFirst : Bool) (fresh : OverlapPart) :
    let μ := physicalSummandLaw D X 2 3
    reservedObservationL2V4 μ (fun y =>
      (reservedReplacementPair (D := D) q (min a 1) X originalFirst fresh true y).1) ≤
      7 * min a 1 * reservedObservationL2V4 μ (reservedProtectedThermalReadV4 q X) +
        signedMesh D * reservedObservationL2V4 μ (reservedOriginalOverrunReadV4 q a X originalFirst) := by
  intro μ
  let G := X.history.original
  let P := reservedProtectedThermalReadV4 (D := D) q X
  let O := reservedOriginalOverrunReadV4 (D := D) q a X originalFirst
  let C := fun y => (reservedReplacementPair (D := D) q (min a 1) X originalFirst fresh true y).1
  let c := 7 * min a 1
  let t := signedMesh D
  have hraw : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    (rows D.N _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2 G.depth G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  have hP : ReservedBoundedObs P := (reservedSummand_overlapBound D (X.original 2, X.original 3)).sub
    (reservedSummand_enteringBound D q 0)
  have hO : ReservedBoundedObs O := reservedOriginalOverrun_boundedV4 q a X originalFirst
  have hC : Measurable C := (measurable_reservedReplacementPairV11 X q (min a 1) originalFirst true fresh).fst
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (le_min (ht.trans ha) zero_le_one)
  have hBound (y) : ‖C y‖ ≤ (c • |P| + t • |O|) y := by
    change |C y| ≤ c * |P y| + t * |O y|
    rw [abs_of_nonneg (show 0 ≤ O y from le_max_left _ _)]
    cases originalFirst <;> exact reservedReplacementPair_rawAbs_leV2 q ha X _ fresh y
  have hP₂ : MemLp P 2 μ := hP.memLp_two
  have hO₂ : MemLp O 2 μ := hO.memLp_two
  have hw₁ : MemLp (c • |P|) 2 μ := hP₂.norm.const_smul c
  have hw₂ : MemLp (t • |O|) 2 μ := hO₂.norm.const_smul t
  have hm := lpNorm_mono_real (hw₁.add hw₂) hBound
  rw [observationL2_eq_lpNormV4 hC.aestronglyMeasurable,
    observationL2_eq_lpNormV4 hP₂.aestronglyMeasurable, observationL2_eq_lpNormV4 hO₂.aestronglyMeasurable]
  refine hm.trans ((lpNorm_add_le hw₁ (by norm_num)).trans_eq ?_)
  rw [lpNorm_const_smul, lpNorm_const_smul, lpNorm_abs hP₂.aestronglyMeasurable,
    lpNorm_abs hO₂.aestronglyMeasurable]
  simp only [Real.nnnorm_of_nonneg hc, Real.nnnorm_of_nonneg ht]
  rfl

theorem reservedRawPrefixAnchor_norm_leV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    Real.sqrt (∫ x, (x.2.1)^2 ∂P.native.paying.testLaw y) ≤ reservedRawThermalExteriorEnvelopeV4 D a y.1 := by
  let M := P.native.source y
  let X := M.reservedSummand
  let μ : Measure (ObservedTreeSample D.N M.second.arity 3) := physicalSummandLaw D X 2 3
  let read := fun z : ObservedTreeSample D.N M.second.arity 3 =>
    P.native.test y (z.1, z.2.1 ∘ P.native.draw y, z.2.2)
  have hread : Measurable read := Marked.measurable_sourceObservationRead P.native.source
    P.native.draw P.native.test (P.native.testMeasurable y hy)
  have hsq : Measurable (fun z : PUnit × ℝ × ℝ => (z.2.1)^2) := measurable_snd.fst.pow_const 2
  change Real.sqrt (∫ x, (x.2.1)^2 ∂(observedTreeLaw (physicalRow D) M.second.after.original
    (P.native.draw y ∘ P.native.path) (P.native.mark y)).map read) ≤ _
  rw [integral_map hread.aemeasurable hsq.aestronglyMeasurable, P.paths y hy, P.marks y hy]
  have he : (∫ x, ((read x).2.1)^2 ∂μ) =
      ∫ x, ((reservedReplacementPair (D := D) y.1.2 (min a 1) X key.originalFirst key.freshPart true x).1)^2 ∂μ :=
    integral_congr_ae (.of_forall fun x => congrArg (fun t : ℝ × ℝ => t.1^2) (P.tests y hy x))
  change Real.sqrt (∫ x, ((read x).2.1)^2 ∂μ) ≤ _
  rw [he]
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have protectedEq := (reservedPairedPiece_thermalSquares_eqV4 domain P hy).1
  have overrunLe := reservedPairedPiece_originalOverrunSquare_leV4 domain (hT.trans ha) P hy
  have hBound := rawPrefixFirstSlot_normV4 rows y.1.2 ha X key.originalFirst key.freshPart
  refine hBound.trans ?_
  unfold reservedRawThermalExteriorEnvelopeV4 reservedObservationL2V4
  rw [protectedEq]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ hT)
  have h := Real.sqrt_le_sqrt overrunLe
  rwa [Real.sqrt_sq (show 0 ≤ reservedOverrunNorm D a y.1 from Real.sqrt_nonneg _)] at h

theorem reservedJointRawPrefix_fiberNormV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    {P : ReservedPairedNativePieceV3 D π (min a 1) true paired key}
    (joint : ReservedJointPrefixV2 P) {anchor : key.Labels} (hAnchor : anchor ∈ P.native.occupied) :
    ∃ (Ω : ReservedMeasuredTypeV2) (Q : ProbabilityMeasure Ω.carrier)
      (sample : Ω.carrier → Sample D) (Z : Ω.carrier → ℝ),
      Measurable sample ∧ (Q : Measure Ω.carrier).map sample = physicalLaw D ∧ Measurable Z ∧
      reservedObservationL2V4 (Q : Measure Ω.carrier) Z ≤ reservedRawThermalExteriorEnvelopeV4 D a anchor.1 ∧
      ∀ y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor,
        (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
          ∫ x, Z x * centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x) ∂(Q : Measure Ω.carrier) := by
  obtain ⟨Ω,Q,sample,Z,hs,hQ,hZ,hLaw,readout⟩ := reservedJointRawPrefix_fiberPriceV2 joint hAnchor
  refine ⟨Ω,Q,sample,Z,hs,hQ,hZ,?_,readout⟩
  unfold reservedObservationL2V4
  have hSquare : Measurable (fun r : ℝ => r^2) := measurable_id.pow_const 2
  rw [← integral_map hZ.aemeasurable hSquare.aestronglyMeasurable, hLaw,
    integral_map measurable_snd.fst.aemeasurable hSquare.aestronglyMeasurable]
  exact reservedRawPrefixAnchor_norm_leV4 rows domain ha P hAnchor

theorem reservedFixedRawPrefix_fiberNormV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    {P : ReservedPairedNativePieceV3 D π (min a 1) true paired key}
    {J : ℕ} {C V : ℝ} {selected parent : Option ℕ → ℕ → Measure (Level × Level)}
    (fixed : ReservedFixedV2 P true J C V selected parent)
    {anchor : key.Labels} (hAnchor : anchor ∈ P.native.occupied) :
    ∃ (Γ : ReservedMeasuredTypeV2) (Q : ProbabilityMeasure Γ.carrier)
      (sample : Γ.carrier → Sample D) (Z : Γ.carrier → ℝ)
      (past : Level → MeasurableSpace Γ.carrier) (departure : key.Labels → Level),
      Measurable sample ∧ (Q : Measure Γ.carrier).map sample = physicalLaw D ∧ Measurable Z ∧
      reservedObservationL2V4 (Q : Measure Γ.carrier) Z ≤ reservedRawThermalExteriorEnvelopeV4 D a anchor.1 ∧
      ∀ y ∈ reservedFixedFiber P.native.occupied P.native.slot true anchor,
        (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
          ∫ x, centeredSelf D (freeQuantile D (y.2 P.native.slot)) (sample x) *
            (Q : Measure Γ.carrier)[Z | past (departure y)] x ∂(Q : Measure Γ.carrier) := by
  obtain ⟨Γ,Q,sample,Z,past,departure,hs,hQ,hZ,hSquare,readout⟩ :=
    reservedFixedRawFiber_pairingV2 fixed hAnchor
  exact ⟨Γ,Q,sample,Z,past,departure,hs,hQ,hZ,
    (Real.sqrt_le_sqrt hSquare).trans (reservedRawPrefixAnchor_norm_leV4 rows domain ha P hAnchor), readout⟩

theorem reservedFixedRawPrefix_pulloutV4 {D : Trial} {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] (past : MeasurableSpace Ω) (hPast : past ≤ m)
    (sample : Ω → Sample D) (q : Level) (Z : Ω → ℝ) (hZ : Integrable Z Q)
    (hFresh : Measurable[past] (centeredSelf D q ∘ sample)) :
    (∫ x, centeredSelf D q (sample x) * Q[Z | past] x ∂Q) =
      ∫ x, centeredSelf D q (sample x) * Z x ∂Q := by
  let f := centeredSelf D q ∘ sample
  have hProd : Integrable (fun x => f x * Z x) Q :=
    hZ.bdd_mul (hFresh.mono hPast le_rfl).aestronglyMeasurable
      (.of_forall fun x => by simpa only [Real.norm_eq_abs, f, Function.comp_apply] using
        centeredSelf_abs_le_one D q (sample x))
  have he := condExp_mul_of_stronglyMeasurable_left hFresh.stronglyMeasurable hProd hZ
  exact (integral_congr_ae he.symm).trans (integral_condExp hPast)

end SKUpper
