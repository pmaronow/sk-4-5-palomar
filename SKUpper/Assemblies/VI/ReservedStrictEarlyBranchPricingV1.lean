module
public import SKUpper.Assemblies.VI.ReservedStrictEarlyBranchCommonPaymentV1
public import SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixGroupingV4
public import SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedStrictEarlyBranchCommonLawV1
import all SKUpper.Assemblies.VI.ReservedRawFixedJointRankCellV1
import all SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixNormV4
import all SKUpper.Assemblies.III.CrossedReuseBandEstimates

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

abbrev StrictEarlyBranchPieceV1 {D : Trial} {π : Measure (Level × Level)} (a : ℝ)
    {exterior : Set (Level × Level)} (paired : ReservedPairedAppendsV3 D exterior) (z : exterior) :=
  ReservedPairedNativePieceV3 D π a true paired (strictEarlyBranchKeyV1 (paired.strict z).val)

def strictEarlyBranchRankLabelV1 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (z : exterior) (w : ℝ) :
    (strictEarlyBranchKeyV1 (paired.strict z).val).Labels :=
  (z.val,fun _ => w)

theorem measurable_strictEarlyBranchRankLabelV1 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (z : exterior) :
    Measurable (strictEarlyBranchRankLabelV1 paired z) :=
  measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)

def strictEarlyBranchRankRegionV1 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z) : Set ℝ :=
  {w | strictEarlyBranchRankLabelV1 paired z w ∈ P.native.occupied ∧
    w ∈ Ioo 0 (1 - D.s) ∧ z.val.2 < freeQuantile D w ∧ freeQuantile D w ≤ z.val.1}

theorem measurableSet_strictEarlyBranchRankRegionV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z) :
    MeasurableSet (strictEarlyBranchRankRegionV1 z P) := by
  have hQuantile : Measurable (freeQuantile D) := measurable_freeQuantile D
  exact (measurable_strictEarlyBranchRankLabelV1 paired z P.native.occupiedMeasurable).inter
    (measurableSet_Ioo.inter ((hQuantile measurableSet_Ioi).inter (hQuantile measurableSet_Iic)))

def strictEarlyBranchRankWeightV1 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z) : ℝ → ℝ :=
  (strictEarlyBranchRankRegionV1 z P).indicator
    (P.native.paying.coefficient ∘ strictEarlyBranchRankLabelV1 paired z)

theorem measurable_strictEarlyBranchRankWeightV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z) :
    Measurable (strictEarlyBranchRankWeightV1 z P) :=
  (P.measurableCoefficient.comp (measurable_strictEarlyBranchRankLabelV1 paired z)).indicator
    (measurableSet_strictEarlyBranchRankRegionV1 z P)

def strictEarlyBranchScopedRankPriceV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z) (band : ℕ) : ℝ :=
  ∫ w, strictEarlyBranchRankWeightV1 z P w *
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw (strictEarlyBranchRankLabelV1 paired z w))
    ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)

private abbrev commonQField (D : Trial) (q : Level) : MeasurableSpace (StrictEarlyBranchCommonSampleV1 D) :=
  MeasurableSpace.comap (strictEarlyBranchPhysicalRetainedV1 D q q ∘ Prod.fst) inferInstance

private theorem commonProjected_eq_condExp {D : Trial} (a : ℝ) {p q : Level}
    (hqp : q ≤ p)
    (hZ : Integrable (strictEarlyBranchCommonTerminalV1 D a p q) (strictEarlyBranchCommonLawV1 D p q)) :
    (strictEarlyBranchCommonLawV1 D p q)[strictEarlyBranchCommonTerminalV1 D a p q | commonQField D q]
      =ᵐ[strictEarlyBranchCommonLawV1 D p q] strictEarlyBranchProjectedTerminalV1 D a p q ∘ Prod.fst := by
  let Q := strictEarlyBranchCommonLawV1 D p q
  let Z := strictEarlyBranchCommonTerminalV1 D a p q
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q p
  let κ : Kernel (StrictEarlyBranchRetainedV1 D) (StrictEarlyBranchSiblingRecordV1 D) :=
    (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1).comap
      Prod.fst measurable_fst
  let _ := fixedSibling_markov D hqp
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  let _ : IsProbabilityMeasure Q := strictEarlyBranchCommonLaw_probabilityV1 D hqp
  let _ := strictEarlyBranchRawKernel_markovV1 D a hqp (le_refl p)
  let observe := strictEarlyBranchPhysicalRetainedV1 D q q ∘
    (Prod.fst : StrictEarlyBranchCommonSampleV1 D → Sample D)
  have hObs : Measurable observe := (measurable_strictEarlyBranchPhysicalRetainedV1 D q q).comp measurable_fst
  have hJoint := strictEarlyBranchCommonLaw_jointV1 D a (q := q) (r := q) le_rfl hqp
  rw [strictEarlyBranchRawKernel_eq_commonV1 a le_rfl hqp] at hJoint
  have h := condExp_of_jointTerminalLaw Q hObs hZ _ hJoint
  filter_upwards [h] with x hx
  change Q[Z | commonQField D q] x = _
  rw [hx]
  change (∫ t, t ∂((Kernel.id ×ₖ κ).map (strictEarlyBranchSiblingTerminalV1 D a p q p)) (observe x)) = _
  rw [map_pairId_apply κ _ (measurable_strictEarlyBranchSiblingTerminalV1 D a p q p)]
  have hf : Measurable (fun v => strictEarlyBranchSiblingTerminalV1 D a p q p (observe x,v)) :=
    (measurable_strictEarlyBranchSiblingTerminalV1 D a p q p).comp measurable_prodMk_left
  exact integral_map hf.aemeasurable
    ((show Measurable (fun t : ℝ => t) from measurable_id).aestronglyMeasurable)

theorem strictEarlyBranchScopedRankPrice_eq_projectedV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} (ha : 0 ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z) (band : ℕ) :
    strictEarlyBranchScopedRankPriceV1 z P band =
      ∫ w, strictEarlyBranchRankWeightV1 z P w *
        (∫ x, strictEarlyBranchProjectedTerminalV1 D a z.val.1 z.val.2 x *
          centeredSelf D (freeQuantile D w) x ∂physicalLaw D)
        ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band) := by
  unfold strictEarlyBranchScopedRankPriceV1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  by_cases hw : w ∈ strictEarlyBranchRankRegionV1 z P
  · obtain ⟨hy, hRank, hFuture, hLate⟩ := hw
    exact congrArg (fun t => strictEarlyBranchRankWeightV1 z P w * t)
      (strictEarlyBranch_selectedProjectedIntegralV1 domain z hRank hFuture hLate ha P hy)
  · have hw₀ : strictEarlyBranchRankWeightV1 z P w = 0 := indicator_of_notMem hw _
    simp only [hw₀, zero_mul]

theorem strictEarlyBranchScopedRankPrice_abs_leV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {A k : ℝ} (hA : 0 ≤ A) (op : ReservedRawPrefixRankOperatorOnV4 D A k)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) (min a 1) paired z) (band : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hWeight : ∀ w ∈ strictEarlyBranchRankRegionV1 z P,
      |P.native.paying.coefficient (strictEarlyBranchRankLabelV1 paired z w)| ≤ B) :
    |strictEarlyBranchScopedRankPriceV1 z P band| ≤
      Real.sqrt 2 * A * logSize D.N ^ k * B / Real.sqrt (signedMass D) *
        reservedRawThermalExteriorEnvelopeV4 D a z.val := by
  let p := z.val.1
  let q := z.val.2
  let f := strictEarlyBranchRankWeightV1 z P
  let N := reservedRawThermalExteriorEnvelopeV4 D a z.val
  have hqp : q ≤ p := (paired.ordered z z.property).2.1.le
  have hClip : 0 ≤ min a 1 := le_min ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ha) zero_le_one
  have hf : Measurable f := measurable_strictEarlyBranchRankWeightV1 z P
  have hfB (w : ℝ) : |f w| ≤ B := by
    by_cases hw : w ∈ strictEarlyBranchRankRegionV1 z P
    · change |strictEarlyBranchRankWeightV1 z P w| ≤ _
      rw [strictEarlyBranchRankWeightV1, indicator_of_mem hw]
      exact hWeight w hw
    · dsimp only [f, strictEarlyBranchRankWeightV1]
      rw [indicator_of_notMem hw,abs_zero]
      exact hB
  by_cases hActive : ∃ w, f w ≠ 0
  · obtain ⟨w₀,h₀⟩ := hActive
    have hReg : w₀ ∈ strictEarlyBranchRankRegionV1 z P := by
      by_contra hn
      exact h₀ (indicator_of_notMem hn _)
    obtain ⟨hOcc,hRank,hFuture,hLate⟩ := hReg
    let y := strictEarlyBranchRankLabelV1 paired z w₀
    let Ω : ReservedMeasuredTypeV2 := ⟨StrictEarlyBranchCommonSampleV1 D,inferInstance⟩
    let Q : ProbabilityMeasure Ω.carrier := ⟨strictEarlyBranchCommonLawV1 D p q,
      strictEarlyBranchCommonLaw_probabilityV1 D hqp⟩
    let μ := (Q : Measure Ω.carrier)
    let Z := strictEarlyBranchCommonTerminalV1 D (min a 1) p q
    let proj := strictEarlyBranchProjectedTerminalV1 D (min a 1) p q
    let W := μ[Z | commonQField D q]
    have hZ : Measurable Z := measurable_strictEarlyBranchCommonTerminalV1 D (min a 1) p q
    have hp : Measurable proj := measurable_strictEarlyBranchProjectedTerminalV1 D (min a 1) hqp
    have hField : commonQField D q ≤ (inferInstance : MeasurableSpace Ω.carrier) :=
      ((measurable_strictEarlyBranchPhysicalRetainedV1 D q q).comp measurable_fst).comap_le
    have hPayLaw := strictEarlyBranch_selectedPairedLawV1 domain z hRank hFuture hLate P hOcc
    have hS : Measurable (fun x : Ω.carrier => centeredSelf D (freeQuantile D w₀) x.1) :=
      (((QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
        (oldTimeBound D) (freeQuantile D w₀)).sub_const _).comp measurable_fst)
    have hMarg : μ.map Z = (P.native.paying.testLaw y).map (fun x => x.2.1) := by
      have hh := congrArg (Measure.map Prod.fst) hPayLaw
      change ((P.native.paying.testLaw y).map Prod.snd).map Prod.fst =
        (μ.map (fun x => (Z x,centeredSelf D (freeQuantile D w₀) x.1))).map Prod.fst at hh
      rw [Measure.map_map measurable_fst measurable_snd, Measure.map_map measurable_fst (hZ.prodMk hS)] at hh
      exact hh.symm
    have hZLp : MemLp Z 2 μ := rawJointTerminal_memLp hClip P hOcc Q hZ hMarg
    have hW : Measurable W := (stronglyMeasurable_condExp.mono hField).measurable
    have hWLp : MemLp W 2 μ := hZLp.condExp (by norm_num)
    have hZnorm : reservedObservationL2V4 μ Z ≤ N := by
      have hSquare := (strictEarlyBranch_selectedPaidIntegralV1 domain z hRank hFuture hLate P hOcc).2
      change (∫ x, (x.2.1)^2 ∂P.native.paying.testLaw y) = (∫ x, (Z x)^2 ∂μ) at hSquare
      unfold reservedObservationL2V4
      change Real.sqrt (∫ x, (Z x)^2 ∂μ) ≤ N
      rw [← hSquare]
      exact reservedRawPrefixAnchor_norm_leV4 normalizedRowLawsV3.1 domain ha P hOcc
    have hWnorm : reservedObservationL2V4 μ W ≤ N := by
      refine le_trans ?_ hZnorm
      rw [observationL2_eq_lpNormV4 hWLp.aestronglyMeasurable,
        observationL2_eq_lpNormV4 hZLp.aestronglyMeasurable]
      exact hZLp.lpNorm_condExp_le_lpNorm (by norm_num)
    have hConditional : W =ᵐ[μ] proj ∘ Prod.fst :=
      commonProjected_eq_condExp (min a 1) hqp (hZLp.integrable (by norm_num))
    have hμ : μ.map Prod.fst = physicalLaw D := strictEarlyBranchCommonLaw_map_fstV1 D hqp
    have hRead (w : ℝ) :
      (∫ x, W x * centeredSelf D (freeQuantile D w) x.1 ∂μ) =
        ∫ x, proj x * centeredSelf D (freeQuantile D w) x ∂physicalLaw D := by
      rw [← hμ]
      have hMul : Measurable (fun x : Sample D => proj x * centeredSelf D (freeQuantile D w) x) :=
        hp.mul ((QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β
          (oldTime D) (oldTimeBound D) (freeQuantile D w)).sub_const _)
      rw [integral_map measurable_fst.aemeasurable hMul.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hConditional] with x hx
      exact congrArg (fun t => t * centeredSelf D (freeQuantile D w) x.1) hx
    have hOp := op Ω.carrier Q Prod.fst measurable_fst hμ band W f B hWLp hW hf hB hfB N hWnorm
    rw [strictEarlyBranchScopedRankPrice_eq_projectedV1 domain hClip z P band]
    change |∫ w, f w * (∫ x, W x * centeredSelf D (freeQuantile D w) x.1 ∂μ)
      ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)| ≤ _ at hOp
    simp_rw [hRead] at hOp
    exact hOp
  · have hf₀ (w : ℝ) : f w = 0 := by
      by_contra hn
      exact hActive ⟨w,hn⟩
    have hzero : strictEarlyBranchScopedRankPriceV1 z P band = 0 := by
      unfold strictEarlyBranchScopedRankPriceV1
      change (∫ w, f w * _ ∂_) = 0
      simp only [hf₀, zero_mul, integral_zero]
    have hLog : 0 ≤ logSize D.N := by
      unfold logSize
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by
        exact_mod_cast (show 1 ≤ 2 + D.N by omega))]
    rw [hzero,abs_zero]
    have hN := reservedRawThermalExteriorEnvelope_nonnegV4 ha z.val
    positivity

theorem strictEarlyBranchScopedRankPrice_uniformV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {A k : ℝ} (hA : 0 ≤ A) (op : ReservedRawPrefixRankOperatorOnV4 D A k)
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (hExterior : ∀ z ∈ exterior, |responseWeight D z| ≤ 2)
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) (min a 1) paired z) (band : ℕ) :
    |strictEarlyBranchScopedRankPriceV1 z P band| ≤
      Real.sqrt 2 * A * logSize D.N ^ k * (864 * D.β^4) / Real.sqrt (signedMass D) *
        reservedRawThermalExteriorEnvelopeV4 D a z.val :=
  strictEarlyBranchScopedRankPrice_abs_leV1 domain hA op ha z P band (by positivity)
    (fun _ hw => reservedCoherentCoefficientBoundV3 normalizedRowLawsV3.1 test P hExterior _ hw.1)

end SKUpper.Route
