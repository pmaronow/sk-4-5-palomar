module
public import SKUpper.Assemblies.VI.ReservedStrictEarlyBranchPricingV1
import all SKUpper.Assemblies.VI.ReservedStrictEarlyBranchPricingV1
import all SKUpper.Assemblies.VI.ReservedRawFixedJointRankCellV1
import all SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixNormV4
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3
import all SKUpper.Assemblies.III.CrossedReuseBandEstimates

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators
open SKUpper.Marked
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

def strictEarlyBranchGroupedRankWeightV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) a paired z) (w : ℝ) : ℝ :=
  ∑ j, strictEarlyBranchRankWeightV1 z (P j) w

def strictEarlyBranchGroupedRankPriceV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) a paired z) (band : ℕ) : ℝ :=
  ∑ j, strictEarlyBranchScopedRankPriceV1 z (P j) band

theorem measurable_strictEarlyBranchGroupedRankWeightV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) a paired z) :
    Measurable (strictEarlyBranchGroupedRankWeightV1 z P) := by
  unfold strictEarlyBranchGroupedRankWeightV1
  exact Finset.measurable_sum _ (fun j _ => measurable_strictEarlyBranchRankWeightV1 z (P j))

private theorem strictPieceWeight_bound
    {D : Trial} {π : Measure (Level × Level)} {a B : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z)
    (hB : 0 ≤ B)
    (hWeight : ∀ w ∈ strictEarlyBranchRankRegionV1 z P,
      |P.native.paying.coefficient (strictEarlyBranchRankLabelV1 paired z w)| ≤ B) (w : ℝ) :
    |strictEarlyBranchRankWeightV1 z P w| ≤ B := by
  by_cases hw : w ∈ strictEarlyBranchRankRegionV1 z P
  · rw [strictEarlyBranchRankWeightV1, indicator_of_mem hw]
    exact hWeight w hw
  · rw [strictEarlyBranchRankWeightV1, indicator_of_notMem hw, abs_zero]
    exact hB

theorem strictEarlyBranchGroupedRankWeight_boundV1
    {D : Trial} {π : Measure (Level × Level)} {a B : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) a paired z)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied)
    (hB : 0 ≤ B) (hWeight : ∀ j w, w ∈ strictEarlyBranchRankRegionV1 z (P j) →
      |(P j).native.paying.coefficient (strictEarlyBranchRankLabelV1 paired z w)| ≤ B)
    (w : ℝ) : |strictEarlyBranchGroupedRankWeightV1 z P w| ≤ B := by
  unfold strictEarlyBranchGroupedRankWeightV1
  by_cases hw : ∃ j, w ∈ strictEarlyBranchRankRegionV1 z (P j)
  · obtain ⟨j, hj⟩ := hw
    rw [Finset.sum_eq_single j]
    · exact strictPieceWeight_bound z (P j) hB (hWeight j) w
    · intro i _ hne
      apply indicator_of_notMem
      intro hi
      exact Set.disjoint_left.mp (hDisjoint hne) hi.1 hj.1
    · simp
  · have hzero (i : Fin n) : strictEarlyBranchRankWeightV1 z (P i) w = 0 :=
      indicator_of_notMem (fun hi => hw ⟨i,hi⟩) _
    simp only [hzero, Finset.sum_const_zero, abs_zero, hB]

theorem strictEarlyBranchRankRegion_departureV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) a paired z)
    {w : ℝ} (hw : w ∈ strictEarlyBranchRankRegionV1 z P) :
    reservedFixedDepartureV2 (strictEarlyBranchKeyV1 (paired.strict z).val) true
      (P.native.source (strictEarlyBranchRankLabelV1 paired z w)) = z.val.2 := by
  have hMoves := P.moves_eq _ hw.1
  have hSource := Option.some.inj (hMoves.symm.trans (strictEarlyBranch_pairedMovesV1 paired z w))
  obtain ⟨_,_,_,_,_,_,_,_,hDep,_⟩ := strictEarlyBranch_nativeGeometryV1 (paired.strict z) hw.2.1 hw.2.2.1
  rw [hSource]
  exact hDep

private theorem strictBranchProjectedModel_on_anchor
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) (P : StrictEarlyBranchPieceV1 (π := π) (min a 1) paired z)
    {w₀ : ℝ} (hRegion : w₀ ∈ strictEarlyBranchRankRegionV1 z P) :
    let μ := strictEarlyBranchCommonLawV1 D z.val.1 z.val.2
    ∃ W : StrictEarlyBranchCommonSampleV1 D → ℝ,
      Measurable W ∧ MemLp W 2 μ ∧
      reservedObservationL2V4 μ W ≤ reservedRawThermalExteriorEnvelopeV4 D a z.val ∧
      ∀ w : ℝ, (∫ x, W x * centeredSelf D (freeQuantile D w) x.1 ∂μ) =
        ∫ x, strictEarlyBranchProjectedTerminalV1 D (min a 1) z.val.1 z.val.2 x *
          centeredSelf D (freeQuantile D w) x ∂physicalLaw D := by
  intro μ
  let p := z.val.1
  let q := z.val.2
  let Z := strictEarlyBranchCommonTerminalV1 D (min a 1) p q
  let proj := strictEarlyBranchProjectedTerminalV1 D (min a 1) p q
  let W := μ[Z | commonQField D q]
  have hqp : q ≤ p := (paired.ordered z z.property).2.1.le
  let Ω : ReservedMeasuredTypeV2 := ⟨StrictEarlyBranchCommonSampleV1 D,inferInstance⟩
  let Q : ProbabilityMeasure Ω.carrier := ⟨μ,strictEarlyBranchCommonLaw_probabilityV1 D hqp⟩
  let _ : IsProbabilityMeasure μ := strictEarlyBranchCommonLaw_probabilityV1 D hqp
  obtain ⟨hOcc,hRank,hFuture,hLate⟩ := hRegion
  let y := strictEarlyBranchRankLabelV1 paired z w₀
  have hZ : Measurable Z := measurable_strictEarlyBranchCommonTerminalV1 D (min a 1) p q
  have hS (w : ℝ) : Measurable (centeredSelf D (freeQuantile D w)) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
      (oldTimeBound D) (freeQuantile D w)).sub_const _
  have hPaidS : Measurable (fun x : StrictEarlyBranchCommonSampleV1 D =>
      centeredSelf D (freeQuantile D w₀) x.1) := (hS w₀).comp measurable_fst
  have hMarg : μ.map Z = (P.native.paying.testLaw y).map (fun x => x.2.1) := by
    have hh := congrArg (Measure.map Prod.fst)
      (strictEarlyBranch_selectedPairedLawV1 domain z hRank hFuture hLate P hOcc)
    change ((P.native.paying.testLaw y).map Prod.snd).map Prod.fst =
      (μ.map (fun x => (Z x,centeredSelf D (freeQuantile D w₀) x.1))).map Prod.fst at hh
    rw [Measure.map_map measurable_fst measurable_snd,
      Measure.map_map measurable_fst (hZ.prodMk hPaidS)] at hh
    exact hh.symm
  have hClip : 0 ≤ min a 1 := le_min ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ha) zero_le_one
  have hZLp : MemLp Z 2 μ := rawJointTerminal_memLp hClip P hOcc Q hZ hMarg
  have hW : Measurable W :=
    (stronglyMeasurable_condExp.mono
      ((measurable_strictEarlyBranchPhysicalRetainedV1 D q q).comp measurable_fst).comap_le).measurable
  have hWLp : MemLp W 2 μ := hZLp.condExp (by norm_num)
  refine ⟨W,hW,hWLp,?_,?_⟩
  · have hNorm : reservedObservationL2V4 μ W ≤ reservedObservationL2V4 μ Z := by
      rw [observationL2_eq_lpNormV4 hWLp.aestronglyMeasurable,
        observationL2_eq_lpNormV4 hZLp.aestronglyMeasurable]
      exact hZLp.lpNorm_condExp_le_lpNorm (by norm_num)
    refine hNorm.trans ?_
    have hSquare := (strictEarlyBranch_selectedPaidIntegralV1 domain z hRank hFuture hLate P hOcc).2
    change (∫ x, (x.2.1)^2 ∂P.native.paying.testLaw y) = (∫ x, (Z x)^2 ∂μ) at hSquare
    change Real.sqrt (∫ x, (Z x)^2 ∂μ) ≤ _
    rw [← hSquare]
    exact reservedRawPrefixAnchor_norm_leV4 normalizedRowLawsV3.1 domain ha P hOcc
  · intro w
    rw [← strictEarlyBranchCommonLaw_map_fstV1 D hqp]
    have hProj := measurable_strictEarlyBranchProjectedTerminalV1 D (min a 1) hqp
    have hMul : Measurable (fun x : Sample D => proj x * centeredSelf D (freeQuantile D w) x) :=
      hProj.mul (hS w)
    rw [integral_map measurable_fst.aemeasurable hMul.aestronglyMeasurable]
    apply integral_congr_ae
    have hConditional : W =ᵐ[μ] proj ∘ Prod.fst :=
      commonProjected_eq_condExp (min a 1) hqp (hZLp.integrable (by norm_num))
    filter_upwards [hConditional] with x hx
    exact congrArg (fun t => t * centeredSelf D (freeQuantile D w) x.1) hx

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 500000 in
private theorem strictBranchCorrelation_measurable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sample : Ω → Sample D) (hSample : Measurable sample)
    (W : Ω → ℝ) (hW : Measurable W) :
    Measurable (fun w : ℝ => ∫ x, W x * centeredSelf D (freeQuantile D w) (sample x) ∂μ) := by
  have hPaid : Measurable (fun wr : ℝ × Ω => (freeQuantile D wr.1, sample wr.2)) :=
    ((measurable_freeQuantile D).comp measurable_fst).prodMk (hSample.comp measurable_snd)
  have hCenter : Measurable (fun wr : ℝ × Ω =>
      centeredSelf D (freeQuantile D wr.1) (sample wr.2)) := by
    change Measurable (Function.uncurry (centeredSelf D) ∘
      (fun wr : ℝ × Ω => (freeQuantile D wr.1, sample wr.2)))
    exact (centeredSelf_joint_measurable D).comp hPaid
  have hF : Measurable (fun wr : ℝ × Ω => W wr.2 * centeredSelf D (freeQuantile D wr.1) (sample wr.2)) :=
    (hW.comp measurable_snd).mul hCenter
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

set_option backward.isDefEq.respectTransparency true in
private theorem strictBranchCorrelation_bound {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (sample : Ω → Sample D) (hSample : Measurable sample)
    (W : Ω → ℝ) (hInt : Integrable W μ) (w : ℝ) :
    |∫ x, W x * centeredSelf D (freeQuantile D w) (sample x) ∂μ| ≤ ∫ x, |W x| ∂μ := by
  have hFixed : Measurable (centeredSelf D (freeQuantile D w)) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
      (oldTimeBound D) (freeQuantile D w)).sub_const _
  have hM : Measurable (fun x : Ω => centeredSelf D (freeQuantile D w) (sample x)) := hFixed.comp hSample
  have hI : Integrable (fun x : Ω => W x * centeredSelf D (freeQuantile D w) (sample x)) μ :=
    hInt.mul_bdd hM.aestronglyMeasurable (c := 1)
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using
        centeredSelf_abs_le_one D (freeQuantile D w) (sample x))
  refine abs_integral_le_integral_abs.trans (integral_mono hI.abs hInt.abs (fun x => ?_))
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (centeredSelf_abs_le_one D _ _) (abs_nonneg _)).trans_eq (mul_one _)

set_option maxHeartbeats 1500000 in

theorem strictEarlyBranchGroupedRankPrice_eq_and_abs_leV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {A k : ℝ} (hA : 0 ≤ A) (op : ReservedRawPrefixRankOperatorOnV4 D A k)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) (min a 1) paired z) (band : ℕ)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied)
    {B : ℝ} (hB : 0 ≤ B) (hWeight : ∀ j w, w ∈ strictEarlyBranchRankRegionV1 z (P j) →
      |(P j).native.paying.coefficient (strictEarlyBranchRankLabelV1 paired z w)| ≤ B) :
    (strictEarlyBranchGroupedRankPriceV1 z P band =
      ∫ w, strictEarlyBranchGroupedRankWeightV1 z P w *
        (∫ x, strictEarlyBranchProjectedTerminalV1 D (min a 1) z.val.1 z.val.2 x *
          centeredSelf D (freeQuantile D w) x ∂physicalLaw D)
        ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)) ∧
      |strictEarlyBranchGroupedRankPriceV1 z P band| ≤
        Real.sqrt 2 * A * logSize D.N ^ k * B / Real.sqrt (signedMass D) *
          reservedRawThermalExteriorEnvelopeV4 D a z.val := by
  let p := z.val.1
  let q := z.val.2
  let f := fun j => strictEarlyBranchRankWeightV1 z (P j)
  let g := strictEarlyBranchGroupedRankWeightV1 z P
  let ν := (freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band)
  let N := reservedRawThermalExteriorEnvelopeV4 D a z.val
  have hqp : q ≤ p := (paired.ordered z z.property).2.1.le
  have hClip : 0 ≤ min a 1 := le_min ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ha) zero_le_one
  by_cases hActive : ∃ j w, f j w ≠ 0
  · obtain ⟨j₀,w₀, h₀⟩ := hActive
    have hw₀ : w₀ ∈ strictEarlyBranchRankRegionV1 z (P j₀) := by
      by_contra hn
      exact h₀ (indicator_of_notMem hn _)
    obtain ⟨W,hW,hWLp,hNorm,hRead⟩ := strictBranchProjectedModel_on_anchor domain ha z (P j₀) hw₀
    let Ω : Type := StrictEarlyBranchCommonSampleV1 D
    let Q : ProbabilityMeasure Ω := ⟨strictEarlyBranchCommonLawV1 D p q,
      strictEarlyBranchCommonLaw_probabilityV1 D hqp⟩
    let μ := (Q : Measure Ω)
    let corr := fun w => ∫ x, W x * centeredSelf D (freeQuantile D w) x.1 ∂μ
    let _ : IsProbabilityMeasure (strictEarlyBranchCommonLawV1 D z.val.1 z.val.2) :=
      strictEarlyBranchCommonLaw_probabilityV1 D hqp
    have hWInt : Integrable W μ := hWLp.integrable (by norm_num)
    have hCorr : Measurable corr := strictBranchCorrelation_measurable μ Prod.fst measurable_fst W hW
    have hCorrBd (w : ℝ) : |corr w| ≤ ∫ x, |W x| ∂μ :=
      strictBranchCorrelation_bound μ Prod.fst measurable_fst W hWInt w
    let _ : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
    let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeRanks D.s).restrict _))
    have hInt (j : Fin n) : Integrable (fun w => f j w * corr w) ν := by
      have hfM := measurable_strictEarlyBranchRankWeightV1 z (P j)
      refine Integrable.of_bound (hfM.mul hCorr).aestronglyMeasurable
        (B * ∫ x, |W x| ∂μ) (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (strictPieceWeight_bound z (P j) hB (hWeight j) w) (hCorrBd w) (abs_nonneg _) hB
    have hExact (j : Fin n) : strictEarlyBranchScopedRankPriceV1 z (P j) band =
        ∫ w, f j w * corr w ∂ν := by
      rw [strictEarlyBranchScopedRankPrice_eq_projectedV1 domain hClip z (P j) band]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      exact congrArg (fun t => f j w * t) (hRead w).symm
    have hJoin : strictEarlyBranchGroupedRankPriceV1 z P band = ∫ w, g w * corr w ∂ν := by
      unfold strictEarlyBranchGroupedRankPriceV1
      simp_rw [hExact]
      rw [← integral_finsetSum _ (fun j _ => hInt j)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      exact (Finset.sum_mul _ _ _).symm
    refine ⟨hJoin.trans ?_,?_⟩
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      exact congrArg (fun t => g w * t) (hRead w)
    · rw [hJoin]
      exact op Ω Q Prod.fst measurable_fst (strictEarlyBranchCommonLaw_map_fstV1 D hqp)
        band W g B hWLp hW (measurable_strictEarlyBranchGroupedRankWeightV1 z P) hB
        (strictEarlyBranchGroupedRankWeight_boundV1 z P hDisjoint hB hWeight) N hNorm
  · have hZero (j : Fin n) (w : ℝ) : f j w = 0 := by
      by_contra h
      exact hActive ⟨j,w,h⟩
    have hPrice (j : Fin n) : strictEarlyBranchScopedRankPriceV1 z (P j) band = 0 := by
      unfold strictEarlyBranchScopedRankPriceV1
      change (∫ w, f j w * _ ∂_) = 0
      simp only [hZero,zero_mul,integral_zero]
    have hGroupZero (w : ℝ) : strictEarlyBranchGroupedRankWeightV1 z P w = 0 := by
      unfold strictEarlyBranchGroupedRankWeightV1
      change (∑ j, f j w) = 0
      simp only [hZero,Finset.sum_const_zero]
    unfold strictEarlyBranchGroupedRankPriceV1
    simp only [hPrice,Finset.sum_const_zero,hGroupZero,zero_mul,integral_zero,abs_zero]
    refine ⟨True.intro,?_⟩
    have hLog : 0 ≤ logSize D.N := by
      unfold logSize
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by
        exact_mod_cast (show 1 ≤ 2 + D.N by omega))]
    have hN := reservedRawThermalExteriorEnvelope_nonnegV4 ha z.val
    positivity

theorem strictEarlyBranchGroupedRankPrice_uniformV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {A k : ℝ} (hA : 0 ≤ A) (op : ReservedRawPrefixRankOperatorOnV4 D A k)
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (hExterior : ∀ z ∈ exterior, |responseWeight D z| ≤ 2)
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) (min a 1) paired z) (band : ℕ)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied) :
    |strictEarlyBranchGroupedRankPriceV1 z P band| ≤
      Real.sqrt 2 * A * logSize D.N ^ k * (864 * D.β^4) / Real.sqrt (signedMass D) *
        reservedRawThermalExteriorEnvelopeV4 D a z.val :=
  (strictEarlyBranchGroupedRankPrice_eq_and_abs_leV1 domain hA op ha z P band hDisjoint (by positivity)
    (fun j _ hw => reservedCoherentCoefficientBoundV3 normalizedRowLawsV3.1 test (P j) hExterior _ hw.1)).2

end SKUpper.Route
