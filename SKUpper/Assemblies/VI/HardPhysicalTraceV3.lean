module
public import SKUpper.Assemblies.VI.HardPhysicalMomentsV3
import QuantitativePaper.VectorReplicaDefectMeasurability
import QuantitativePaper.VectorScoreEnergyLimit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped BigOperators
namespace SKUpper

private theorem hardTrace_integrable_of_bound {A : Type*} [MeasurableSpace A]
    {ν : Measure A} [IsFiniteMeasure ν] {f : A → ℝ} (hf : Measurable f) (C : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hb)

private theorem hardTrace_self_bounds (D : Trial) (q : Level) (z : Sample D) :
    0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
  vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z

private theorem hardTrace_expected_bounds (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem hardTrace_conditional_split (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q =
      thermalSquare D q + vectorCenteredSelfOverlapSecond (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q := by
  let J := physicalLaw D
  let K := terminalKernel D q
  let X := fun yz : ForkSample D => overlap D.N yz.2.1 yz.2.2
  let raw := fun yz : ForkSample D => (X yz - (q : ℝ))^2
  let thermal := fun yz : ForkSample D => (X yz - selfOverlap D q yz.1)^2
  let bias := fun z : Sample D => (selfOverlap D q z - (q : ℝ))^2
  let _ : IsProbabilityMeasure J :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel K := vectorConditionalTerminalSpinKernel_markov ..
  let _ : IsProbabilityMeasure (J ⊗ₘ (K ×ₖ K)) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hX : Measurable X :=
    (measurable_of_finite (fun y : Configuration D.N × Configuration D.N => overlap D.N y.1 y.2)).comp
      measurable_snd
  have hself := measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hraw : Integrable raw (J ⊗ₘ (K ×ₖ K)) := by
    apply hardTrace_integrable_of_bound ((hX.sub measurable_const).pow_const 2) 4
    intro yz
    have hx := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize yz.2.1 yz.2.2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [raw, X]
    nlinarith [q.property.1, q.property.2]
  have htherm : Integrable thermal (J ⊗ₘ (K ×ₖ K)) := by
    apply hardTrace_integrable_of_bound ((hX.sub (hself.comp measurable_fst)).pow_const 2) 4
    intro yz
    have hx := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize yz.2.1 yz.2.2)
    obtain ⟨h0, h1⟩ := hardTrace_self_bounds D q yz.1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (overlap D.N yz.2.1 yz.2.2 - selfOverlap D q yz.1)^2 ≤ 4
    nlinarith
  have hbias : Integrable bias J := by
    apply hardTrace_integrable_of_bound ((hself.sub measurable_const).pow_const 2) 1
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (selfOverlap D q z - (q : ℝ))^2 ≤ 1
    obtain ⟨h0, h1⟩ := hardTrace_self_bounds D q z
    nlinarith [q.property.1, q.property.2]
  have hτ : oldTime D < 1 := by unfold oldTime; linarith
  have first : ∀ᵐ z ∂J, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂K z) = spinMean D q z.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment D.profile.val
      D.β (oldTime D) D.s D.positiveBeta.ne' hτ q i
  have rows : (fun z => ∫ y, raw (z, y) ∂(K ×ₖ K) z) =ᵐ[J]
      fun z => (∫ y, thermal (z, y) ∂(K ×ₖ K) z) + bias z := by
    filter_upwards [first] with z hz
    simp only [raw, thermal, bias, X]
    rw [Kernel.prod_apply, integral_overlap_defect_spin_product, integral_overlap_defect_spin_product]
    simp_rw [hz]
    have hs : (1 / (D.N : ℝ)) * ∑ i, (spinMean D q z.1 i)^2 = selfOverlap D q z := by
      unfold selfOverlap vectorSelfOverlap spinMean
      rw [EuclideanSpace.real_norm_sq_eq]
      ring
    rw [hs]
    ring
  have hOuter : Integrable (fun z => ∫ y, thermal (z, y) ∂(K ×ₖ K) z) J := by
    have h := ((Measure.integrable_compProd_iff htherm.aestronglyMeasurable).mp htherm).2
    dsimp only [thermal] at h ⊢
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h
  change (∫ yz, raw yz ∂(J ⊗ₘ (K ×ₖ K))) =
    (∫ yz, thermal yz ∂(J ⊗ₘ (K ×ₖ K))) + ∫ z, bias z ∂J
  rw [Measure.integral_compProd hraw, Measure.integral_compProd htherm, ← integral_add hOuter hbias]
  exact integral_congr_ae rows

private theorem hardTrace_bias_split (D : Trial) (q : Level) :
    vectorCenteredSelfOverlapSecond (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q =
      varianceIntegrand D q + hardMismatch D q := by
  let J := physicalLaw D
  let _ : IsProbabilityMeasure J :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let X := selfOverlap D q
  let a := expectedSelfOverlap D q
  let m := a - (q : ℝ)
  let centered := fun z => X z - a
  have hMeas : Measurable X :=
    measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hX : Integrable X J := hardTrace_integrable_of_bound hMeas 1 fun z => by
    rw [Real.norm_of_nonneg (hardTrace_self_bounds D q z).1]
    exact (hardTrace_self_bounds D q z).2
  have hCenter : Integrable centered J := hX.sub (integrable_const _)
  have hSq : Integrable (fun z => (centered z)^2) J := by
    apply hardTrace_integrable_of_bound ((hMeas.sub measurable_const).pow_const 2) 1
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [centered, X, a]
    obtain ⟨h0, h1⟩ := hardTrace_self_bounds D q z
    obtain ⟨ha0, ha1⟩ := hardTrace_expected_bounds D q
    nlinarith
  have hMean : (∫ z, X z ∂J) = a :=
    integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hZero : (∫ z, centered z ∂J) = 0 := by
    dsimp only [centered]
    rw [integral_sub hX (integrable_const _), hMean]
    simp
  have hExpand : (fun z => (X z - (q : ℝ))^2) =
      fun z => (centered z)^2 + (2*m) * centered z + m^2 := by
    funext z
    dsimp [centered, m]
    ring
  change (∫ z, (X z - (q : ℝ))^2 ∂J) = (∫ z, (centered z)^2 ∂J) + m^2
  have hadd := integral_add (hSq.add (hCenter.const_mul (2*m))) (integrable_const (μ := J) (m^2))
  have hpair := integral_add hSq (hCenter.const_mul (2*m))
  simp only [Pi.add_apply] at hadd hpair
  rw [hExpand, hadd, hpair, integral_const_mul, hZero]
  simp

set_option maxHeartbeats 1200000 in
private theorem hardTrace_longitudinal_integrable (D : Trial) [IsFiniteMeasure (freeMeasure D)] :
    Integrable (longitudinal D) (freeMeasure D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hscore := measurable_vectorMeasureOverlapScore_joint (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hmean := measurable_vectorMeasureSpinMean_joint (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hself : Measurable (fun p : Level × Sample D => selfOverlap D p.1 p.2) :=
    (hmean.norm.pow_const 2).div_const _
  have hcenter : Measurable (fun p : Level × Sample D => centeredScore D p.1 p.2 ^ 2) :=
    (hscore.sub (hself.div_const 2)).pow_const 2
  have hLong : Measurable (longitudinal D) := hcenter.stronglyMeasurable.integral_prod_right'.measurable
  apply hardTrace_integrable_of_bound hLong 4
  intro q
  let score := fun z : Sample D => centeredScore D q z ^ 2
  have hn (z : Sample D) : 0 ≤ score z := sq_nonneg _
  have hb (z : Sample D) : score z ≤ 4 := by
    obtain ⟨hsp₀, hsp₁⟩ := abs_le.mp
      (vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z)
    obtain ⟨hself₀, hself₁⟩ := hardTrace_self_bounds D q z
    have h : |centeredScore D q z| ≤ 2 := by
      rw [abs_le]
      change -(3/2 : ℝ) ≤ spinScore D q z at hsp₀
      change spinScore D q z ≤ (3/2 : ℝ) at hsp₁
      unfold centeredScore
      constructor <;> linarith
    change centeredScore D q z ^ 2 ≤ 4
    simpa only [sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h 2
  change ‖∫ z, score z ∂physicalLaw D‖ ≤ 4
  rw [Real.norm_of_nonneg (integral_nonneg hn)]
  have h := integral_mono_of_nonneg (μ := physicalLaw D) (.of_forall hn)
    (integrable_const (4 : ℝ)) (.of_forall hb)
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem physicalConditionalReplicaDefect_splitV3 (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q =
      varianceIntegrand D q + thermalSquare D q + (expectedSelfOverlap D q - (q : ℝ))^2 := by
  change _ = varianceIntegrand D q + thermalSquare D q + hardMismatch D q
  rw [hardTrace_conditional_split D hρ q, hardTrace_bias_split D q]
  ring

theorem physicalTraceDecompositionV3 (D : Trial) (hρ : 0 < D.ρ) : PhysicalTraceDecompositionOnV3 D := by
  let _ : IsFiniteMeasure (freeMeasure D) := ⟨freeMeasure_univ_lt_top D⟩
  have hτ : oldTime D < 1 := by unfold oldTime; linarith
  let full := vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let positional := vectorCenteredSelfOverlapSecond (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have fullInt : Integrable full (freeMeasure D) :=
    integrable_vectorInterpolationDefect D.positiveSize D.profile.val D.s D.β (oldTime D) D.positiveBeta.ne' hτ
  have positionInt : Integrable positional (freeMeasure D) := by
    apply hardTrace_integrable_of_bound (measurable_vectorCenteredSelfOverlapSecond ..) 1
    intro q
    obtain ⟨h0, h1⟩ := vectorCenteredSelfOverlapSecond_bounds D.positiveSize D.profile.val
      D.β (oldTime D) D.s (oldTimeBound D) q
    exact (Real.norm_of_nonneg h0).trans_le h1
  have thermInt : Integrable (thermalSquare D) (freeMeasure D) := by
    refine (fullInt.sub positionInt).congr (.of_forall fun q => ?_)
    have hs := hardTrace_conditional_split D hρ q
    change full q - positional q = thermalSquare D q
    dsimp only [full, positional]
    rw [hs]
    ring
  have mismatchInt : Integrable (hardMismatch D) (freeMeasure D) := by
    have hmean := (continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D)).measurable
    apply hardTrace_integrable_of_bound ((hmean.sub measurable_subtype_coe).pow_const 2) 1
    intro q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (expectedSelfOverlap D q - (q : ℝ))^2 ≤ 1
    obtain ⟨h0, h1⟩ := hardTrace_expected_bounds D q
    nlinarith [q.property.1, q.property.2]
  have varianceInt : Integrable (varianceIntegrand D) (freeMeasure D) := by
    refine (positionInt.sub mismatchInt).congr (.of_forall fun q => ?_)
    change positional q - hardMismatch D q = varianceIntegrand D q
    dsimp only [positional]
    rw [hardTrace_bias_split D q]
    ring
  refine ⟨varianceInt, thermInt, mismatchInt, (hardTrace_longitudinal_integrable D).add thermInt, ?_⟩
  change (∫ q, full q ∂freeMeasure D) = _
  have h : full = fun q => varianceIntegrand D q + thermalSquare D q + hardMismatch D q := by
    funext q
    exact physicalConditionalReplicaDefect_splitV3 D hρ q
  have hadd := integral_add (varianceInt.add thermInt) mismatchInt
  simp only [Pi.add_apply] at hadd
  rw [h, hadd, integral_add varianceInt thermInt]
  rfl

theorem hardPhysicalTraceDecompositionV3 : HardPhysicalTraceDecompositionV3Statement := by
  intro D K standing
  have hρ : 0 < D.ρ :=
    (pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _) 2).trans_le standing.2.2.2.1.1
  exact physicalTraceDecompositionV3 D hρ

theorem hardPhysicalMomentProducerV3_of_native (budget : HardTrialBudgetStatement)
    (slope : PenalizedSlopeSupportSlopeStatement) (thermal : BandThermalTraceLogSquaredStatement)
    (clock : VarianceMapTransportStatement) : HardPhysicalMomentProducerV3Statement :=
  hardPhysicalMomentProducerV3_of_deps hardPhysicalTraceDecompositionV3 budget slope thermal clock

end SKUpper
