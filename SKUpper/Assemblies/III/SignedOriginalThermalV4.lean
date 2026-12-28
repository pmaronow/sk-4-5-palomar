module
public import SKUpper.Statements.III.NonreservedWidthAdmissionV4
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Assemblies.III.TaylorMomentEstimates
import QuantitativeFollowup.CavityTransferredThermalBudget

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace SKUpper

private def bandMeasure (D : Trial) (i : ℕ) : Measure Level :=
  (freeMeasure D).restrict (cdfBand D i)

private def overlapCube (D : Trial) (q : Level) : ℝ :=
  momentPower D q .overlap 3

def thermalMoment (D : Trial) (q : Level) : ℝ :=
  longitudinal D q + physicalThermalSquare D q

private theorem overlapCube_nonneg (D : Trial) (q : Level) : 0 ≤ overlapCube D q := by
  unfold overlapCube momentPower
  exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem thermalMoment_nonneg (D : Trial) (q : Level) : 0 ≤ thermalMoment D q :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

open QuantitativePaper QuantitativeFollowup in
private theorem thermalMoment_regular (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (thermalMoment D) ∧ Integrable (thermalMoment D) (freeMeasure D) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let μ := D.profile.val
  let τ := oldTime D
  let Q := physicalLaw D
  have : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability μ D.β τ D.s ht.le
  let j := foundationMeanCovariance (n := D.N) μ D.β τ D.s ht.le
  let a := foundationThermalTrace (n := D.N) μ D.β τ D.s ht.le
  have hj (q : Level) : longitudinal D q = j q := by
    let m := vectorSpinPast D.N (q : ℝ).toNNReal
    let X := spinScore D q
    have h := condExp_vectorMeasureOverlapScore (n := D.N) μ D.β τ D.s
      D.positiveBeta.ne' ht q
    change Q[X | m] =ᵐ[Q] fun z => selfOverlap D q z / 2 at h
    have he : (fun z => (X z - selfOverlap D q z/2)^2) =ᵐ[Q]
        (fun z => (X z - Q[X | m] z)^2) := by
      filter_upwards [h] with z hz
      rw [hz]
    calc
      longitudinal D q = ∫ z, (X z - Q[X | m] z)^2 ∂Q := integral_congr_ae he
      _ = ∫ z, condVar m X Q z ∂Q := by
        rw [condVar, integral_condExp (vectorSpinPast_le D.N _)]
        rfl
      _ = j q := integral_congr_ae
        (condVar_vectorMeasureOverlapScore (n := D.N) μ D.β τ D.s D.positiveBeta.ne' ht q)
  have hth (q : Level) : physicalThermalSquare D q = a q + 2 * j q :=
    vectorConditionalReplica_centered_square_thermal D.positiveSize μ D.β τ D.s
      D.positiveBeta.ne' ht q
  obtain ⟨ha, hi⟩ := integrable_foundationThermalTrace_and_meanCovariance (n := D.N)
    μ D.β τ D.s D.positiveBeta.ne' ht (freeMeasure D)
  have he (q : Level) : thermalMoment D q = j q + (a q + 2 * j q) := by
    rw [thermalMoment, hj, hth]
  have hA : Measurable a :=
    (measurable_integral_vectorMeasureSpinCovariance_trace_square (n := D.N) μ D.β τ D.s
      ht.le).div_const _
  have hAJ : Measurable (fun q => a q + j q) := by
    let P := standardSKOffDiagonalModel D.N D.β τ D.positiveBeta.ne' ht
    dsimp only [a, j]
    simp_rw [foundationThermalAndMeanCovariance_eq_offDiagonal μ D.β τ D.s D.positiveBeta.ne' ht]
    exact (measurable_cavitySignedResponseCovarianceTraceMoment P μ D.s).add
      (measurable_cavitySignedResponseCovarianceMoment P μ D.s Finset.univ)
  have hJ : Measurable j := by
    convert hAJ.sub hA using 1
    funext q
    change j q = a q + j q - a q
    ring
  rw [show thermalMoment D = fun q => j q + (a q + 2 * j q) from funext he]
  exact ⟨hJ.add (hA.add (measurable_const.mul hJ)), hi.add (ha.add (hi.const_mul 2))⟩

theorem thermalMoment_measurable (D : Trial) (hρ : 0 < D.ρ) : Measurable (thermalMoment D) :=
  (thermalMoment_regular D hρ).1

theorem thermalMoment_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (thermalMoment D) (freeMeasure D) :=
  (thermalMoment_regular D hρ).2

private theorem one_le_logSize (N : ℕ) : 1 ≤ logSize N := by
  exact le_add_of_nonneg_right
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ 2 + N))

private theorem signedMass_pos (D : Trial) (hρ : 0 < D.ρ) : 0 < signedMass D := by
  unfold signedMass clockMass fieldSpeed
  have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hβ := D.positiveBeta
  positivity

private theorem signedBottom_nonneg (D : Trial) (hρ : 0 < D.ρ) : 0 ≤ signedBottom D := by
  unfold signedBottom bottomWidth bandScale hardStart endpointWidth
  positivity

private theorem savedMarginals {D : Trial} {K : Constants D.β} {tag : TrialClass}
    {i : ℕ} {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    (h : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg) :
    let π := orderedTest (extractIndexedV2 D E Kext)
    π.map Prod.snd ≤ bandMeasure D i ∧ π.map Prod.fst ≤ (2 : ℝ≥0∞) • bandMeasure D i := by
  have hd := h.1
  dsimp only [NonreservedBandDomainV3] at hd
  obtain ⟨_, _, _, _, _, _, ⟨sources, physicalOrigin, cdfOrigin, hE⟩, _, hsnd, hfst, _⟩ := hd
  have hb : E.measure ≤ bandMeasure D i :=
    hE.1.trans (Measure.restrict_mono inter_subset_left le_rfl)
  exact ⟨hsnd.trans hb, hfst.trans (smul_mono_right _ hb)⟩

private theorem weighted_bound {D : Trial} {π : Measure (Level × Level)} {ν : Measure Level}
    (hsnd : π.map Prod.snd ≤ ν) (hfst : π.map Prod.fst ≤ (2 : ℝ≥0∞) • ν)
    (hweight : ∀ᵐ z ∂π, |responseWeight D z| ≤ 2)
    {f : Level → ℝ} (hf : Integrable f ν) (hf_nonneg : ∀ q, 0 ≤ f q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {test : Level × Level → ℝ}
    (hMeas : AEStronglyMeasurable (fun z => responseWeight D z * test z) π)
    (hbound : ∀ᵐ z ∂π, |test z| ≤ a * f z.1 + b * f z.2) :
    |weightedResponseIntegral D π test| ≤ 2 * (2 * a + b) * (∫ q, f q ∂ν) := by
  have hf₂ : Integrable f ((2 : ℝ≥0∞) • ν) := hf.smul_measure (by simp)
  have hp := hf₂.mono_measure hfst
  have hq := hf.mono_measure hsnd
  rw [weightedResponseIntegral]
  have hip : Integrable (fun z => f z.1) π := hp.comp_measurable measurable_fst
  have hiq : Integrable (fun z => f z.2) π := hq.comp_measurable measurable_snd
  have hIp : (∫ z, f z.1 ∂π) ≤ 2 * (∫ q, f q ∂ν) := by
    rw [← integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable]
    simpa [integral_smul_measure] using integral_mono_measure hfst
      (.of_forall hf_nonneg) hf₂
  have hIq : (∫ z, f z.2 ∂π) ≤ ∫ q, f q ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable hq.aestronglyMeasurable]
    exact integral_mono_measure hsnd (.of_forall hf_nonneg) hf
  have hdom := ((hip.const_mul a).add (hiq.const_mul b)).const_mul 2
  have hint : Integrable (fun z => responseWeight D z * test z) π := by
    apply hdom.mono' hMeas
    filter_upwards [hweight, hbound] with z hz hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hz hs (abs_nonneg _) (by norm_num)
  calc
    _ ≤ ∫ z, |responseWeight D z * test z| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z, 2 * (a * f z.1 + b * f z.2) ∂π := by
      apply integral_mono_ae hint.abs ((hip.const_mul a).add (hiq.const_mul b) |>.const_mul 2)
      filter_upwards [hweight, hbound] with z hz hs
      rw [abs_mul]
      exact mul_le_mul hz hs (abs_nonneg _) (by norm_num)
    _ = 2 * (a * (∫ z, f z.1 ∂π) + b * (∫ z, f z.2 ∂π)) := by
      rw [integral_const_mul, integral_add (hip.const_mul a) (hiq.const_mul b)]
      simp only [integral_const_mul]
    _ ≤ 2 * (2 * a + b) * ∫ q, f q ∂ν := by
      have h₁ := mul_le_mul_of_nonneg_left hIp ha
      have h₂ := mul_le_mul_of_nonneg_left hIq hb
      linarith only [h₁, h₂]

private theorem tied_componentClass_ne (D : Trial) (q : Level) {c : Fin 13}
    (hc : c = 1 ∨ c = 2) : componentClassValue D q q c = 0 := by
  have hclass (O Q : TestedOrigin) (a b : OverlapPart) (P : ProtectedPart) :
      componentClass false O Q a b P ≠ some c := by
    rcases hc with rfl | rfl <;>
      cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;>
      simp [componentClass]
  unfold componentClassValue
  split
  next h =>
    simp [componentClassValueWith, ConnectedAppends.integral, withinMoveIntegral,
      rankedSourceEvaluation, hclass]
  next => rfl

private theorem diff_bound {D : Trial} {p q : Level} {c : Fin 13} {a : ℝ}
    {f : Level → ℝ} (hp : |componentClassValue D p q c| ≤ a * (f p + f q))
    (hq : |componentClassValue D q q c| ≤ a * (f q + f q))
    (hne : p ≠ q) (hc11 : c ≠ 11) (hc12 : c ≠ 12) :
    |signedClassIntegrand D c (p,q)| ≤ a * f p + (3 * a) * f q := by
  simp only [signedClassIntegrand, hne, hc11, hc12, ite_false]
  calc
    _ ≤ |componentClassValue D q q c| + |componentClassValue D p q c| := abs_sub _ _
    _ ≤ _ := by linarith only [hp, hq]

def SignedOutsidePartnerCancellationStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
    (Kext Δ Cw Cg : ℝ),
    NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
    ∀ᵐ z ∂orderedTest (extractIndexedV2 D E Kext),
      componentClassValue D z.1 z.2 1 = 0 ∧ componentClassValue D z.1 z.2 2 = 0

def SignedOriginalThermalHistoryBoundsStatement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
    ∃ A : ℝ, 0 < A ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      (∀ c : Fin 13, c = 0 ∨ c = 4 ∨ c = 5 →
        AEStronglyMeasurable (fun z => responseWeight D z * signedClassIntegrand D c z) π) ∧
      AEStronglyMeasurable (fun z => responseWeight D z * componentClassValue D z.2 z.2 4) π ∧
      ∀ᵐ z ∂π, ∀ r ∈ ({z.1, z.2} : Set Level),
        |componentClassValue D r z.2 0| ≤
          (A * min (signedBottom D) (signedBand D i)) *
            (momentPower D r .overlap 3 + momentPower D z.2 .overlap 3) ∧
        |componentClassValue D r z.2 4| ≤
          (A * signedMesh D) * (thermalMoment D r + thermalMoment D z.2) ∧
        |componentClassValue D r z.2 5| ≤
          (A * signedMesh D) * (thermalMoment D r + thermalMoment D z.2)

set_option maxHeartbeats 800000 in
theorem classifyOriginalAndThermalV4_of_history
    (cancel : SignedOutsidePartnerCancellationStatement)
    (localBounds : SignedOriginalThermalHistoryBoundsStatement)
    (thermal : BandThermalTraceStatement) (cube : IntegratedCubeStatement)
    (slope : PenalizedSlopeStatement) : ClassifySignedTermsOriginalAndThermalTermsV4Statement := by
  intro width β Cw Cg hβ hCw hCg
  have hβp : 0 < β := by linarith
  obtain ⟨A, hA, hLocal⟩ := localBounds β Cw Cg hβ hCw hCg
  obtain ⟨CΔ, Ccmp, _, _, hCΔ, hCcmp, _, _, hWidth⟩ := width β hβ
  obtain ⟨Cc, hCc, hCube⟩ := cube β Ccmp hβp hCcmp
  obtain ⟨Ct, hCt, hThermal⟩ := thermal.2 β hβp
  let C := 1 + CΔ + Cc + Ct + 10 * A * Cc * CΔ + 10 * A * Ct
  have hCΔp : 0 < CΔ := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D K tag i E Kext Δ hD hDomain
  dsimp only
  let π := orderedTest (extractIndexedV2 D E Kext)
  let v := signedBand D i
  let M := signedMass D
  let T := signedMesh D
  let L := C * logSize D.N ^ C
  let b := min (signedBottom D) v
  change |signedClassIntegral D 0 π| ≤ L * (b * (1+Δ/v)/M) ∧
    signedClassIntegral D 1 π = 0 ∧ signedClassIntegral D 2 π = 0 ∧
    max |signedClassIntegral D 4 π| |tiedClassFive D π| ≤ L * (T/(M*v)) ∧
    |signedClassIntegral D 5 π| ≤ L * (T/(M*v))
  obtain ⟨hMeas, hTiedMeas, hHistory⟩ := hLocal D K tag i E Kext Δ hD hDomain
  have hCancel := cancel D K tag i E Kext Δ Cw Cg hDomain
  obtain ⟨hsnd, hfst⟩ := savedMarginals hDomain
  have hd := hDomain.1
  dsimp only [NonreservedBandDomainV3] at hd
  obtain ⟨hSection, _, hρ, _, hv, hΔ, _, _, _, _, hGeom, _⟩ := hd
  have hTrial := momentTrial_of_sourceDomain slope ⟨hSection.1, hSection.2.1, hSection⟩
  have hCubeInt : Integrable (overlapCube D) (bandMeasure D i) :=
    (integrable_overlapMoment D hρ 3).restrict
  have hThermalInt : Integrable (thermalMoment D)
      ((freeMeasure D).restrict {q : Level | v ≤ cdf D q}) :=
    (thermalMoment_integrable D hρ).restrict
  have hM : 0 < M := signedMass_pos D hρ
  have hT : 0 ≤ T := by unfold T signedMesh endpointWidth; positivity
  have hb : 0 ≤ b := le_min (signedBottom_nonneg D hρ) hv.le
  have hlog := one_le_logSize D.N
  have hlogpos : 0 < logSize D.N := zero_lt_one.trans_le hlog
  have hpne : ∀ᵐ z ∂π, z.1 ≠ z.2 := hGeom.mono (fun _ hz => hz.2.2.1.ne')
  have hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ 2 :=
    hGeom.mono (fun _ hz => hz.2.2.2.2.2.2.1)
  have hSubset : cdfBand D i ⊆ {q : Level | v ≤ cdf D q} := fun _ hq => hq.2.1
  have hThermalBand : Integrable (thermalMoment D) (bandMeasure D i) :=
    hThermalInt.mono_measure (Measure.restrict_mono hSubset le_rfl)
  have hTh : (∫ q, thermalMoment D q ∂bandMeasure D i) ≤ Ct * logSize D.N ^ Ct / (M * v) :=
    (setIntegral_mono_set hThermalInt (.of_forall (thermalMoment_nonneg D))
      (Filter.Eventually.of_forall hSubset)).trans ((hThermal D hD hTrial).2 v hv)
  let Δ' := comparisonWidth D tag CΔ CΔ
  obtain ⟨_, hWidthLower, hComparison, _, _, hCmp, _⟩ := hWidth D K tag i E Kext Δ Cw Cg hD hDomain
  have hMc : MomentComparison D Ccmp Δ' :=
    ⟨hTrial, hWidthLower, fun q => hComparison.1 q q.property⟩
  let B := CΔ * logSize D.N ^ CΔ
  have hCu : (∫ q, overlapCube D q ∂bandMeasure D i) ≤
      Cc * logSize D.N ^ Cc * (B * (1+Δ/v)) / M :=
    ((hCube D hD Δ' hMc .overlap).1 i).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCmp (by positivity)) hM.le)
  have scaled (d e : ℝ) (hd : 0 ≤ d) (hdC : d ≤ C) (heC : e ≤ C) :
      d * logSize D.N ^ e ≤ L :=
    mul_le_mul hdC (Real.rpow_le_rpow_of_exponent_le hlog heC) (by positivity) hC.le
  have hcc : 0 ≤ 10 * A * Cc * CΔ := by positivity
  have htt : 0 ≤ 10 * A * Ct := by positivity
  have hcScale : (10 * A * Cc * CΔ) * logSize D.N ^ (Cc + CΔ) ≤ L := by
    apply scaled _ _ hcc <;> dsimp [C] <;> linarith
  have htScale : (10 * A * Ct) * logSize D.N ^ Ct ≤ L := by
    apply scaled _ _ htt <;> dsimp [C] <;> linarith
  have econ (c : Fin 13) (hc : c = 0 ∨ c = 4 ∨ c = 5)
      (hc11 : c ≠ 11) (hc12 : c ≠ 12)
      {a : ℝ} (ha : 0 ≤ a) {f : Level → ℝ} (hf : Integrable f (bandMeasure D i))
      (hn : ∀ q, 0 ≤ f q)
      (hs : ∀ᵐ z ∂π, ∀ r ∈ ({z.1, z.2} : Set Level),
        |componentClassValue D r z.2 c| ≤ a * (f r + f z.2)) :
      |signedClassIntegral D c π| ≤ 10 * a * (∫ q, f q ∂bandMeasure D i) := by
    have hdiff : ∀ᵐ z ∂π, |signedClassIntegrand D c z| ≤ a * f z.1 + (3*a) * f z.2 := by
      filter_upwards [hpne, hs] with z hne h
      exact diff_bound (h _ (by simp)) (h _ (by simp)) hne hc11 hc12
    simpa only [signedClassIntegral, show ∀ a : ℝ, 2 * (2 * a + 3 * a) = 10 * a by intro; ring]
      using weighted_bound hsnd hfst hw hf hn ha (by positivity) (hMeas c hc) hdiff
  have hzeros (c : Fin 13) (hc : c = 1 ∨ c = 2)
      (hs : ∀ᵐ z ∂π, componentClassValue D z.1 z.2 c = 0) :
      signedClassIntegral D c π = 0 := by
    have hzero : ∀ᵐ z ∂π, responseWeight D z * signedClassIntegrand D c z = 0 := by
      filter_upwards [hpne, hs] with z hne h
      have hc11 : c ≠ 11 := by rcases hc with rfl | rfl <;> decide
      have hc12 : c ≠ 12 := by rcases hc with rfl | rfl <;> decide
      simp [signedClassIntegrand, hne, hc11, hc12, h, tied_componentClass_ne D z.2 hc]
    exact (integral_congr_ae hzero).trans (by simp)
  have hthFin :
      10 * (A * T) * (∫ q, thermalMoment D q ∂bandMeasure D i) ≤ L * (T/(M*v)) := by
    calc
      _ ≤ 10 * (A * T) * (Ct * logSize D.N ^ Ct / (M*v)) :=
        mul_le_mul_of_nonneg_left hTh (by positivity)
      _ = ((10 * A * Ct) * logSize D.N ^ Ct) * (T/(M*v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htScale (by positivity)
  refine ⟨?_, hzeros 1 (Or.inl rfl) (hCancel.mono (fun _ h => h.1)),
    hzeros 2 (Or.inr rfl) (hCancel.mono (fun _ h => h.2)), max_le ?_ ?_, ?_⟩
  · have h := econ 0 (by simp) (by decide) (by decide) (a := A*b) (by positivity) hCubeInt
      (overlapCube_nonneg D) (hHistory.mono (fun _ h r hr => (h r hr).1))
    calc
      _ ≤ _ := h
      _ ≤ 10 * (A*b) * (Cc * logSize D.N ^ Cc * (B * (1+Δ/v)) / M) :=
        mul_le_mul_of_nonneg_left hCu (by positivity)
      _ = ((10 * A * Cc * CΔ) * logSize D.N ^ (Cc + CΔ)) * (b * (1+Δ/v)/M) := by
        rw [Real.rpow_add hlogpos]
        dsimp [B]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcScale (by positivity)
  · exact (econ 4 (by simp) (by decide) (by decide) (a := A*T) (by positivity) hThermalBand
      (thermalMoment_nonneg D) (hHistory.mono (fun _ h r hr => (h r hr).2.1))).trans hthFin
  · have htied : ∀ᵐ z ∂π, |componentClassValue D z.2 z.2 4| ≤
        0 * thermalMoment D z.1 + (2*(A*T)) * thermalMoment D z.2 := by
      filter_upwards [hHistory] with z h
      have hn := (h z.2 (by simp)).2.1
      linarith only [hn]
    refine (weighted_bound hsnd hfst hw hThermalBand (thermalMoment_nonneg D)
      (by norm_num) (by positivity) hTiedMeas htied).trans ?_
    refine le_trans ?_ hthFin
    have hi : 0 ≤ ∫ q, thermalMoment D q ∂bandMeasure D i := integral_nonneg (thermalMoment_nonneg D)
    apply mul_le_mul_of_nonneg_right _ hi
    nlinarith only [mul_nonneg hA.le hT]
  · exact (econ 5 (by simp) (by decide) (by decide) (a := A*T) (by positivity) hThermalBand
      (thermalMoment_nonneg D) (hHistory.mono (fun _ h r hr => (h r hr).2.2))).trans hthFin

end SKUpper
