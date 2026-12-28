module

public import SKUpper.Geometry.Extraction
public import SKUpper.Statements.III.PortablePremises
public import SKUpper.Statements.II.UnaryPin
public import SKUpper.Definitions.Response
public import SKUpper.Statements.III.PortableLegacyPremises
public import SKUpper.Statements.III.FullInputRecoveryV3Parts

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb

theorem cs_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Ω → ℝ) (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    |∫ y, A y * B y ∂P| ≤ Real.sqrt (∫ y, A y ^ 2 ∂P) * Real.sqrt (∫ y, B y ^ 2 ∂P) := by
  have h1 : |∫ y, A y * B y ∂P| ≤ ∫ y, |A y| * |B y| ∂P := by
    refine (abs_integral_le_integral_abs).trans_eq ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => abs_mul _ _)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hA' : MemLp (fun y => |A y|) (ENNReal.ofReal 2) P := by
    rw [← h2]; simpa [Real.norm_eq_abs] using hA.norm
  have hB' : MemLp (fun y => |B y|) (ENNReal.ofReal 2) P := by
    rw [← h2]; simpa [Real.norm_eq_abs] using hB.norm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun y => abs_nonneg (A y))
    (Filter.Eventually.of_forall fun y => abs_nonneg (B y)) hA' hB'
  have e : ∀ f : Ω → ℝ, (∫ y, |f y| ^ (2:ℝ) ∂P) ^ (1/(2:ℝ)) = Real.sqrt (∫ y, f y ^ 2 ∂P) := by
    intro f
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [sq_abs])
  rw [e A, e B] at hH
  exact h1.trans hH

theorem rn_transfer {L : Type} [MeasurableSpace L] (ν S : Measure L) [IsFiniteMeasure ν]
    (hS : S ≤ ν) (a : L → ℝ) (ha : Measurable a) (G : ℝ) (haB : ∀ q, |a q| ≤ G) :
    MemLp (fun q => (S.rnDeriv ν q).toReal * a q) 2 ν ∧
    ∫ q, ((S.rnDeriv ν q).toReal * a q) ^ 2 ∂ν ≤ G ^ 2 * S.real univ ∧
    (∀ φ : L → ℝ, ∫ q, (S.rnDeriv ν q).toReal * a q * φ q ∂ν = ∫ q, a q * φ q ∂S) ∧
    (∀ᵐ q ∂ν, |(S.rnDeriv ν q).toReal * a q| ≤ G) := by
  have : IsFiniteMeasure S := isFiniteMeasure_of_le ν hS
  have hac : S ≪ ν := Measure.absolutelyContinuous_of_le hS
  have hle := Measure.rnDeriv_le_one_of_le hS
  have hh : ∀ᵐ q ∂ν, 0 ≤ (S.rnDeriv ν q).toReal ∧ (S.rnDeriv ν q).toReal ≤ 1 := by
    filter_upwards [hle] with q hq
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hq
  have hm : Measurable fun q => (S.rnDeriv ν q).toReal * a q :=
    (Measure.measurable_rnDeriv S ν).ennreal_toReal.mul ha
  have hbd : ∀ᵐ q ∂ν, (S.rnDeriv ν q).toReal * |a q| ≤ G := by
    filter_upwards [hh] with q hq
    exact (mul_le_mul hq.2 (haB q) (abs_nonneg _) zero_le_one).trans_eq (one_mul G)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine MemLp.of_bound hm.aestronglyMeasurable G ?_
    filter_upwards [hh, hbd] with q hq hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.1]
    exact hb
  · have hint : Integrable (fun q => (S.rnDeriv ν q).toReal * G ^ 2) ν :=
      Measure.integrable_toReal_rnDeriv.mul_const _
    have hint2 : Integrable (fun q => ((S.rnDeriv ν q).toReal * a q) ^ 2) ν := by
      refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (G ^ 2) ?_
      filter_upwards [hh, hbd] with q hq hb
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg hq.1]
      exact pow_le_pow_left₀ (mul_nonneg hq.1 (abs_nonneg _)) hb 2
    calc ∫ q, ((S.rnDeriv ν q).toReal * a q) ^ 2 ∂ν
        ≤ ∫ q, (S.rnDeriv ν q).toReal * G ^ 2 ∂ν := by
          refine integral_mono_ae hint2 hint ?_
          filter_upwards [hh] with q hq
          have ha2 : a q ^ 2 ≤ G ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (haB q) 2
          have hr2 : (S.rnDeriv ν q).toReal ^ 2 ≤ (S.rnDeriv ν q).toReal := by
            nlinarith [hq.1, hq.2]
          calc ((S.rnDeriv ν q).toReal * a q) ^ 2
              = (S.rnDeriv ν q).toReal ^ 2 * a q ^ 2 := by ring
            _ ≤ (S.rnDeriv ν q).toReal * G ^ 2 :=
                mul_le_mul hr2 ha2 (sq_nonneg _) hq.1
      _ = G ^ 2 * S.real univ := by
          rw [integral_mul_const, Measure.integral_toReal_rnDeriv hac, mul_comm]
  · intro φ
    rw [← integral_rnDeriv_smul hac]
    congr 1
    funext q
    simp [smul_eq_mul, mul_assoc]
  · filter_upwards [hh, hbd] with q hq hb
    rw [abs_mul, abs_of_nonneg hq.1]
    exact hb

theorem core {L Ω : Type} [MeasurableSpace L] [MeasurableSpace Ω]
    (ν S1 S0 : Measure L) [IsFiniteMeasure ν] (h1 : S1 ≤ ν) (h0 : S0 ≤ ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : L → Ω → ℝ) (hUm : Measurable (Function.uncurry U))
    (hVm : Measurable (Function.uncurry V))
    (BU BV : ℝ) (hBU : 0 ≤ BU) (hUb : ∀ q y, |U q y| ≤ BU) (hVb : ∀ q y, |V q y| ≤ BV)
    (a b : L → ℝ) (ha : Measurable a) (hb : Measurable b) (Ga Gb : ℝ) (hGa : 0 ≤ Ga)
    (hGb : 0 ≤ Gb) (haB : ∀ q, |a q| ≤ Ga) (hbB : ∀ q, |b q| ≤ Gb) (s : ℝ) (hs : 0 ≤ s)
    (hU : ∀ f : L → ℝ, MemLp f 2 ν →
      Real.sqrt (∫ y, (∫ q, f q * U q y ∂ν) ^ 2 ∂P) ≤ s * Real.sqrt (∫ q, (f q) ^ 2 ∂ν))
    (hV : ∀ f : L → ℝ, MemLp f 2 ν →
      Real.sqrt (∫ y, (∫ q, f q * V q y ∂ν) ^ 2 ∂P) ≤ s * Real.sqrt (∫ q, (f q) ^ 2 ∂ν)) :
    Integrable (fun z : L × L => b z.2 * (a z.1 * ∫ y, U z.1 y * V z.2 y ∂P)) (S1.prod S0) ∧
    |∫ z, b z.2 * (a z.1 * ∫ y, U z.1 y * V z.2 y ∂P) ∂(S1.prod S0)| ≤
      (s * Real.sqrt (Ga ^ 2 * S1.real univ)) * (s * Real.sqrt (Gb ^ 2 * S0.real univ)) := by
  have : IsFiniteMeasure S1 := isFiniteMeasure_of_le ν h1
  have : IsFiniteMeasure S0 := isFiniteMeasure_of_le ν h0
  have hU' : Measurable (fun x : (L × L) × Ω => U x.1.1 x.2) :=
    hUm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hV' : Measurable (fun x : (L × L) × Ω => V x.1.2 x.2) :=
    hVm.comp (measurable_fst.snd.prodMk measurable_snd)
  have hF2 : Measurable (fun x : (L × L) × Ω => U x.1.1 x.2 * V x.1.2 x.2) := hU'.mul hV'
  have hWm : Measurable (fun z : L × L => ∫ y, U z.1 y * V z.2 y ∂P) :=
    (hF2.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hWb : ∀ p q, |∫ y, U p y * V q y ∂P| ≤ BU * BV := by
    intro p q
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => U p y * V q y)
      (C := BU * BV) (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hUb p y) (hVb q y) (abs_nonneg _) ((abs_nonneg _).trans (hUb p y)))
    simpa [Real.norm_eq_abs] using this
  have hGm : Measurable (fun z : L × L => b z.2 * (a z.1 * ∫ y, U z.1 y * V z.2 y ∂P)) :=
    (hb.comp measurable_snd).mul ((ha.comp measurable_fst).mul hWm)
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound hGm.aestronglyMeasurable (Gb * (Ga * (BU * BV)))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hbB _) (mul_le_mul (haB _) (hWb _ _) (abs_nonneg _) hGa)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hGb

  let H : L × L → Ω → ℝ := fun z y => (a z.1 * U z.1 y) * (b z.2 * V z.2 y)
  have hHm : Measurable (Function.uncurry H) :=
    ((ha.comp measurable_fst.fst).mul hU').mul ((hb.comp measurable_fst.snd).mul hV')
  have hHint : Integrable (Function.uncurry H) ((S1.prod S0).prod P) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable ((Ga * BU) * (Gb * BV))
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖(a x.1.1 * U x.1.1 x.2) * (b x.1.2 * V x.1.2 x.2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (haB _) (hUb _ _) (abs_nonneg _) hGa)
      (mul_le_mul (hbB _) (hVb _ _) (abs_nonneg _) hGb)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hGa hBU)
  have hGH : ∀ z : L × L, b z.2 * (a z.1 * ∫ y, U z.1 y * V z.2 y ∂P) = ∫ y, H z y ∂P := by
    intro z
    have : ∫ y, H z y ∂P = ∫ y, (b z.2 * a z.1) * (U z.1 y * V z.2 y) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [H]; ring)
    rw [this, integral_const_mul]
    ring
  obtain ⟨hf1mem, hf1sq, hf1eq, hf1b⟩ := rn_transfer ν S1 h1 a ha Ga haB
  obtain ⟨hf2mem, hf2sq, hf2eq, hf2b⟩ := rn_transfer ν S0 h0 b hb Gb hbB
  set f1 : L → ℝ := fun q => (S1.rnDeriv ν q).toReal * a q with hf1
  set f2 : L → ℝ := fun q => (S0.rnDeriv ν q).toReal * b q with hf2
  have hf1m : Measurable f1 := (Measure.measurable_rnDeriv S1 ν).ennreal_toReal.mul ha
  have hf2m : Measurable f2 := (Measure.measurable_rnDeriv S0 ν).ennreal_toReal.mul hb
  let A : Ω → ℝ := fun y => ∫ q, f1 q * U q y ∂ν
  let B : Ω → ℝ := fun y => ∫ q, f2 q * V q y ∂ν
  have hint : ∫ z, b z.2 * (a z.1 * ∫ y, U z.1 y * V z.2 y ∂P) ∂(S1.prod S0) =
      ∫ y, A y * B y ∂P := by
    simp_rw [hGH]
    rw [integral_integral_swap hHint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change ∫ z, (a z.1 * U z.1 y) * (b z.2 * V z.2 y) ∂(S1.prod S0) = A y * B y
    rw [integral_prod_mul (fun q => a q * U q y) (fun q => b q * V q y)]
    simp only [A, B, hf1, hf2]
    rw [hf1eq (fun q => U q y), hf2eq (fun q => V q y)]
  have hAm : Measurable A :=
    (StronglyMeasurable.integral_prod_left (μ := ν) (f := fun q y => f1 q * U q y)
      ((hf1m.comp measurable_fst).mul hUm).stronglyMeasurable).measurable
  have hBm : Measurable B :=
    (StronglyMeasurable.integral_prod_left (μ := ν) (f := fun q y => f2 q * V q y)
      ((hf2m.comp measurable_fst).mul hVm).stronglyMeasurable).measurable
  have hAL : MemLp A 2 P := by
    refine MemLp.of_bound hAm.aestronglyMeasurable (Ga * BU * ν.real univ)
      (Filter.Eventually.of_forall fun y => ?_)
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hf1b] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hq (hUb q y) (abs_nonneg _) hGa
  have hBL : MemLp B 2 P := by
    refine MemLp.of_bound hBm.aestronglyMeasurable (Gb * BV * ν.real univ)
      (Filter.Eventually.of_forall fun y => ?_)
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hf2b] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hq (hVb q y) (abs_nonneg _) hGb
  rw [hint]
  refine (cs_bound P A B hAL hBL).trans ?_
  have hA := (hU f1 hf1mem).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf1sq) hs)
  have hB := (hV f2 hf2mem).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf2sq) hs)
  exact mul_le_mul hA hB (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hA)

theorem physicalLaw_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) _ _ _ _ _

theorem eso_bounds (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _

theorem eso_measurable (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) _ _ _ _ _).measurable

theorem centeredSelf_measurable (D : Trial) :
    Measurable (Function.uncurry (centeredSelf D)) := by
  have h1 := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun p : Level × Sample D => ((p.1 : Level) : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have h2 := (h1.add hq).sub ((eso_measurable D).comp measurable_fst)
  convert h2 using 1
  funext p
  simp [Function.uncurry, centeredSelf, selfOverlap,
    QuantitativeFollowup.vectorCenteredSelfOverlap]

theorem centeredSelf_bound (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have h1 := QuantitativeFollowup.vectorSelfOverlap_bounds (n := D.N) D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have h2 := eso_bounds D q
  change |selfOverlap D q z - expectedSelfOverlap D q| ≤ 1
  rw [abs_le]
  constructor <;> simp only [selfOverlap] <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem jointSpinWeight_bounds (D : Trial) (q : Level) (z : Sample D) (σ) :
    0 ≤ jointSpinWeight D q z σ ∧ jointSpinWeight D q z σ ≤ 1 := by
  unfold jointSpinWeight restartSpinWeight
  refine ⟨measureReal_nonneg, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem clip_abs_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem endpointWidth_nonneg (N : ℕ) : 0 ≤ endpointWidth N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem pairClip_measurable (D : Trial) (hjs : JointSpinVersionStatement) (hρ : 0 < D.ρ) :
    Measurable (Function.uncurry (pairClip D)) := by
  have hw := (hjs D hρ).1
  have hc : Continuous (clip (endpointWidth D.N)) :=
    continuous_const.max (continuous_const.min continuous_id)
  unfold pairClip
  refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
  exact ((hw σ).mul (hw τ)).mul
    (hc.measurable.comp (measurable_const.sub ((eso_measurable D).comp measurable_fst)))

theorem pairClip_bound (D : Trial) (q : Level) (z : Sample D) :
    |pairClip D q z| ≤ (Fintype.card (QuantitativePaper.Configuration D.N) : ℝ) ^ 2 *
      endpointWidth D.N := by
  unfold pairClip
  have hT := endpointWidth_nonneg D.N
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ τ : QuantitativePaper.Configuration D.N,
      |jointSpinWeight D q z σ * jointSpinWeight D q z τ *
        clip (endpointWidth D.N) (QuantitativePaper.overlap D.N σ τ - expectedSelfOverlap D q)|
        ≤ endpointWidth D.N := by
    intro σ τ
    have h1 := jointSpinWeight_bounds D q z σ
    have h2 := jointSpinWeight_bounds D q z τ
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
    calc jointSpinWeight D q z σ * jointSpinWeight D q z τ * |clip _ _|
        ≤ 1 * 1 * endpointWidth D.N := by
          apply mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) (clip_abs_le hT _)
            (abs_nonneg _) (by norm_num)
      _ = endpointWidth D.N := by ring
  calc _ ≤ ∑ σ : QuantitativePaper.Configuration D.N,
        ∑ τ : QuantitativePaper.Configuration D.N, endpointWidth D.N :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hterm σ τ
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem projectedClip_measurable (D : Trial) (hjs : JointSpinVersionStatement) (hρ : 0 < D.ρ) :
    Measurable (Function.uncurry (projectedClip D)) := by
  have hp := pairClip_measurable D hjs hρ
  have := physicalLaw_prob D
  have hm : Measurable (clipMean D) :=
    (hp.stronglyMeasurable.integral_prod_right' (ν := physicalLaw D)).measurable
  exact hp.sub (hm.comp measurable_fst)

theorem projectedClip_bound (D : Trial) (q : Level) (z : Sample D) :
    |projectedClip D q z| ≤ 2 * ((Fintype.card (QuantitativePaper.Configuration D.N) : ℝ) ^ 2 *
      endpointWidth D.N) := by
  have := physicalLaw_prob D
  have h1 := pairClip_bound D q z
  have h2 : |clipMean D q| ≤ (Fintype.card (QuantitativePaper.Configuration D.N) : ℝ) ^ 2 *
      endpointWidth D.N := by
    have := norm_integral_le_of_norm_le_const (μ := physicalLaw D) (f := pairClip D q)
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact pairClip_bound D q z)
    simpa [clipMean, Real.norm_eq_abs] using this
  unfold projectedClip
  calc |pairClip D q z - clipMean D q| ≤ |pairClip D q z| + |clipMean D q| := abs_sub _ _
    _ ≤ _ := by linarith

theorem gap_bounds {D : Trial} {g : ℕ} {q : Level} (hρ : 0 < D.ρ) (hq : q ∈ gapDyadV2 D g) :
    ((2 : ℝ) ^ (g + 1))⁻¹ ≤ multiplierGap D q ∧ multiplierGap D q ≤ ((2 : ℝ) ^ g)⁻¹ := by
  refine ⟨?_, hq.2.1⟩
  have hp := hq.2.2
  split at hp
  next h =>
    have hb := gapDepthV2_lower hρ
    rw [← h] at hb
    exact hb.trans hp
  next => exact hp.le

theorem dyadic_slice (rank : III.Portable.RankWindowLawStatement) (η : Measure Level)
    (hfin : η univ < ⊤) (j : ℕ) (hj : 1 ≤ j) :
    dyadicSlice η j ≤ η ∧ (dyadicSlice η j).real univ = sliceMass (η.real univ) j := by
  set b0 := η.real univ with hb0
  have hb0n : 0 ≤ b0 := measureReal_nonneg
  have hpow : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hsm : 0 ≤ sliceMass b0 j := div_nonneg hb0n (by positivity)
  have hsm2 : 2 * sliceMass b0 j ≤ b0 := by
    unfold sliceMass
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h := rank η hfin (b0 - 2 * sliceMass b0 j) (b0 - sliceMass b0 j) (by linarith)
    (by linarith) (by linarith)
  refine ⟨h.2.1, ?_⟩
  change (SKPortable.rankSlice η (b0 - 2 * sliceMass b0 j) (b0 - sliceMass b0 j)).real univ = _
  rw [measureReal_def, h.1, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem rect_bound (D : Trial) (hρ : 0 < D.ρ) (hgm : Measurable (multiplierGap D))
    (hjs : JointSpinVersionStatement) (rank : III.Portable.RankWindowLawStatement)
    (ν : Measure Level) [IsFiniteMeasure ν] (s : ℝ) (hs : 0 ≤ s)
    (hpinU : ∀ f : Level → ℝ, MemLp f 2 ν →
      Real.sqrt (∫ z, (∫ q, f q * centeredSelf D q z ∂ν) ^ 2 ∂physicalLaw D) ≤
        s * Real.sqrt (∫ q, (f q) ^ 2 ∂ν))
    (hpinV : ∀ f : Level → ℝ, MemLp f 2 ν →
      Real.sqrt (∫ z, (∫ q, f q * projectedClip D q z ∂ν) ^ 2 ∂physicalLaw D) ≤
        s * Real.sqrt (∫ q, (f q) ^ 2 ∂ν))
    (η : Measure Level) (hη : η ≤ ν) (hfin : η univ < ⊤) (hpos : 0 < η.real univ)
    (gb : ℕ) (hbin : ∀ᵐ q ∂η, q ∈ gapDyadV2 D gb) (j : ℕ) (hj : 1 ≤ j) :
    Integrable (orderedRecoveryTrace D) (rectangleLaw η j) ∧
    |∫ z, orderedRecoveryTrace D z ∂rectangleLaw η j| ≤ s ^ 2 * (2 * D.ρ) * Real.sqrt 2 := by
  have := physicalLaw_prob D
  set b0 := η.real univ with hb0
  obtain ⟨h1le, h1m⟩ := dyadic_slice rank η hfin (j+1) (by omega)
  obtain ⟨h0le, h0m⟩ := dyadic_slice rank η hfin j hj
  set S1 := dyadicSlice η (j+1) with hS1
  set S0 := dyadicSlice η j with hS0
  set bin := gapDyadV2 D gb with hbinDef
  have : IsFiniteMeasure S1 := isFiniteMeasure_of_le ν (h1le.trans hη)
  have : IsFiniteMeasure S0 := isFiniteMeasure_of_le ν (h0le.trans hη)
  have hbinm : MeasurableSet bin := measurableSet_gapDyadV2 hgm gb
  let a : Level → ℝ := bin.indicator (multiplierGap D)
  let b : Level → ℝ := bin.indicator (fun q => D.ρ / multiplierGap D q)
  have ha : Measurable a := hgm.indicator hbinm
  have hb : Measurable b := (measurable_const.div hgm).indicator hbinm
  have hGa : 0 ≤ ((2:ℝ)^gb)⁻¹ := by positivity
  have hGb : 0 ≤ D.ρ * 2^(gb+1) := by positivity
  have haB : ∀ q, |a q| ≤ ((2:ℝ)^gb)⁻¹ := by
    intro q
    by_cases hq : q ∈ bin
    · have hgb := gap_bounds hρ hq
      have hp : 0 < multiplierGap D q := lt_of_lt_of_le (by positivity) hgb.1
      simp only [a, Set.indicator_of_mem hq, abs_of_pos hp]
      exact hgb.2
    · simp only [a, Set.indicator_of_notMem hq, abs_zero]
      exact hGa
  have hbB : ∀ q, |b q| ≤ D.ρ * 2^(gb+1) := by
    intro q
    by_cases hq : q ∈ bin
    · have hgb := gap_bounds hρ hq
      have hp : 0 < multiplierGap D q := lt_of_lt_of_le (by positivity) hgb.1
      simp only [b, Set.indicator_of_mem hq, abs_of_pos (div_pos hρ hp)]
      rw [div_le_iff₀ hp]
      have h1 : 1 ≤ 2^(gb+1) * multiplierGap D q := by
        have := mul_le_mul_of_nonneg_left hgb.1 (by positivity : (0:ℝ) ≤ 2^(gb+1))
        rwa [mul_inv_cancel₀ (by positivity)] at this
      nlinarith
    · simp only [b, Set.indicator_of_notMem hq, abs_zero]
      exact hGb
  obtain ⟨hint, hbd⟩ := core ν S1 S0 (h1le.trans hη) (h0le.trans hη) (physicalLaw D)
    (centeredSelf D) (projectedClip D) (centeredSelf_measurable D)
    (projectedClip_measurable D hjs hρ) 1 _ zero_le_one (centeredSelf_bound D)
    (projectedClip_bound D) a b ha hb _ _ hGa hGb haB hbB s hs hpinU hpinV
  have hz1 : ∀ᵐ z ∂S1.prod S0, z.1 ∈ bin :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mono h1le hbin)
  have hz2 : ∀ᵐ z ∂S1.prod S0, z.2 ∈ bin :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mono h0le hbin)
  have hae : orderedRecoveryTrace D =ᵐ[S1.prod S0] fun z => b z.2 * (a z.1 *
      ∫ y, centeredSelf D z.1 y * projectedClip D z.2 y ∂physicalLaw D) := by
    filter_upwards [hz1, hz2] with z h1 h2
    simp only [a, b, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    rfl
  set m1 := sliceMass b0 (j+1) with hm1def
  have hm1 : 0 < m1 := div_pos hpos (by positivity)
  have hrect : rectangleLaw η j = (ENNReal.ofReal m1)⁻¹ • S1.prod S0 := rfl
  have hc : (ENNReal.ofReal m1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm1).ne'
  rw [hrect]
  refine ⟨(hint.smul_measure hc).congr (Measure.smul_absolutelyContinuous.ae_le hae.symm), ?_⟩
  rw [integral_smul_measure, integral_congr_ae hae, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hm1.le, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hm1)]
  refine (mul_le_mul_of_nonneg_left hbd (inv_pos.2 hm1).le).trans (le_of_eq ?_)
  have hm0 : sliceMass b0 j = 2 * m1 := by
    simp only [hm1def, sliceMass, pow_succ]
    field_simp
  rw [h1m, h0m, hm0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hGa, Real.sqrt_sq hGb, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hsq : Real.sqrt m1 * Real.sqrt m1 = m1 := Real.mul_self_sqrt hm1.le
  have hGG : ((2:ℝ)^gb)⁻¹ * (D.ρ * 2^(gb+1)) = 2 * D.ρ := by
    rw [pow_succ]
    field_simp
  calc m1⁻¹ * (s * (((2:ℝ)^gb)⁻¹ * Real.sqrt m1) *
        (s * (D.ρ * 2^(gb+1) * (Real.sqrt 2 * Real.sqrt m1))))
      = m1⁻¹ * (Real.sqrt m1 * Real.sqrt m1) * s ^ 2 *
          (((2:ℝ)^gb)⁻¹ * (D.ρ * 2^(gb+1))) * Real.sqrt 2 := by ring
    _ = s ^ 2 * (2 * D.ρ) * Real.sqrt 2 := by
      rw [hsq, hGG, inv_mul_cancel₀ hm1.ne']
      ring

theorem list_sum_bound {α : Type} [MeasurableSpace α] (f : α → ℝ) (B : ℝ)
    (l : List (Measure α)) (h : ∀ μ ∈ l, Integrable f μ ∧ |∫ x, f x ∂μ| ≤ B) :
    Integrable f l.sum ∧ |∫ x, f x ∂l.sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons μ l ih =>
    have hμ := h μ (by simp)
    have hl := ih (fun ν hν => h ν (by simp [hν]))
    simp only [List.sum_cons, List.length_cons]
    refine ⟨hμ.1.add_measure hl.1, ?_⟩
    rw [integral_add_measure hμ.1 hl.1]
    push_cast
    calc _ ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂l.sum| := abs_add_le _ _
      _ ≤ B + l.length * B := add_le_add hμ.2 hl.2
      _ = _ := by ring

theorem log_two_half : (1:ℝ) / 2 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem log_le_logSize (N : ℕ) : 0 ≤ Real.log (2 + (N:ℝ)) ∧ Real.log (2 + (N:ℝ)) ≤ logSize N := by
  refine ⟨Real.log_nonneg (by have : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith), ?_⟩
  unfold logSize
  linarith

theorem logb_two_le (x : ℝ) (hx : 0 ≤ Real.log x) : Real.logb 2 x ≤ 2 * Real.log x := by
  unfold Real.logb
  have h2 := log_two_half
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem hardStart_ge (N : ℕ) (hN : 1 ≤ N) : (N:ℝ)⁻¹ ≤ hardStart N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold hardStart endpointWidth
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)

theorem gapDepth_le (D : Trial) (hρ : 0 < D.ρ) (hρN : (D.N:ℝ)⁻¹ ≤ D.ρ) :
    (gapDepthV2 D : ℝ) ≤ 4 * logSize D.N := by
  have hNpos : (0:ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hρ1 : D.ρ ≤ 1 := D.timeRange.2
  have hx2 : 2 ≤ 2 / D.ρ := by rw [le_div_iff₀ hρ]; linarith
  have hlx : 0 ≤ Real.log (2 / D.ρ) := Real.log_nonneg (by linarith)
  have hx : 0 ≤ Real.logb 2 (2 / D.ρ) := by
    unfold Real.logb; exact div_nonneg hlx (Real.log_nonneg (by norm_num))
  have hc := Nat.ceil_lt_add_one hx
  have hb := logb_two_le _ hlx
  have hle : 2 / D.ρ ≤ 2 * (2 + D.N) := by
    rw [div_le_iff₀ hρ]
    have : 1 ≤ D.ρ * D.N := by
      have := mul_le_mul_of_nonneg_right hρN hNpos.le
      rwa [inv_mul_cancel₀ hNpos.ne'] at this
    nlinarith
  have hl : Real.log (2 / D.ρ) ≤ Real.log 2 + Real.log (2 + D.N) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) hle
  have h2 := Real.log_two_lt_d9
  have hL := log_le_logSize D.N
  have hLdef : logSize D.N = 1 + Real.log (2 + D.N) := rfl
  unfold gapDepthV2
  linarith

theorem exteriorDepth_le (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp : 0 < p) :
    (exteriorDepth N p : ℝ) ≤ (2 * p + 1) * logSize N := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN'
  have hx : 0 ≤ p * Real.logb 2 N := mul_nonneg hp.le (by
    unfold Real.logb; exact div_nonneg hlN (Real.log_nonneg (by norm_num)))
  have hc := Nat.ceil_lt_add_one hx
  have hb := logb_two_le _ hlN
  have hl : Real.log N ≤ Real.log (2 + N) := Real.log_le_log (by linarith) (by linarith)
  have hL := log_le_logSize N
  have hL1 : 1 ≤ logSize N := by unfold logSize; linarith [hL.1]
  unfold exteriorDepth
  have : p * Real.logb 2 N ≤ 2 * p * logSize N := by nlinarith
  nlinarith

theorem main : SKUpper.ExtractionGeometryStatementV2 →
    SKUpper.III.Portable.RectangleMassMarginalsStatement →
    SKUpper.III.Portable.RankWindowLawStatement → SKUpper.UnaryPinStatement →
    SKUpper.JointSpinVersionStatement → SKUpper.III.Portable.WeightedRectangleFactorStatement →
    SKUpper.III.Portable.CommonPreimageDiagonalIntegralStatement →
    SKUpper.FullInputRecoveryOrderedPairTraceV3Statement := by
  intro _ _ rank pin hjs _ _ β A precision hβ hA hprec
  obtain ⟨C, k, hC, hk, hpin⟩ := pin β hβ
  refine ⟨16 * (2 * precision + 1) * C ^ 2, k + k + 2, by positivity, by linarith, ?_⟩
  intro D K tag E i hDβ hdom
  obtain ⟨htag, hSF, hMT, -, -, hgm, -, -, -, sources, po, co, hE⟩ := hdom
  intro X π M v
  have hN : 2 ≤ D.N := hSF.2.1
  have hρ : 0 < D.ρ := hMT.2.2.1
  have hβD : 0 < D.β := D.positiveBeta
  have hhard : hardStart D.N ≤ D.ρ := by
    rcases htag with rfl | rfl
    · exact hSF.2.2.2.1.1
    · exact (hSF.2.2.1.2.2.2.1).le.trans hSF.2.2.2.1.1
  have hρN : (D.N:ℝ)⁻¹ ≤ D.ρ := (hardStart_ge D.N (by omega)).trans hhard
  obtain ⟨-, -, -, hpinB⟩ := hpin D K tag hDβ hN hSF
  clear hpin
  have : IsFiniteMeasure (freeMeasure D) := ⟨freeMeasure_univ_lt_top D⟩
  set ν := (freeMeasure D).restrict (cdfBand D i) with hν
  set L := logSize D.N with hLdef
  set s := pinScale D v C k with hsdef
  have hL1 : 1 ≤ L := by
    have := (log_le_logSize D.N).1
    simp only [hLdef, logSize]
    linarith
  have hLpos : 0 < L := by linarith
  have hNpos : (0:ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hMpos : 0 < M := by
    show 0 < clockMass D.N D.β D.ρ
    unfold clockMass fieldSpeed
    positivity
  have hvpos : 0 < v := by
    show 0 < bandValue D.s i
    unfold bandValue
    have := D.floorRange.1
    positivity
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hLpos.le k))
    (Real.sqrt_nonneg _)
  have hs2 : s ^ 2 = C ^ 2 * L ^ (k + k) / (M * v) := by
    show (C * L ^ k / Real.sqrt (M * v)) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.rpow_add hLpos]
    ring
  have hU : ∀ f : Level → ℝ, MemLp f 2 ν →
      Real.sqrt (∫ z, (∫ q, f q * centeredSelf D q z ∂ν) ^ 2 ∂physicalLaw D) ≤
        s * Real.sqrt (∫ q, (f q) ^ 2 ∂ν) := fun f hf => (hpinB i f hf).1
  have hV : ∀ f : Level → ℝ, MemLp f 2 ν →
      Real.sqrt (∫ z, (∫ q, f q * projectedClip D q z ∂ν) ^ 2 ∂physicalLaw D) ≤
        s * Real.sqrt (∫ q, (f q) ^ 2 ∂ν) := fun f hf => (hpinB i f hf).2.1
  set K1 : ℝ := 2 * C ^ 2 with hK1
  set Cs : ℝ := 16 * (2 * precision + 1) * C ^ 2 with hCs
  set Q : ℝ := D.ρ * L ^ (k + k) / (M * v) with hQdef
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg hρ.le (Real.rpow_nonneg hLpos.le _))
    (by positivity)
  have hper_eq : s ^ 2 * (2 * D.ρ) * Real.sqrt 2 = Q * (K1 * Real.sqrt 2) := by
    rw [hs2]
    ring
  have hrect : ∀ R ∈ X.pieces,
      Integrable (orderedRecoveryTrace D) (rectangleLaw R.piece R.rankIndex) ∧
      |∫ z, orderedRecoveryTrace D z ∂rectangleLaw R.piece R.rankIndex| ≤
        Q * (K1 * Real.sqrt 2) := by
    intro R hR
    cases ho : E.overlay with
    | none => simp [X, extractIndexedV2, ho, emptyIndexedTest] at hR
    | some O =>
      obtain ⟨-, -, -, -, hpiece⟩ := (extractIndexedV2_mem_iff ho).1 hR
      have hη : R.piece ≤ ν := by
        rw [hpiece]
        exact Measure.restrict_le_self.trans
          (hE.1.trans (Measure.restrict_mono_set _ inter_subset_left))
      have hbin : ∀ᵐ q ∂(R.piece), q ∈ gapDyadV2 D R.gapBin := by
        rw [hpiece]
        have hle : extractionPieceV2 D E O R.core R.part R.gapBin ≤
            E.measure.restrict (gapDyadV2 D R.gapBin) :=
          Measure.restrict_mono_set _ (fun q hq => hq.2)
        exact (ae_mono hle) (ae_restrict_mem (measurableSet_gapDyadV2 hgm _))
      have hfin : R.piece univ < ⊤ :=
        (Measure.le_iff'.1 hη univ).trans_lt (measure_lt_top ν univ)
      have h := rect_bound D hρ hgm hjs rank ν s hs hU hV R.piece hη hfin R.piecePositive
        R.gapBin hbin R.rankIndex R.positiveIndex
      rw [hper_eq] at h
      exact h
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    · exact Real.sqrt_le_sqrt (by norm_num)
  have hsqn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hK1Cs : K1 ≤ Cs := by
    simp only [hK1, hCs]
    nlinarith [sq_nonneg C]
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  refine ⟨fun R hR => ⟨(hrect R hR).1, (hrect R hR).2.trans ?_⟩, ?_⟩
  · have e : D.ρ * Cs * L ^ (k + k + 2) * Real.sqrt 2 / (M * v) =
        Q * (Cs * L ^ 2 * Real.sqrt 2) := by
      rw [Real.rpow_add hLpos, Real.rpow_two]
      simp only [hQdef]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hQ
    have : K1 ≤ Cs * L ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hsqn
  · obtain ⟨hπint, hπb⟩ := list_sum_bound (orderedRecoveryTrace D) (Q * (K1 * Real.sqrt 2))
      (X.pieces.map fun R => rectangleLaw R.piece R.rankIndex) (by
        simp only [List.mem_map]
        rintro μ ⟨R, hR, rfl⟩
        exact hrect R hR)
    refine ⟨hπint, hπb.trans ?_⟩
    rw [List.length_map]
    have e : D.ρ * Cs * L ^ (k + k + 2) * (1 + (recoveryCellCount X : ℝ)) / (M * v) =
        Q * (Cs * L ^ 2 * (1 + (recoveryCellCount X : ℝ))) := by
      rw [Real.rpow_add hLpos, Real.rpow_two]
      simp only [hQdef]
      ring
    rw [e]
    have hcount : (X.pieces.length : ℝ) * K1 * Real.sqrt 2 ≤
        Cs * L ^ 2 * (1 + (recoveryCellCount X : ℝ)) := by
      have hcnt0 : (0:ℝ) ≤ recoveryCellCount X := Nat.cast_nonneg _
      have hCs0 : 0 ≤ Cs := by positivity
      cases ho : E.overlay with
      | none =>
        have : X.pieces = [] := by simp [X, extractIndexedV2, ho, emptyIndexedTest]
        rw [this]
        simp only [List.length_nil, Nat.cast_zero, zero_mul]
        positivity
      | some O =>
        have hn := extraction_rectangle_count (K := precision) hE ho
        have hparts : (O.parts.length : ℝ) ≤ recoveryCellCount X := by
          have : recoveryCellCount X = overlayCount O := by
            simp [recoveryCellCount, X, extractIndexedV2, ho]
          rw [this, overlayCount]
          push_cast
          linarith [(Nat.cast_nonneg O.counted.card : (0:ℝ) ≤ _)]
        have hgd := gapDepth_le D hρ hρN
        have hed := exteriorDepth_le D.N (by omega) precision hprec
        have hn' : (X.pieces.length : ℝ) ≤
            (recoveryCellCount X : ℝ) * (4 * L) * ((2 * precision + 1) * L) := by
          calc (X.pieces.length : ℝ)
              ≤ (O.parts.length : ℝ) * (gapDepthV2 D : ℝ) * (exteriorDepth D.N precision : ℝ) := by
                exact_mod_cast hn
            _ ≤ _ := mul_le_mul (mul_le_mul hparts hgd (Nat.cast_nonneg _) hcnt0) hed
                (Nat.cast_nonneg _) (mul_nonneg hcnt0 (by positivity))
        have hK10 : 0 ≤ K1 := by positivity
        have hn0 : (0:ℝ) ≤ X.pieces.length := Nat.cast_nonneg _
        calc (X.pieces.length : ℝ) * K1 * Real.sqrt 2
            ≤ (X.pieces.length : ℝ) * K1 * 2 :=
              mul_le_mul_of_nonneg_left hsq2 (mul_nonneg hn0 hK10)
          _ ≤ (recoveryCellCount X : ℝ) * (4 * L) * ((2 * precision + 1) * L) * K1 * 2 := by
              have := mul_le_mul_of_nonneg_right hn' hK10
              nlinarith
          _ = Cs * L ^ 2 * (recoveryCellCount X : ℝ) := by
              simp only [hK1, hCs]
              ring
          _ ≤ Cs * L ^ 2 * (1 + (recoveryCellCount X : ℝ)) := by
              have : 0 ≤ Cs * L ^ 2 := by positivity
              nlinarith
    calc (X.pieces.length : ℝ) * (Q * (K1 * Real.sqrt 2))
        = Q * ((X.pieces.length : ℝ) * K1 * Real.sqrt 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount hQ

end SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb
