module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.V.OrderedWindowIdentityParts

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
namespace SKUpper

private theorem expectedSelfOverlap_integrable (D : Trial) (π : ProbabilityMeasure Level) :
    Integrable (expectedSelfOverlap D) (π : Measure Level) := by
  have hCont : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  apply (integrable_const (1 : ℝ)).mono' hCont.measurable.aestronglyMeasurable
  filter_upwards with q
  have hb := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
    D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hb
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private theorem windowScaledMean_norm_le_one (D : Trial) (q : Level) (z : Sample D) :
    ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1‖ ≤ 1 := by
  have hScale : 0 < Real.sqrt (D.N : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast D.positiveSize)
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hnormsq : ‖spinMean D q z.1‖ ^ 2 ≤ (D.N : ℝ) := by
    unfold spinMean
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i : Fin D.N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := QuantitativePaper.vectorMeasureSpinMean_component_bound
          (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1 i
        have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hb
        simpa only [sq_abs, one_pow] using hs
      _ = (D.N : ℝ) := by simp
  have hnorm : ‖spinMean D q z.1‖ ≤ Real.sqrt (D.N : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (le_of_lt hN)]
    exact hnormsq
  unfold spinMean
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hScale.le)]
  exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hScale.le)).trans_eq
    (inv_mul_cancel₀ hScale.ne')

private theorem windowDisplacement_integrable (D : Trial) (l : Level)
    (π : ProbabilityMeasure Level) (z : Sample D)
    (hPath : ∀ z : Sample D, Continuous (fun q : Level => spinMean D q z.1)) :
    Integrable (fun q : Level => windowDisplacement D l q z) (π : Measure Level) := by
  have hc : Continuous (fun q : Level => windowDisplacement D l q z) := by
    unfold windowDisplacement
    let scale : ℝ := (Real.sqrt (D.N : ℝ))⁻¹
    change Continuous (fun q : Level =>
      ‖scale • spinMean D l z.1 - scale • spinMean D q z.1‖ ^ 2)
    have hcL : Continuous (fun _ : Level => scale • spinMean D l z.1) := continuous_const
    have hcQ : Continuous (fun q : Level => scale • spinMean D q z.1) :=
      (continuous_const : Continuous (fun _ : Level => scale)).smul (hPath z)
    exact (hcL.sub hcQ).norm.pow 2
  apply (integrable_const (4 : ℝ)).mono' hc.measurable.aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hd : ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D l z.1 -
      (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1‖ ≤ 2 := by
    calc
      _ ≤ ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D l z.1‖ +
          ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [windowScaledMean_norm_le_one D l z,
        windowScaledMean_norm_le_one D q z]
  change ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D l z.1 -
    (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1‖ ^ 2 ≤ 4
  nlinarith [norm_nonneg ((Real.sqrt (D.N : ℝ))⁻¹ • spinMean D l z.1 -
    (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1)]

private theorem windowFlankDistance_nonneg (D : Trial) (π : Measure Level)
    (l : Level) (z : Sample D) : 0 ≤ windowFlankDistance D π l z := by
  unfold windowFlankDistance
  exact integral_nonneg fun q => sq_nonneg _

private theorem windowDisplacement_le_two_flanks (D : Trial) (l l' : Level)
    (π : ProbabilityMeasure Level) (z : Sample D)
    (hPath : ∀ z : Sample D, Continuous (fun q : Level => spinMean D q z.1)) :
    windowDisplacement D l l' z ≤
      2 * (windowFlankDistance D (π : Measure Level) l z +
        windowFlankDistance D (π : Measure Level) l' z) := by
  have hi := windowDisplacement_integrable D l π z hPath
  have hi' := windowDisplacement_integrable D l' π z hPath
  have htri (q : Level) : windowDisplacement D l l' z ≤
      2 * (windowDisplacement D l q z + windowDisplacement D l' q z) := by
    let x := (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D l z.1
    let y := (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q z.1
    let w := (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D l' z.1
    have hdiff : (x - y) - (w - y) = x - w := by abel
    have hn := norm_sub_le (x - y) (w - y)
    rw [hdiff] at hn
    change ‖x - w‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖w - y‖ ^ 2)
    nlinarith [norm_nonneg (x - w), norm_nonneg (x - y),
      norm_nonneg (w - y), sq_nonneg (‖x - y‖ - ‖w - y‖)]
  have hiR : Integrable (fun q : Level =>
      2 * (windowDisplacement D l q z + windowDisplacement D l' q z))
      (π : Measure Level) := (hi.add hi').const_mul 2
  have hInt := integral_mono_ae (integrable_const (windowDisplacement D l l' z))
    hiR (Filter.Eventually.of_forall htri)
  calc
    windowDisplacement D l l' z =
        ∫ q : Level, windowDisplacement D l l' z ∂(π : Measure Level) := by simp
    _ ≤ ∫ q : Level, 2 * (windowDisplacement D l q z +
        windowDisplacement D l' q z) ∂(π : Measure Level) := hInt
    _ = 2 * (windowFlankDistance D (π : Measure Level) l z +
        windowFlankDistance D (π : Measure Level) l' z) := by
      rw [integral_const_mul, integral_add hi hi']
      rfl

public theorem orderedWindowIdentityTwoMarkDisplacementNative_of_deps :
    SpinMomentsBracketsStatement → OrderedWindowIdentityOrderedFlankIdentityStatement →
      OrderedWindowIdentityTwoMarkDisplacementStatement := by
  intro hSpin hWindow D hN hβ hρ πminus πplus
  dsimp only
  let meanMinus : ℝ := ∫ q, expectedSelfOverlap D q ∂(πminus : Measure Level)
  let meanPlus : ℝ := ∫ q, expectedSelfOverlap D q ∂(πplus : Measure Level)
  have hPath : ∀ z : Sample D, Continuous (fun q : Level => spinMean D q z.1) :=
    (hSpin.2.1 D hN hρ).1
  have hMono : Monotone (expectedSelfOverlap D) :=
    (hWindow D hN hβ hρ).1
  have hIntMinus := expectedSelfOverlap_integrable D πminus
  have hIntPlus := expectedSelfOverlap_integrable D πplus
  have hCoreMeans (l : Level) (hl : windowCoreLevel πminus πplus l) :
        meanMinus ≤ expectedSelfOverlap D l ∧ expectedSelfOverlap D l ≤ meanPlus := by
    constructor
    · have hAE : expectedSelfOverlap D ≤ᵐ[(πminus : Measure Level)]
          fun _ => expectedSelfOverlap D l := by
        filter_upwards [(πminus : Measure Level).support_mem_ae] with q hq
        exact hMono (hl.1 q hq)
      have hh := integral_mono_ae hIntMinus (integrable_const _) hAE
      have he : (∫ q, (expectedSelfOverlap D l : ℝ) ∂(πminus : Measure Level)) =
          expectedSelfOverlap D l := by simp
      change meanMinus ≤ expectedSelfOverlap D l
      dsimp [meanMinus]
      rw [he] at hh
      exact hh
    · have hAE : (fun _ : Level => expectedSelfOverlap D l) ≤ᵐ[(πplus : Measure Level)]
          expectedSelfOverlap D := by
        filter_upwards [(πplus : Measure Level).support_mem_ae] with q hq
        exact hMono (hl.2 q hq)
      have hh := integral_mono_ae (integrable_const _) hIntPlus hAE
      have he : (∫ q, (expectedSelfOverlap D l : ℝ) ∂(πplus : Measure Level)) =
          expectedSelfOverlap D l := by simp
      change expectedSelfOverlap D l ≤ meanPlus
      dsimp [meanPlus]
      rw [he] at hh
      exact hh
  constructor
  · intro l l' hl hl'
    have hm := hCoreMeans l hl
    have hm' := hCoreMeans l' hl'
    have hO := (hWindow D hN hβ hρ).2 πminus πplus l hl
    rcases hO with ⟨_, _, hUpper, hFlank⟩
    have hO' := (hWindow D hN hβ hρ).2 πminus πplus l' hl'
    rcases hO' with ⟨_, _, hUpper', hFlank'⟩
    have hAEl : ∀ᵐ z ∂physicalLaw D,
        meanMinus + physicalProjection D l (windowScore D πminus) z ≤ selfOverlap D l z := by
      filter_upwards [hFlank] with z hz
      have hn := windowFlankDistance_nonneg D (πminus : Measure Level) l z
      rw [hz] at hn
      linarith
    have hAEl' : ∀ᵐ z ∂physicalLaw D,
        meanMinus + physicalProjection D l' (windowScore D πminus) z ≤ selfOverlap D l' z := by
      filter_upwards [hFlank'] with z hz
      have hn := windowFlankDistance_nonneg D (πminus : Measure Level) l' z
      rw [hz] at hn
      linarith
    filter_upwards [hUpper, hUpper', hAEl, hAEl', hFlank, hFlank']
      with z hu hu' hlower hlower' heq heq'
    have hdist := windowDisplacement_le_two_flanks D l l' πminus z hPath
    rw [heq, heq'] at hdist
    have hp1 : -(physicalProjection D l (windowScore D πminus) z) ≤
        |physicalProjection D l (windowScore D πminus) z| := by
      simpa only [abs_neg] using (le_abs_self (-(physicalProjection D l (windowScore D πminus) z)))
    have hp2 := le_abs_self (physicalProjection D l (windowScore D πplus) z)
    have hp3 : -(physicalProjection D l' (windowScore D πminus) z) ≤
        |physicalProjection D l' (windowScore D πminus) z| := by
      simpa only [abs_neg] using (le_abs_self (-(physicalProjection D l' (windowScore D πminus) z)))
    have hp4 := le_abs_self (physicalProjection D l' (windowScore D πplus) z)
    change windowDisplacement D l l' z ≤
      4 * (meanPlus - meanMinus) + 2 *
        (|physicalProjection D l (windowScore D πminus) z| +
          |physicalProjection D l (windowScore D πplus) z| +
          |physicalProjection D l' (windowScore D πminus) z| +
          |physicalProjection D l' (windowScore D πplus) z|)
    linarith [hm.1, hm.2, hm'.1, hm'.2, hp1, hp2, hp3, hp4]
  · intro l hl
    have hm := hCoreMeans l hl
    have hO := (hWindow D hN hβ hρ).2 πminus πplus l hl
    rcases hO with ⟨_, _, hUpper, hFlank⟩
    have hAEl : ∀ᵐ z ∂physicalLaw D,
        meanMinus + physicalProjection D l (windowScore D πminus) z ≤ selfOverlap D l z := by
      filter_upwards [hFlank] with z hz
      have hn := windowFlankDistance_nonneg D (πminus : Measure Level) l z
      rw [hz] at hn
      linarith
    filter_upwards [hUpper, hAEl] with z hu hlower
    have hpminus := le_abs_self (physicalProjection D l (windowScore D πminus) z)
    have hpplus := le_abs_self (physicalProjection D l (windowScore D πplus) z)
    have hpminusNeg : -(physicalProjection D l (windowScore D πminus) z) ≤
        |physicalProjection D l (windowScore D πminus) z| := by
      simpa only [abs_neg] using
        (le_abs_self (-(physicalProjection D l (windowScore D πminus) z)))
    have htop : centeredSelf D l z ≤ meanPlus - meanMinus +
        |physicalProjection D l (windowScore D πplus) z| := by
      change selfOverlap D l z - expectedSelfOverlap D l ≤ _
      linarith [hm.2]
    have hbottom : -centeredSelf D l z ≤ meanPlus - meanMinus +
        |physicalProjection D l (windowScore D πminus) z| := by
      change -(selfOverlap D l z - expectedSelfOverlap D l) ≤ _
      linarith [hm.1, hpminusNeg]
    change |centeredSelf D l z| ≤ meanPlus - meanMinus +
      |physicalProjection D l (windowScore D πminus) z| +
      |physicalProjection D l (windowScore D πplus) z|
    rw [abs_le]
    constructor <;> linarith [abs_nonneg
      (physicalProjection D l (windowScore D πminus) z),
      abs_nonneg (physicalProjection D l (windowScore D πplus) z)]

end SKUpper
