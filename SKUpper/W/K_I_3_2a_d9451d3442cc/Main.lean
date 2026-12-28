module
public import SKUpper.Statements.I.ScalarReferenceComparison
import Paper.ParisiFirstVariation
import Paper.ParisiMixConvexity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SKUpper.W.K_I_3_2a_d9451d3442cc

set_option maxHeartbeats 5000000 in
public theorem main :
    SKUpper.ScalarReferenceComparisonReferenceSupportStatement →
      SKUpper.ScalarReferenceControlTaylorStatement := by
  intro _ β hβ μ
  let ν : Paper.ParisiMeasure := scalarReference β
  let P := Paper.canonicalBrownianMeasure
  let A : ℝ → Paper.BrownianSample → ℝ :=
    Paper.selectedParisiFeedbackControl β 0 ν
  let Y : Paper.BrownianSample → ℝ :=
    fun ω => FRSB.optimalStateReal β ν ω 1
  let Z : Paper.BrownianSample → ℝ := scalarReferenceControlShift β μ
  let rem : Paper.BrownianSample → ℝ := fun ω =>
    Real.log (Real.cosh (Y ω + β ^ 2 * Z ω)) -
      Real.log (Real.cosh (Y ω)) - Real.tanh (Y ω) * (β ^ 2 * Z ω)
  let d : ℝ → ℝ := fun s => Paper.parisiCDF μ s - Paper.parisiCDF ν s
  let K : ℝ → ℝ := fun s => ∫ ω, A s ω ^ 2 ∂P
  let lμ : Paper.BrownianSample → ℝ := fun ω =>
    Real.log (Real.cosh (Y ω + β ^ 2 * Z ω))
  let lν : Paper.BrownianSample → ℝ := fun ω => Real.log (Real.cosh (Y ω))
  let g : Paper.BrownianSample → ℝ := fun ω => Real.tanh (Y ω) * (β ^ 2 * Z ω)
  let cμ : Paper.BrownianSample → ℝ := Paper.parisiControlCost β μ A
  let cν : Paper.BrownianSample → ℝ := Paper.parisiControlCost β ν A
  let Jμ : ℝ := Paper.parisiControlObjective P β 0 (Paper.canonicalBrownian 1) A μ
  let Jν : ℝ := Paper.parisiControlObjective P β 0 (Paper.canonicalBrownian 1) A ν
  let corr : ℝ := β ^ 2 / 2 *
    ((∫ s in (0 : ℝ)..1, s * Paper.parisiCDF μ s) -
      ∫ s in (0 : ℝ)..1, s * Paper.parisiCDF ν s)
  let cDiff : ℝ := (∫ ω, cμ ω ∂P) - ∫ ω, cν ω ∂P

  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  have hA : Paper.IsParisiAdmissibleControl A := by
    dsimp [A]
    exact Paper.isParisiAdmissibleControl_selectedParisiFeedbackControl β 0 ν

  have hYmeas : Measurable Y := by
    dsimp [Y]
    exact FRSB.measurable_optimalStateReal_time β hβ0 ν
      ⟨by norm_num, le_rfl⟩

  have hYdrift (ω : Paper.BrownianSample) :
      Y ω = β * Paper.canonicalBrownian 1 ω + Paper.parisiControlDrift β ν A ω := by
    have hstate : Y ω = Paper.selectedParisiStateReal β 0 hβ0 ν ω 1 := by
      dsimp [Y]
      rw [FRSB.optimalStateReal_eq_selected β hβ0 ν]
    rw [hstate]
    have ht := Paper.selectedParisiFeedbackControl_terminal_state_eq β 0 hβ0 ν ω
    simpa only [zero_add] using ht.symm

  have hIμ (ω : Paper.BrownianSample) :=
    Paper.parisiControl_intervalIntegrable μ A
      (fun ω => hA.measurable.comp (measurable_id.prodMk measurable_const))
      hA.bounded ω
  have hIν (ω : Paper.BrownianSample) :=
    Paper.parisiControl_intervalIntegrable ν A
      (fun ω => hA.measurable.comp (measurable_id.prodMk measurable_const))
      hA.bounded ω

  have hDriftDiff (ω : Paper.BrownianSample) :
      Paper.parisiControlDrift β μ A ω - Paper.parisiControlDrift β ν A ω =
        β ^ 2 * Z ω := by
    dsimp [Paper.parisiControlDrift, Z, scalarReferenceControlShift, ν, A]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hIμ ω).1 (hIν ω).1]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    ring

  have hAlt (ω : Paper.BrownianSample) :
      Paper.canonicalParisiControlledState β 0 μ A 1 ω = Y ω + β ^ 2 * Z ω := by
    calc
      _ = 0 + β * Paper.canonicalBrownian 1 ω + Paper.parisiControlDrift β μ A ω :=
        Paper.canonicalParisiControlledState_terminal β 0 μ A ω
      _ = Y ω + β ^ 2 * Z ω := by
        have hAdd : Paper.parisiControlDrift β μ A ω =
            Paper.parisiControlDrift β ν A ω + β ^ 2 * Z ω := by
          linarith [hDriftDiff ω]
        calc
          0 + β * Paper.canonicalBrownian 1 ω + Paper.parisiControlDrift β μ A ω =
              (β * Paper.canonicalBrownian 1 ω +
                Paper.parisiControlDrift β ν A ω) + β ^ 2 * Z ω := by
            rw [hAdd]
            ring
          _ = Y ω + β ^ 2 * Z ω := by rw [← hYdrift ω]

  have hAltν (ω : Paper.BrownianSample) :
      Paper.canonicalParisiControlledState β 0 ν A 1 ω = Y ω := by
    rw [Paper.canonicalParisiControlledState_terminal, hYdrift ω]
    ring

  have hdmeas : Measurable d := by
    dsimp [d]
    exact (Paper.parisiCDF_measurable μ).sub (Paper.parisiCDF_measurable ν)

  have hdBound (s : ℝ) : ‖d s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> dsimp [d] <;>
      nlinarith [Paper.parisiCDF_nonneg μ s, Paper.parisiCDF_le_one μ s,
        Paper.parisiCDF_nonneg ν s, Paper.parisiCDF_le_one ν s]

  have hZbound (ω : Paper.BrownianSample) : |Z ω| ≤ 1 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun s : ℝ => d s * A s ω) (C := 1)
      (fun s hs => by
        change ‖d s * A s ω‖ ≤ 1
        rw [Real.norm_eq_abs]
        rw [abs_mul]
        have hAabs : |A s ω| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using hA.bounded s ω
        calc
          |d s| * |A s ω| ≤ 1 * 1 :=
            mul_le_mul (by simpa only [Real.norm_eq_abs] using hdBound s)
              hAabs (abs_nonneg _) zero_le_one
          _ = 1 := by norm_num)
    have hEq : |Z ω| = ‖∫ s in (0 : ℝ)..1, d s * A s ω‖ := by
      rw [Real.norm_eq_abs]
      dsimp [Z, scalarReferenceControlShift, d, ν, A]
    rw [hEq]
    simpa using hnorm

  have hZeq (ω : Paper.BrownianSample) :
      Z ω = ∫ s in (0 : ℝ)..1, d s * A s ω := by
    dsimp [Z, scalarReferenceControlShift, d, ν, A]

  have hZmeas : Measurable Z := by
    let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let f : Paper.BrownianSample → ℝ → ℝ := fun ω s => d s * A s ω
    have hf : Measurable (Function.uncurry f) := by
      dsimp [f, Function.uncurry]
      exact (hdmeas.comp measurable_snd).mul
        (hA.measurable.comp (measurable_snd.prodMk measurable_fst))
    have hZint (ω : Paper.BrownianSample) : Z ω = ∫ s, f ω s ∂τ := by
      dsimp [f, τ]
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hZeq ω
    rw [show Z = fun ω => ∫ s, f ω s ∂τ from funext hZint]
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := τ)).measurable

  have hGmeas : Measurable g := by
    dsimp [g]
    exact (Paper.gaussian_continuous_tanh.measurable.comp hYmeas).mul
      (hZmeas.const_mul (β ^ 2))
  have hGbound (ω : Paper.BrownianSample) : ‖g ω‖ ≤ β ^ 2 := by
    dsimp [g]
    change |Real.tanh (Y ω) * (β ^ 2 * Z ω)| ≤ β ^ 2
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β)]
    calc
      |Real.tanh (Y ω)| * (β ^ 2 * |Z ω|) ≤ 1 * (β ^ 2 * 1) := by
        exact mul_le_mul (Real.abs_tanh_lt_one (Y ω)).le
          (mul_le_mul_of_nonneg_left (hZbound ω) (sq_nonneg β))
          (by positivity) (by positivity)
      _ = β ^ 2 := by ring
  have hGint : Integrable g P := by
    apply (integrable_const (β ^ 2)).mono' hGmeas.aestronglyMeasurable
    exact .of_forall hGbound

  have hLμ : Integrable lμ P := by
    have hi := Paper.integrable_parisiHJB_terminal β 0 μ A hA
    apply hi.congr
    exact .of_forall fun ω => by
      dsimp [lμ]
      rw [hAlt ω]
  have hLν : Integrable lν P := by
    have hi := Paper.integrable_parisiHJB_terminal β 0 ν A hA
    apply hi.congr
    exact .of_forall fun ω => by
      dsimp [lν]
      rw [hAltν ω]

  have hCμ : Integrable cμ P := by
    dsimp [cμ]
    exact (integrable_const (β ^ 2 / 2)).mono'
      (Paper.measurable_parisiControlCost β μ A hA.measurable).aestronglyMeasurable
      (.of_forall fun ω => Paper.parisiControlCost_norm_le β μ A hA.bounded ω)
  have hCν : Integrable cν P := by
    dsimp [cν]
    exact (integrable_const (β ^ 2 / 2)).mono'
      (Paper.measurable_parisiControlCost β ν A hA.measurable).aestronglyMeasurable
      (.of_forall fun ω => Paper.parisiControlCost_norm_le β ν A hA.bounded ω)

  have hJμ : Jμ = (∫ ω, lμ ω ∂P) - ∫ ω, cμ ω ∂P := by
    dsimp [Jμ, P]
    rw [Paper.parisiControlObjective_eq_itoPayoff β 0 μ A hA]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun ω => by
      dsimp [lμ]
      rw [hAlt ω]
  have hJν : Jν = (∫ ω, lν ω ∂P) - ∫ ω, cν ω ∂P := by
    dsimp [Jν, P]
    rw [Paper.parisiControlObjective_eq_itoPayoff β 0 ν A hA]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun ω => by
      dsimp [lν]
      rw [hAltν ω]

  have hKμ := Paper.parisiControlSecondMoment_intervalIntegrable P μ A hA.measurable hA.bounded
  have hKν := Paper.parisiControlSecondMoment_intervalIntegrable P ν A hA.measurable hA.bounded
  have hcostμ := Paper.integral_parisiControlCost_eq P β μ A hA.measurable hA.bounded
  have hcostν := Paper.integral_parisiControlCost_eq P β ν A hA.measurable hA.bounded
  have hCostDiff : cDiff = β ^ 2 / 2 * ∫ s in (0 : ℝ)..1, d s * K s := by
    dsimp [cDiff, cμ, cν, K]
    rw [hcostμ, hcostν, ← mul_sub, ← intervalIntegral.integral_sub hKμ hKν]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp [d]
    ring

  have hPair (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (∫ ω, Real.tanh (Y ω) * A s ω ∂P) = K s := by
    have hp := Paper.selectedParisiFeedbackControl_terminal_pairing β 0 hβ0 ν s hs
    simp only [zero_add] at hp
    have hcongr : (∫ ω, Real.tanh (Y ω) * A s ω ∂P) =
        ∫ ω, Real.tanh (β * Paper.canonicalBrownian 1 ω +
          Paper.parisiControlDrift β ν A ω) * A s ω ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω => by
        dsimp only
        rw [hYdrift ω]
    rw [hcongr]
    exact hp

  have hLin : (∫ ω, g ω ∂P) = β ^ 2 * ∫ s in (0 : ℝ)..1, d s * K s := by
    have hFub := Paper.integral_weighted_control_intervalIntegral P d hdmeas hdBound
      A hA.measurable hA.bounded (fun ω => Real.tanh (Y ω))
      (Paper.gaussian_continuous_tanh.measurable.comp hYmeas)
      (fun ω => by simpa only [Real.norm_eq_abs] using (Real.abs_tanh_lt_one (Y ω)).le)
    calc
      _ = β ^ 2 * ∫ ω, Real.tanh (Y ω) * Z ω ∂P := by
        change (∫ ω, Real.tanh (Y ω) * (β ^ 2 * Z ω) ∂P) = _
        calc
          _ = ∫ ω, β ^ 2 * (Real.tanh (Y ω) * Z ω) ∂P := by
            apply integral_congr_ae
            exact .of_forall fun ω => by ring
          _ = _ := by rw [integral_const_mul]
      _ = β ^ 2 * ∫ s in (0 : ℝ)..1,
          d s * (∫ ω, Real.tanh (Y ω) * A s ω ∂P) := by
        refine congrArg (fun t : ℝ => β ^ 2 * t) ?_
        calc
          _ = ∫ ω, Real.tanh (Y ω) *
              (∫ s in (0 : ℝ)..1, d s * A s ω) ∂P := by
            apply integral_congr_ae
            exact .of_forall fun ω => by
              dsimp only
              rw [hZeq ω]
          _ = _ := hFub
      _ = β ^ 2 * ∫ s in (0 : ℝ)..1, d s * K s := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one] at hs
          exact hs
        change d s * (∫ ω, Real.tanh (Y ω) * A s ω ∂P) = d s * K s
        rw [hPair s hsIcc]

  have hLinCost : (∫ ω, g ω ∂P) = 2 * cDiff := by
    rw [hLin, hCostDiff]
    ring

  have hRemInt : Integrable rem P := by
    change Integrable (fun ω => lμ ω - lν ω - g ω) P
    exact (hLμ.sub hLν).sub hGint

  have hRemIntegral :
      (∫ ω, rem ω ∂P) = Jμ - Jν - cDiff := by
    have hsub : Integrable (fun ω => lμ ω - lν ω) P := hLμ.sub hLν
    calc
      _ = (∫ ω, lμ ω ∂P) - ∫ ω, lν ω ∂P - ∫ ω, g ω ∂P := by
        change (∫ ω, (lμ ω - lν ω) - g ω ∂P) = _
        rw [integral_sub hsub hGint, integral_sub hLμ hLν]
      _ = Jμ - Jν - cDiff := by
        rw [hJμ, hJν]
        linarith [hLinCost]

  have hvar :
      0 ≤ (∫ q : Paper.Overlap, Paper.selectedParisiG β 0 hβ0 ν q
          ∂(μ : Measure Paper.Overlap)) -
        ∫ q : Paper.Overlap, Paper.selectedParisiG β 0 hβ0 ν q
          ∂(ν : Measure Paper.Overlap) := by
    have hmin : FRSB.IsParisiMinimizer β 0 ν := by
      dsimp [ν, scalarReference]
      exact FRSB.isParisiMinimizer_selected β 0
    have hminvar := (Paper.functional_minimum_iff_variations_nonneg
      (fun ρ : Paper.ParisiMeasure => Paper.parisiPDEFunctional β 0 ρ) ν
      (fun ρ : Paper.ParisiMeasure =>
        (∫ q : Paper.Overlap, Paper.selectedParisiG β 0 hβ0 ν q
          ∂(ρ : Measure Paper.Overlap)) -
          ∫ q : Paper.Overlap, Paper.selectedParisiG β 0 hβ0 ν q
            ∂(ν : Measure Paper.Overlap))
      (by intro ρ; exact Paper.convexOn_parisiPDEFunctional_mix β 0 ν ρ)
      (by intro ρ; exact Paper.hasDerivWithinAt_parisiPDEFunctional_mix_G β 0 hβ0 ν ρ)).1 hmin
    exact hminvar μ

  have hAffineCorr :=
    Paper.integral_selectedParisiControlDerivative_sub_correction_of_terminal_pairing
      β 0 hβ0 ν μ (fun s hs =>
        Paper.selectedParisiFeedbackControl_terminal_pairing β 0 hβ0 ν s hs)
  have hAffineCost :=
    Paper.integral_selectedParisiControlDerivative_of_terminal_pairing
      β 0 hβ0 ν μ (fun s hs =>
        Paper.selectedParisiFeedbackControl_terminal_pairing β 0 hβ0 ν s hs)
  have hAffineEq :
      (∫ ω, Paper.parisiAffineControlDerivative β 0 (Paper.canonicalBrownian 1) A
        ν μ 0 ω ∂P) = cDiff := by
    rw [hAffineCost, hCostDiff]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one] at hs
      exact hs
    have hsm := Paper.selectedParisiFeedbackControl_secondMoment_eq β 0 hβ0 ν s hsIcc
    dsimp [K, A, P]
    rw [← hsm]

  have hCorrLower : 0 ≤ cDiff - corr := by
    rw [← hAffineEq, hAffineCorr]
    exact hvar

  have hObjμ : Jμ ≤ Paper.parisiPotential β μ (0, 0) := by
    dsimp [Jμ, P]
    exact Paper.parisiControlObjective_le_potential β 0 hβ0 μ A hA
  have hObjν : Jν = Paper.parisiPotential β ν (0, 0) := by
    dsimp [Jν, P]
    exact Paper.parisiControlObjective_feedback_eq_potential β 0 ν
  have hObjDiff : Jμ - Jν ≤
      Paper.parisiPotential β μ (0, 0) - Paper.parisiPotential β ν (0, 0) := by
    linarith [hObjμ, hObjν]

  have hExcess : scalarExcess β μ =
      Paper.parisiPotential β μ (0, 0) - Paper.parisiPotential β ν (0, 0) - corr := by
    rw [scalarExcess, ← FRSB.parisiMinimizer_value β 0]
    unfold Paper.parisiPDEFunctional Paper.parisiFunctional
    dsimp [ν, scalarReference, corr]
    ring

  have hBound : (∫ ω, rem ω ∂P) ≤ scalarExcess β μ := by
    rw [hRemIntegral, hExcess]
    linarith [hObjDiff, hCorrLower]

  refine ⟨hRemInt, hZbound, hBound⟩

end SKUpper.W.K_I_3_2a_d9451d3442cc

end
