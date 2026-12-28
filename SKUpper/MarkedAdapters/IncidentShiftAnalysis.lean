module
public import SKUpper.Statements.III.CompensatedSourceParts
import FourPapersCommon.FiniteCascadeBinaryFeature
import FourPapersCommon.FiniteStateCascadeAllJets
import FourPapersCommon.FiniteStateCascadeCovarianceComparison
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.GenericFiniteStateCascadeEndpointContinuity
import FRSB.ForwardIntegralSmooth
import FourPapersCommon.SmoothUniformLimit
import Common.Mathlib.Probability.Distributions.Gaussian.HeatSemigroup
import QuantitativeFollowup.GaussianShiftMassStability
import QuantitativeFollowup.ScalarResponseRegrouping
import QuantitativeFollowup.SupportingNativeRestartFieldDerivativeLocalLimit

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology
open FourPapersCommon QuantitativePaper

namespace SKUpper.Marked.IncidentAnalysis

open SpinGlass.AT

private theorem edgeField_at_start {m : ℕ} (R : CascadeRow m) (a : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    edgeField R a x w a = x := by
  funext i
  simp [edgeField]

private theorem gridPotential_terminal {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g 1 n j x = Real.log (∑ σ, Real.exp (rowEnergy R g x σ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hmass : Paper.parisiCDF R.μ 1 = 1 :=
        Paper.parisiCDF_eq_one_of_one_le R.μ le_rfl
      rw [gridPotential]
      simp [hmass, edgeField_at_start, ih]

private theorem rowPotential_terminal {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) :
    rowPotential R g 1 x = Real.log (∑ σ, Real.exp (rowEnergy R g x σ)) := by
  simp only [rowPotential, gridPotential_terminal]
  exact tendsto_const_nhds.limUnder_eq

private theorem sourcePathLaw_terminal {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) :
    sourcePathLaw R g 1 x = (vectorBrownianMeasure m).prod (rowGibbs R g x) := by
  have hf : freshEdge R g 1 1 x = vectorBrownianMeasure m := by
    simp [freshEdge]
  simp only [sourcePathLaw, hf, edgeField_at_start, Measure.prod]

private theorem terminalConditionalMean {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (f : Configuration m → ℝ) :
    sourceConditionalMean R g 1 x f =
      (∑ σ, Real.exp (rowEnergy R g x σ) * f σ) /
        (∑ σ, Real.exp (rowEnergy R g x σ)) := by
  classical
  have hfinite : IsFiniteMeasure (rowGibbs R g x) := by
    unfold rowGibbs
    apply isFiniteMeasure_withDensity
    simp only [lintegral_fintype, Measure.count_singleton, mul_one]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  have hf : Measurable f := Measurable.of_discrete
  rw [sourceConditionalMean, sourcePathLaw_terminal,
    ← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    Measure.map_snd_prod, measure_univ, one_smul, rowGibbs,
    integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, integral_count, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

@[expose] public def bondEdgeFeatureV4 {m : ℕ} (e : Edge m) (σ : Configuration m) : ℝ :=
  Paper.spinSign (σ e.val.2) * Paper.spinSign (σ e.val.1)

private theorem rowEnergy_bond_shiftV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) (u : ℝ) :
    rowEnergy (rowBondPerturbation R e u) g x σ =
      rowEnergy R g x σ + u * bondEdgeFeatureV4 e σ := by
  classical
  have hterm (j : Edge m) :
      (Real.sqrt (R.bondVar j) * g j + (if j = e then R.bondShift j + u else R.bondShift j)) *
          Paper.spinSign (σ j.val.1) * Paper.spinSign (σ j.val.2) =
        (Real.sqrt (R.bondVar j) * g j + R.bondShift j) *
          Paper.spinSign (σ j.val.1) * Paper.spinSign (σ j.val.2) +
          (if j = e then u * bondEdgeFeatureV4 e σ else 0) := by
    by_cases hj : j = e
    · subst j
      simp only [ite_true]
      change _ = _ + u * (Paper.spinSign (σ e.val.2) * Paper.spinSign (σ e.val.1))
      ring
    · simp [hj]
  simp only [rowEnergy, rowBondPerturbation]
  change _ + (∑ j, (_ + (if j = e then R.bondShift j + u else R.bondShift j)) *
    Paper.spinSign (σ j.val.1) * Paper.spinSign (σ j.val.2)) = _
  simp_rw [hterm]
  simp [Finset.sum_add_distrib, add_assoc]

private theorem rowEnergy_incident_shift (D : Trial) (color : Fin 2) (i : Fin (D.N - 1))
    (R : CascadeRow ((D.N - 1) + 2)) (g : Couplings ((D.N - 1) + 2))
    (x : Fin ((D.N - 1) + 2) → ℝ) (σ : SourceSpin D) (u : ℝ) :
    rowEnergy (rowBondPerturbation R (sourceEdge D color i) u) g x σ =
      rowEnergy R g x σ + u * sourceIncidentFeature D color i σ :=
  rowEnergy_bond_shiftV4 (sourceEdge D color i) R g x σ u

private theorem logPartition_derivatives {S : Type*} [Fintype S] [Nonempty S]
    (E f : S → ℝ) (hsq : ∀ σ, f σ ^ 2 = 1) :
    let Z := fun u : ℝ => ∑ σ, Real.exp (E σ + u * f σ)
    let M := fun u : ℝ => ∑ σ, Real.exp (E σ + u * f σ) * f σ
    HasDerivAt (fun u => Real.log (Z u)) (M 0 / Z 0) 0 ∧
      HasDerivAt (deriv (fun u => Real.log (Z u))) (1 - (M 0 / Z 0)^2) 0 := by
  let Z := fun u : ℝ => ∑ σ, Real.exp (E σ + u * f σ)
  let M := fun u : ℝ => ∑ σ, Real.exp (E σ + u * f σ) * f σ
  change HasDerivAt (fun u => Real.log (Z u)) (M 0 / Z 0) 0 ∧
    HasDerivAt (deriv (fun u => Real.log (Z u))) (1 - (M 0 / Z 0)^2) 0
  have hpos (u : ℝ) : 0 < Z u := by
    exact Finset.sum_pos (fun σ _ => Real.exp_pos (E σ + u * f σ)) Finset.univ_nonempty
  have hexp (u : ℝ) (σ : S) :
      HasDerivAt (fun t : ℝ => Real.exp (E σ + t * f σ))
        (Real.exp (E σ + u * f σ) * f σ) u := by
    simpa only [id_eq, one_mul, mul_one, mul_comm] using
      (((hasDerivAt_id u).mul_const (f σ)).const_add (E σ)).exp
  have hZ (u : ℝ) : HasDerivAt Z (M u) u :=
    HasDerivAt.fun_sum (fun σ _ => hexp u σ)
  have hM (u : ℝ) : HasDerivAt M (Z u) u := by
    apply HasDerivAt.fun_sum
    intro σ _
    simpa only [mul_assoc, ← pow_two, hsq, mul_one] using (hexp u σ).mul_const (f σ)
  have hlog (u : ℝ) : HasDerivAt (fun t => Real.log (Z t)) (M u / Z u) u :=
    (hZ u).log (hpos u).ne'
  refine ⟨hlog 0, ?_⟩
  rw [show deriv (fun t => Real.log (Z t)) = (fun u => M u / Z u) from
    funext fun u => (hlog u).deriv]
  change HasDerivAt (M / Z) _ 0
  have hcoeff : (Z 0 * Z 0 - M 0 * M 0) / Z 0 ^ 2 = 1 - (M 0 / Z 0) ^ 2 := by
    field_simp [(hpos 0).ne']
  simpa only [hcoeff] using (hM 0).div (hZ 0) (hpos 0).ne'

public theorem incidentBondHeat_terminal (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin (D.N - 1)) (g : Couplings ((D.N - 1) + 2)) (x : Fin ((D.N - 1) + 2) → ℝ) :
    let R := twoProbeRow D ζ
    let f := sourceIncidentFeature D color i
    let edge := sourceEdge D color i
    let U := fun u : ℝ => rowPotential (rowBondPerturbation R edge u) g 1 x
    let m := sourceConditionalMean R g 1 x f
    HasDerivAt U m 0 ∧
      HasDerivAt (deriv U) (1 - cdf D 1 * m^2 -
        ∫ r in Ioi (1 : Level), sourceFutureSquare R g 1 r x f ∂freeMeasure D) 0 := by
  dsimp only
  let R := twoProbeRow D ζ
  let f := sourceIncidentFeature D color i
  have hU :
      (fun u : ℝ => rowPotential (rowBondPerturbation R (sourceEdge D color i) u) g 1 x) =
        fun u : ℝ => Real.log (∑ σ, Real.exp (rowEnergy R g x σ + u * f σ)) := by
    funext u
    simp only [rowPotential_terminal, rowEnergy_incident_shift, f]
  have hsq (σ : SourceSpin D) : f σ ^ 2 = 1 := by
    simp [f, sourceIncidentFeature, mul_pow, Paper.spinSign_sq]
  have htop : Ioi (1 : Level) = ∅ := by
    ext a
    exact iff_false_intro (not_lt_of_ge a.property.2)
  have hcdf : cdf D 1 = 1 := Paper.parisiCDF_eq_one_of_one_le D.profile.val le_rfl
  rw [hU, terminalConditionalMean, hcdf, one_mul, htop]
  simpa only [Measure.restrict_empty, integral_zero_measure, sub_zero, zero_mul, add_zero] using
    logPartition_derivatives (rowEnergy R g x) f hsq

private def gridMark (a : Level) (n j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1 - (a : ℝ)) * (j : ℝ) / (n : ℝ))

private def gridMass {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ) : ℝ :=
  Paper.parisiCDF R.μ (gridMark a n (j + 1) : ℝ)

private def finiteStateKick {m : ℕ} (v : Fin m → ℝ≥0) :
    FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m) :=
  ∑ i : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (WithLp.toLp 2 fun σ : Configuration m => Real.sqrt (v i : ℝ) * Paper.spinSign (σ i))

private theorem finiteStateKick_apply {m : ℕ} (v : Fin m → ℝ≥0) (w : Field m)
    (σ : Configuration m) :
    finiteStateKick v w σ = ∑ i, Real.sqrt (v i : ℝ) * w i * Paper.spinSign (σ i) := by
  simp only [finiteStateKick, sum_apply, ContinuousLinearMap.smulRight_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) σ) (∑ i : Fin m, (EuclideanSpace.proj i) w •
    (WithLp.toLp 2 fun τ : Configuration m => Real.sqrt (v i : ℝ) * Paper.spinSign (τ i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (Real.sqrt (v i : ℝ) * Paper.spinSign (σ i)) = _
  ring

private def gridKick {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ) :
    FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m) :=
  finiteStateKick fun i => (R.clock i (gridMark a n j) - R.clock i (gridMark a n (j + 1))).toNNReal

private theorem brownian_to_gaussian {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map
      (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      (stdGaussian (Field m)).map (fun w i => Real.sqrt (v i : ℝ) * w i) := by
  let B := fun i : Fin m => Paper.canonicalBrownian (v i)
  let G := fun i : Fin m => fun x : ℝ => Real.sqrt (v i : ℝ) * x
  have hB (i : Fin m) : (Paper.canonicalBrownianMeasure.map (B i)) = gaussianReal 0 (v i) := by
    simpa [B] using (FRSB.hasLaw_scaledBrownian 1 (v i)).map_eq
  have hG (i : Fin m) : (gaussianReal 0 1).map (G i) = gaussianReal 0 (v i) := by
    exact ColeHopfFoundation.ProbabilityTheory.gaussianReal_map_sqrt_mul (v i)
  change (Measure.pi (fun _ : Fin m => Paper.canonicalBrownianMeasure)).map
      (fun w i => B i (w i)) = (stdGaussian (Field m)).map (fun w i => G i (w i))
  rw [Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable),
    ← map_pi_eq_stdGaussian, Measure.map_map (by unfold G; fun_prop) (by fun_prop)]
  change (Measure.pi (fun i => Paper.canonicalBrownianMeasure.map (B i))) =
    (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (fun w i => G i (w i))
  rw [Measure.pi_map_pi (f := G) (fun i => (measurable_const.mul measurable_id :
      Measurable (G i)).aemeasurable)]
  simp only [hB, hG]

private theorem gridPotential_eq_finiteCascade {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x =
      finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0)
        (gridMass R a n) (gridKick R a n) j (WithLp.toLp 2 (rowEnergy R g x)) := by
  induction j generalizing x with
  | zero =>
      simp [gridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
        SpinGlass.AT.gtStateLogPartition, SpinGlass.AT.gtStatePartition]
  | succ j ih =>
      let l := gridMark a n (j + 1)
      let r := gridMark a n j
      let v := fun i => (R.clock i r - R.clock i l).toNNReal
      let P := finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0)
        (gridMass R a n) (gridKick R a n) j
      let Y := fun y : Fin m → ℝ => WithLp.toLp 2 (rowEnergy R g (fun i => x i + y i))
      have hY : Continuous Y := by
        apply (PiLp.continuous_toLp 2 _).comp
        unfold rowEnergy
        fun_prop
      have hP : Continuous P :=
        (contDiff_finiteStateGaussianTerminalCascade _ _
          (fun i => Paper.parisiCDF_nonneg R.μ _) _ j).continuous
      have henergy (w : Field m) :
          Y (fun i => Real.sqrt (v i : ℝ) * w i) =
            WithLp.toLp 2 (rowEnergy R g x) + gridKick R a n j w := by
        ext σ
        simp only [Y, PiLp.add_apply, gridKick, l, r, v,
          finiteStateKick_apply, rowEnergy, add_mul, Finset.sum_add_distrib]
        ring
      have hint (F : FiniteStateField (Configuration m) → ℝ) (hF : Continuous F) :
          (∫ w, F (WithLp.toLp 2 (rowEnergy R g (edgeField R l x w r))) ∂vectorBrownianMeasure m) =
            ∫ w : Field m, F (WithLp.toLp 2 (rowEnergy R g x) + gridKick R a n j w)
              ∂stdGaussian (Field m) := by
        let b := fun (w : VectorBrownianSample m) i => Paper.canonicalBrownian (v i) (w i)
        let z := fun (w : Field m) i => Real.sqrt (v i : ℝ) * w i
        have hb : Measurable b := Measurable.of_eval fun i =>
          (Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)
        have hz : Measurable z := by unfold z; fun_prop
        have hF' : StronglyMeasurable (F ∘ Y) := (hF.comp hY).stronglyMeasurable
        change (∫ w, (F ∘ Y) (b w) ∂vectorBrownianMeasure m) = _
        rw [← integral_map_of_stronglyMeasurable hb hF', brownian_to_gaussian,
          integral_map_of_stronglyMeasurable hz hF']
        simp_rw [Function.comp_apply, z, henergy]
      rw [gridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]
      simp only [finiteStateGaussianStep, OverlapPaper.sourceLogAverage]
      let p := gridMass R a n j
      let left := fun w => gridPotential R g a n j (edgeField R l x w r)
      let right := fun w : Field m => P (WithLp.toLp 2 (rowEnergy R g x) + gridKick R a n j w)
      change (if p = 0 then ∫ w, left w ∂vectorBrownianMeasure m else
        Real.log (∫ w, Real.exp (p * left w) ∂vectorBrownianMeasure m) / p) =
        if p = 0 then ∫ w, right w ∂stdGaussian (Field m) else
          Real.log (∫ w, Real.exp (p * right w) ∂stdGaussian (Field m)) / p
      dsimp only [left, right]
      simp_rw [ih]
      split_ifs
      · exact hint P hP
      · rw [hint (fun y => Real.exp (p * P y)) (by fun_prop)]

private theorem gridMark_antitone (a : Level) (n : ℕ) : Antitone (gridMark a n) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg n)) 1

private theorem gridMark_double (a : Level) (n j : ℕ) :
    gridMark a (2 * n) (2 * j) = gridMark a n j := by
  unfold gridMark
  congr 1
  push_cast
  rw [show (1 - (a : ℝ)) * (2 * (j : ℝ)) = 2 * ((1 - (a : ℝ)) * (j : ℝ)) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem gridMass_antitone {m : ℕ} (R : CascadeRow m) (a : Level) (n : ℕ) :
    Antitone (gridMass R a n) :=
  fun _ _ hij => Paper.parisiCDF_monotone R.μ (gridMark_antitone a n (Nat.succ_le_succ hij))

private theorem finiteStateKick_covariance {m : ℕ} (v : Fin m → ℝ≥0)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (finiteStateKick v) σ τ =
      ∑ i, (v i : ℝ) * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  have happ (i : Fin m) (η : Configuration m) :
      finiteStateKick v (EuclideanSpace.single i 1) η =
        Real.sqrt (v i : ℝ) * Paper.spinSign (η i) := by
    rw [finiteStateKick_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  simp only [finiteStateSpectralCovariance, happ]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = Real.sqrt (v i : ℝ) ^ 2 * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by ring
    _ = _ := by rw [Real.sq_sqrt (v i).coe_nonneg]

private theorem gridKick_double_covariance {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (n j : ℕ) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (gridKick R a n j) σ τ =
      finiteStateSpectralCovariance (gridKick R a (2 * n) (2 * j + 1)) σ τ +
        finiteStateSpectralCovariance (gridKick R a (2 * n) (2 * j)) σ τ := by
  have hs (k i : ℕ) (p : Fin m) :
      0 ≤ R.clock p (gridMark a k i) - R.clock p (gridMark a k (i + 1)) :=
    sub_nonneg.mpr (hR p (gridMark_antitone a k (Nat.le_succ i)))
  simp only [gridKick, finiteStateKick_covariance, Real.coe_toNNReal _ (hs _ _ _)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, gridMark_double, gridMark_double]
  ring

private def gridEnergyPotential {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ)
    (mass : ℕ → ℝ) : FiniteStateField (Configuration m) → ℝ :=
  finiteStateGaussianTerminalCascade (fun _ => 0) mass (gridKick R a n) j

private theorem gridEnergyPotential_succ {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ)
    (mass : ℕ → ℝ) :
    gridEnergyPotential R a n (j + 1) mass =
      finiteStateGaussianStep (mass j) (gridKick R a n j) (gridEnergyPotential R a n j mass) := rfl

private theorem finiteStateGaussianTerminalCascade_zero {m : ℕ}
    (mass : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m)) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0) mass L 0 =
      gtStateLogPartition (fun _ : Configuration m => 0) := rfl

private theorem finiteStateGaussianTerminalCascade_succ {m : ℕ}
    (mass : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (j : ℕ) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0) mass L (j + 1) =
      finiteStateGaussianStep (mass j) (L j)
        (finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0) mass L j) := rfl

private theorem finiteStateGaussianTerminalCascade_double_step {m : ℕ}
    (p : ℝ)
    (L₁ L₂ L : FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (hcov : ∀ σ τ, finiteStateSpectralCovariance L σ τ =
      finiteStateSpectralCovariance L₁ σ τ + finiteStateSpectralCovariance L₂ σ τ)
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) :
    finiteStateGaussianStep p L₁ (finiteStateGaussianStep p L₂ F) =
      finiteStateGaussianStep p L F := by
  funext H
  exact finiteStateGaussianStep_convolution_of_covariance _ _ _ L hcov _ hF H

private theorem finiteStateGaussianTerminalCascade_double {m : ℕ}
    (L₁ L₀ : ℕ → FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (hcov : ∀ j σ τ, finiteStateSpectralCovariance (L₀ j) σ τ =
      finiteStateSpectralCovariance (L₁ (2 * j + 1)) σ τ +
        finiteStateSpectralCovariance (L₁ (2 * j)) σ τ)
    (j : ℕ) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0) (fun k => b (k / 2)) L₁ (2 * j) =
      finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0) b L₀ j := by
  induction j with
  | zero =>
      rw [Nat.mul_zero, finiteStateGaussianTerminalCascade_zero,
        finiteStateGaussianTerminalCascade_zero]
  | succ j ih =>
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have h2 : (2 * j + 1) / 2 = j := by omega
      have h3 : (2 * j) / 2 = j := by omega
      rw [h1, finiteStateGaussianTerminalCascade_succ, finiteStateGaussianTerminalCascade_succ,
        finiteStateGaussianTerminalCascade_succ]
      simp only [h2, h3]
      have hF : LipschitzWith 1 (finiteStateGaussianTerminalCascade
          (fun _ : Configuration m => 0) (fun k => b (k / 2)) L₁ (2 * j)) :=
        finiteStateGaussianTerminalCascade_lipschitz _ _ (fun k => hb (k / 2)) _ _
      rw [finiteStateGaussianTerminalCascade_double_step (b j) (L₁ (2 * j + 1)) (L₁ (2 * j))
        (L₀ j) (hcov j) _ hF, ih]

private theorem gridEnergyPotential_double {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (n j : ℕ) (b : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k) :
    gridEnergyPotential R a (2 * n) (2 * j) (fun k => b (k / 2)) =
      gridEnergyPotential R a n j b :=
  finiteStateGaussianTerminalCascade_double (gridKick R a (2 * n)) (gridKick R a n)
    (fun k => gridKick_double_covariance R hR a n k) j b hb

private theorem gaussianStep_mass_mono {m : ℕ}
    (L : FiniteStateGaussianInput (Fin m) →L[ℝ] FiniteStateField (Configuration m))
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) (hS : ContDiff ℝ 1 F)
    (H : FiniteStateField (Configuration m)) :
    MonotoneOn (fun p : ℝ => finiteStateGaussianStep p L F H) (Ici 0) := by
  have h (p : ℝ) : finiteStateGaussianStep p L F H =
      vectorColeHopfStep 1 p (fun z => F (H + L z)) 0 := by
    simp [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, vectorColeHopfStep,
      vectorStepPartition, fieldShift, fieldGaussian_eq_stdGaussian]
  simp_rw [h]
  have hl := QuantitativeFollowup.lipschitz_gaussianShift_input F 1 hF L H
  have hs : ContDiff ℝ 1 (fun z => F (H + L z)) :=
    hS.comp (contDiff_const.add L.contDiff)
  have hd := differentiable_vectorColeHopfStep_mass _ _ hl 1 0
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn
  intro p hp
  apply (vectorColeHopfStep_mass_deriv_bounds_nonneg _ _ hl hs 1 0 _).1
  exact interior_subset hp

private theorem gridEnergyPotential_mass_mono {m : ℕ} (R : CascadeRow m)
    (a : Level) (n j : ℕ) (b c : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (hbc : b ≤ c)
    (H : FiniteStateField (Configuration m)) :
    gridEnergyPotential R a n j b H ≤ gridEnergyPotential R a n j c H := by
  have hc (k : ℕ) : 0 ≤ c k := (hb k).trans (hbc k)
  induction j generalizing H with
  | zero => rfl
  | succ j ih =>
      rw [gridEnergyPotential_succ, gridEnergyPotential_succ]
      have hbLip : LipschitzWith 1 (gridEnergyPotential R a n j b) :=
        finiteStateGaussianTerminalCascade_lipschitz _ _ hb _ _
      have hcLip : LipschitzWith 1 (gridEnergyPotential R a n j c) :=
        finiteStateGaussianTerminalCascade_lipschitz _ _ hc _ _
      have hs : ContDiff ℝ 1 (gridEnergyPotential R a n j c) :=
        (contDiff_finiteStateGaussianTerminalCascade _ _ hc _ _).of_le (by simp)
      exact (finiteStateGaussianStep_mono _ (hb j) _ _ _ hbLip hcLip ih H).trans
        (gaussianStep_mass_mono _ _ hcLip hs H (hb j) (hc j) (hbc j))

private def dyadicEnergyPotential {m : ℕ} (R : CascadeRow m) (a : Level) (k : ℕ) :
    FiniteStateField (Configuration m) → ℝ :=
  gridEnergyPotential R a (2 ^ k) (2 ^ k) (gridMass R a (2 ^ k))

private theorem dyadicEnergyPotential_mono {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H : FiniteStateField (Configuration m)) :
    Monotone (fun k => dyadicEnergyPotential R a k H) := by
  apply monotone_nat_of_le_succ
  intro k
  let n := 2 ^ k
  change gridEnergyPotential R a n n (gridMass R a n) H ≤
    gridEnergyPotential R a (2 ^ (k + 1)) (2 ^ (k + 1)) (gridMass R a (2 ^ (k + 1))) H
  rw [pow_succ', ← gridEnergyPotential_double R hR a n n (gridMass R a n)
    (fun _ => Paper.parisiCDF_nonneg R.μ _)]
  apply gridEnergyPotential_mass_mono
  · exact fun _ => Paper.parisiCDF_nonneg R.μ _
  · intro j
    have h : gridMass R a n (j / 2) = gridMass R a (2 * n) (2 * (j / 2) + 1) := by
      simp only [gridMass, show 2 * (j / 2) + 1 + 1 = 2 * (j / 2 + 1) by omega, gridMark_double]
    change gridMass R a n (j / 2) ≤ gridMass R a (2 * n) j
    rw [h]
    exact gridMass_antitone R a (2 * n) (by omega)

private theorem dyadicEnergyPotential_bounded {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H : FiniteStateField (Configuration m)) :
    BddAbove (range fun k => dyadicEnergyPotential R a k H) := by
  have hconst (k : ℕ) :
      gridEnergyPotential R a (2 ^ k) (2 ^ k) (fun _ => 1) =
        gridEnergyPotential R a 1 1 (fun _ => 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ', ← ih]
        exact gridEnergyPotential_double R hR a (2 ^ k) (2 ^ k) (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨gridEnergyPotential R a 1 1 (fun _ => 1) H, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [← hconst k]
  exact gridEnergyPotential_mass_mono R a _ _ _ _
    (fun _ => Paper.parisiCDF_nonneg R.μ _) (fun _ => Paper.parisiCDF_le_one R.μ _) H

private def energyPotential {m : ℕ} (R : CascadeRow m) (a : Level)
    (H : FiniteStateField (Configuration m)) :=
  limUnder atTop (fun k => dyadicEnergyPotential R a k H)

private theorem dyadicEnergyPotential_tendsto {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H : FiniteStateField (Configuration m)) :
    Tendsto (fun k => dyadicEnergyPotential R a k H) atTop (𝓝 (energyPotential R a H)) := by
  exact tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup
    (dyadicEnergyPotential_mono R hR a H) (dyadicEnergyPotential_bounded R hR a H)⟩

private theorem rowPotential_eq_energyPotential {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    rowPotential R g a x = energyPotential R a (WithLp.toLp 2 (rowEnergy R g x)) := by
  simp_rw [rowPotential, gridPotential_eq_finiteCascade, energyPotential, dyadicEnergyPotential,
    gridEnergyPotential]

private theorem energyPotential_derivatives {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) :
    ContDiff ℝ 2 (energyPotential R a) ∧
      TendstoLocallyUniformly (fun k => fderiv ℝ (dyadicEnergyPotential R a k))
        (fderiv ℝ (energyPotential R a)) atTop ∧
      TendstoLocallyUniformly (fun k => fderiv ℝ (fderiv ℝ (dyadicEnergyPotential R a k)))
        (fderiv ℝ (fderiv ℝ (energyPotential R a))) atTop := by
  let f := dyadicEnergyPotential R a
  let U := energyPotential R a
  have hs (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f k) :=
    contDiff_finiteStateGaussianTerminalCascade _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _
  let C := finiteStateSpatialJetBound (Configuration m) m
  have hC : ∀ r, 0 ≤ C r := finiteStateSpatialJetBound_nonneg _ _
  have hb (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (x : FiniteStateField (Configuration m)) :
      ‖iteratedFDeriv ℝ r (f k) x‖ ≤ C r :=
    norm_finiteStateCascade_jet_le_uniform _ _
      (fun _ => Paper.parisiCDF_nonneg R.μ _) (Paper.parisiCDF_le_one R.μ _)
      (gridMass_antitone R a _) _ _ r hr x
  have hfd (k : ℕ) : Differentiable ℝ (f k) := (hs k).differentiable (by simp)
  have hLip (k : ℕ) : LipschitzWith 1 (f k) :=
    finiteStateGaussianTerminalCascade_lipschitz _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _
  have hLip' (k : ℕ) : LipschitzWith (C 2).toNNReal (fderiv ℝ (f k)) :=
    lipschitz_fderiv_of_secondJet_bound _ (hs k) _ (hC 2) (hb 2 (by decide) k)
  obtain ⟨G, hG, hD, _, hU⟩ := QuantitativeFollowup.exists_local_derivative_limit_of_pointwise
    f U hfd 1 (C 2).toNNReal hLip hLip' (dyadicEnergyPotential_tendsto R hR a)
  have hG_eq : G = fderiv ℝ U := funext fun x => (hD x).fderiv.symm
  rw [hG_eq] at hG
  have hs' (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (f k)) :=
    (hs k).fderiv_right (by simp)
  have hLip'' (k : ℕ) : LipschitzWith (C 3).toNNReal (fderiv ℝ (fderiv ℝ (f k))) :=
    lipschitz_fderiv_of_secondJet_bound _ (hs' k) _ (hC 3) (fun x => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb 3 (by decide) k x)
  obtain ⟨G₂, hG₂, hD₂, _, hU'⟩ := QuantitativeFollowup.exists_local_derivative_limit_of_pointwise
    (fun k => fderiv ℝ (f k)) (fderiv ℝ U)
    (fun k => (hs' k).differentiable (by simp)) (C 2).toNNReal (C 3).toNNReal hLip' hLip''
    (fun _ => (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ _))
  have hG₂_eq : G₂ = fderiv ℝ (fderiv ℝ U) := funext fun x => (hD₂ x).fderiv.symm
  rw [hG₂_eq] at hG₂
  refine ⟨?_, hG, hG₂⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨hU.differentiable_one, by simp, hU'⟩

private theorem measurable_rowEnergy {m : ℕ} (R : CascadeRow m) :
    Measurable (fun z : Couplings m × (Fin m → ℝ) => WithLp.toLp 2 (rowEnergy R z.1 z.2)) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  unfold rowEnergy
  fun_prop

private theorem measurable_edgeField {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) {Z : Type*} [MeasurableSpace Z]
    {a b : Z → Level} {x : Z → Fin m → ℝ} {w : Z → VectorBrownianSample m}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => edgeField R (a z) (x z) (w z) (b z)) := by
  have hB := measurable_uncurry_of_continuous_of_measurable
    Paper.continuous_canonicalBrownian Paper.measurable_canonicalBrownian
  apply Measurable.of_eval
  intro i
  have hc := (hR i).measurable
  exact ((measurable_pi_apply i).comp hx).add (hB.comp
    ((continuous_real_toNNReal.measurable.comp ((hc.comp hb).sub (hc.comp ha))).prodMk
      ((measurable_pi_apply i).comp hw)))

private theorem measurable_gridPotential {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (n j : ℕ) :
    Measurable (fun z : Couplings m × Level × (Fin m → ℝ) => gridPotential R z.1 z.2.1 n j z.2.2) := by
  induction j with
  | zero =>
      change Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
        Real.log (∑ σ, Real.exp (rowEnergy R z.1 z.2.2 σ)))
      unfold rowEnergy
      fun_prop
  | succ j ih =>
      let l := fun z : Couplings m × Level × (Fin m → ℝ) => gridMark z.2.1 n (j + 1)
      let r := fun z : Couplings m × Level × (Fin m → ℝ) => gridMark z.2.1 n j
      have hm (i : ℕ) : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) =>
          gridMark z.2.1 n i) := by
        unfold gridMark
        apply continuous_projIcc.measurable.comp
        fun_prop
      let p := fun z => Paper.parisiCDF R.μ (l z)
      have hp : Measurable p := (Paper.parisiCDF_monotone R.μ).measurable.comp
        (measurable_subtype_coe.comp (hm _))
      let u := fun (z : Couplings m × Level × (Fin m → ℝ)) w =>
        gridPotential R z.1 z.2.1 n j (edgeField R (l z) z.2.2 w (r z))
      have hu : Measurable (Function.uncurry u) := by
        refine ih.comp (f := fun t : (Couplings m × Level × (Fin m → ℝ)) × VectorBrownianSample m =>
          (t.1.1, t.1.2.1, edgeField R (l t.1) t.1.2.2 t.2 (r t.1))) ?_
        exact (measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_edgeField R hR ((hm _).comp measurable_fst) ((hm _).comp measurable_fst)
              (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd))
      change Measurable (fun z => if p z = 0 then ∫ w, u z w ∂vectorBrownianMeasure m else
        Real.log (∫ w, Real.exp (p z * u z w) ∂vectorBrownianMeasure m) / p z)
      exact Measurable.ite (measurableSet_eq_fun hp measurable_const)
        hu.stronglyMeasurable.integral_prod_right'.measurable
        (((hp.comp measurable_fst).mul hu).exp.stronglyMeasurable.integral_prod_right'.measurable.log.div hp)

private theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i)) :
    Measurable (fun z : Couplings m × Level × (Fin m → ℝ) => rowPotential R z.1 z.2.1 z.2.2) := by
  apply measurable_of_tendsto_metrizable
    (fun k : ℕ => measurable_gridPotential R hR (2 ^ k) (2 ^ k))
  apply tendsto_pi_nhds.mpr
  intro z
  simp_rw [gridPotential_eq_finiteCascade, rowPotential_eq_energyPotential]
  exact dyadicEnergyPotential_tendsto R hR z.2.1 _

private def endpointEnergy {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : FiniteStateField (Configuration m) :=
  WithLp.toLp 2 (rowEnergy R g (edgeField R a x w 1))

private theorem measurable_endpointEnergy {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) : Measurable (endpointEnergy R g a x) := by
  refine (measurable_rowEnergy R).comp (f := fun w => (g, edgeField R a x w 1)) ?_
  apply measurable_const.prodMk
  exact Measurable.of_eval fun i => measurable_const.add
    ((Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i))

private theorem edgeEnergy_law {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) :
    (vectorBrownianMeasure m).map (fun w => WithLp.toLp 2 (rowEnergy R g (edgeField R a x w b))) =
      finiteStateGaussianRawKernel (finiteStateKick (fun i => (R.clock i b - R.clock i a).toNNReal))
        (WithLp.toLp 2 (rowEnergy R g x)) := by
  let v := fun i => (R.clock i b - R.clock i a).toNNReal
  let B := fun (w : VectorBrownianSample m) i => Paper.canonicalBrownian (v i) (w i)
  let G := fun (w : Field m) i => Real.sqrt (v i : ℝ) * w i
  let Y := fun y : Fin m → ℝ => WithLp.toLp 2 (rowEnergy R g (fun i => x i + y i))
  have hB : Measurable B := Measurable.of_eval fun i =>
    (Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)
  have hG : Measurable G := by unfold G; fun_prop
  have hY : Measurable Y := (measurable_rowEnergy R).comp
    (measurable_const.prodMk (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i)))
  rw [show (fun w => WithLp.toLp 2 (rowEnergy R g (edgeField R a x w b))) = Y ∘ B from rfl,
    ← Measure.map_map hY hB,
    show (vectorBrownianMeasure m).map B = (stdGaussian (Field m)).map G from brownian_to_gaussian v,
    Measure.map_map hY hG, finiteStateGaussianRawKernel_apply]
  congr 1
  ext w σ
  simp only [Function.comp_apply, Y, G, PiLp.add_apply,
    finiteStateKick_apply, rowEnergy, add_mul, Finset.sum_add_distrib, v]
  ring

private theorem endpointEnergy_law {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) :
    (vectorBrownianMeasure m).map (endpointEnergy R g a x) =
      finiteStateGaussianRawKernel (gridKick R a 1 0) (WithLp.toLp 2 (rowEnergy R g x)) := by
  rw [show gridKick R a 1 0 = finiteStateKick (fun i => (R.clock i 1 - R.clock i a).toNNReal)
    by simp [gridKick, gridMark]]
  exact edgeEnergy_law R g a 1 x

private theorem logPartition_energy {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) :
    gtStateLogPartition (fun _ : Configuration m => 0) (WithLp.toLp 2 (rowEnergy R g x)) =
      rowPotential R g 1 x := by
  rw [rowPotential_terminal]
  simp [gtStateLogPartition, gtStatePartition]

private theorem rowGibbs_eq_kernel {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    rowGibbs R g x = finiteStateGibbsKernel (fun _ : Configuration m => 0)
      (WithLp.toLp 2 (rowEnergy R g x)) := by
  rw [finiteStateGibbsKernel_apply]
  simp [rowGibbs, gtStateGibbs, gtStatePartition]

private theorem sourcePath_spin_marginal {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) :
    (sourcePathLaw R g a x).map Prod.snd = finiteStateGibbsKernel (fun _ : Configuration m => 0)
      ∘ₘ (freshEdge R g a 1 x).map (endpointEnergy R g a x) := by
  let E := endpointEnergy R g a x
  let K := finiteStateGibbsKernel (fun _ : Configuration m => 0)
  let μ := freshEdge R g a 1 x
  have hE : Measurable E := measurable_endpointEnergy R g a x
  have : IsMarkovKernel K := isMarkovKernel_finiteStateGibbsKernel _
  let κ := K.comap E hE
  let J := (Kernel.id : Kernel (VectorBrownianSample m) (VectorBrownianSample m)) ×ₖ κ
  have hJ (w : VectorBrownianSample m) : J w = (rowGibbs R g (edgeField R a x w 1)).map
      (Prod.mk w) := by
    rw [show J w = _ from Kernel.prod_apply _ _ _, Kernel.id_apply, Measure.dirac_prod,
      rowGibbs_eq_kernel]
    rfl
  have he : sourcePathLaw R g a x = μ.bind J := by
    unfold sourcePathLaw
    congr 1
    exact funext fun w => (hJ w).symm
  ext s hs
  rw [he, Measure.map_apply measurable_snd hs, Measure.bind_apply (measurable_snd hs) J.aemeasurable,
    Measure.bind_apply hs K.aemeasurable, lintegral_map (K.measurable_coe hs) hE]
  apply lintegral_congr
  intro w
  rw [hJ, Measure.map_apply measurable_prodMk_left (measurable_snd hs), rowGibbs_eq_kernel]
  rfl

private theorem terminalMean_eq_differential {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (x : Fin m → ℝ) (f : Configuration m → ℝ) :
    sourceConditionalMean R g 1 x f =
      fderiv ℝ (gtStateLogPartition (fun _ : Configuration m => 0))
        (WithLp.toLp 2 (rowEnergy R g x)) (WithLp.toLp 2 f) := by
  rw [terminalConditionalMean, fderiv_gtStateLogPartition_apply]
  simp only [gtStateGibbs, gtStatePartition, add_zero, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private theorem energyPotential_binary_bounds {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) (H v : FiniteStateField (Configuration m))
    (hv : ∀ σ, v σ * v σ = 1) :
    let M := fderiv ℝ (energyPotential R a) H v
    let S := fderiv ℝ (fderiv ℝ (energyPotential R a)) H v v
    |M| ≤ 1 ∧ Paper.parisiCDF R.μ a * (1 - M^2) ≤ S ∧ S ≤ 1 - M^2 := by
  intro M S
  let V := fun _ : Configuration m => (0 : ℝ)
  let d := fun k : ℕ => 2 ^ k
  let m₁ := fun k => fderiv ℝ (dyadicEnergyPotential R a k) H v
  let m₂ := fun k => fderiv ℝ (fderiv ℝ (dyadicEnergyPotential R a k)) H v v
  have hb (k : ℕ) :
      |m₁ k| ≤ 1 ∧ Paper.parisiCDF R.μ a * (1 - m₁ k ^ 2) ≤ m₂ k ∧ m₂ k ≤ 1 - m₁ k ^ 2 := by
    let A := gridMass R a (d k)
    let L := gridKick R a (d k)
    have hp (j) : 0 ≤ A j := Paper.parisiCDF_nonneg R.μ _
    have hd : d k ≠ 0 := pow_ne_zero _ (by decide)
    have hmark : gridMark a (d k) (d k) = a := by
      simp [gridMark, Nat.cast_ne_zero.mpr hd]
    have hmass : finiteStateCascadeDepthMass A (d k) = Paper.parisiCDF R.μ a := by
      simp [finiteStateCascadeDepthMass, hd, A, gridMass,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd), hmark]
    have := isMarkovKernel_finiteStateCascadeGibbsKernel V A hp L (d k)
    have hprod : fderiv ℝ (dyadicEnergyPotential R a k) H (finiteStatePointwiseProduct v v) = 1 := by
      rw [show fderiv ℝ (dyadicEnergyPotential R a k) H (finiteStatePointwiseProduct v v) = _ from
        fderiv_finiteStateGaussianTerminalCascade_eq_gibbsMean V A hp L (d k) H _]
      simp [hv]
    have hvar : finiteStateCascadeObservableVariance V A L (d k) H v = 1 - m₁ k ^ 2 :=
      congrArg (· - m₁ k ^ 2) hprod
    have hn := finiteStateCascadeObservableVariance_nonneg V A hp L (d k) H v
    have hcov := finiteStateCascadeHessian_covariance_bounds V A hp (fun _ => Paper.parisiCDF_le_one R.μ _)
      (fun j => gridMass_antitone R a _ (Nat.le_succ j)) L (d k) H v
    rw [hvar] at hn hcov
    rw [hmass] at hcov
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, hcov⟩
  obtain ⟨_, hfirst, hsecond⟩ := energyPotential_derivatives R hR a
  have hM : Tendsto m₁ atTop (𝓝 M) := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
    ((tendstoLocallyUniformlyOn_univ.mpr hfirst).tendsto_at (mem_univ H))
  have hS : Tendsto m₂ atTop (𝓝 S) := (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (ContinuousLinearMap.apply ℝ _ v).continuous).tendsto _).comp
    ((tendstoLocallyUniformlyOn_univ.mpr hsecond).tendsto_at (mem_univ H))
  have hvar := (tendsto_const_nhds (x := (1 : ℝ))).sub (hM.pow 2)
  exact ⟨le_of_tendsto' hM.abs (fun k => (hb k).1),
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hvar) hS (fun k => (hb k).2.1),
    le_of_tendsto_of_tendsto' hS hvar (fun k => (hb k).2.2)⟩

private theorem measurable_parameter_deriv {Ω : Type*} [MeasurableSpace Ω] (F : ℝ → Ω → ℝ)
    (hm : ∀ u, Measurable (F u)) (u : ℝ) (hd : ∀ z, DifferentiableAt ℝ (fun t => F t z) u) :
    Measurable (fun z => deriv (fun t => F t z) u) := by
  obtain ⟨d, _, hpos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have htt : Tendsto d atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hpos⟩
  apply measurable_of_tendsto_metrizable (f := fun k z => (d k)⁻¹ • (F (u + d k) z - F u z))
    (fun k => ((hm (u + d k)).sub (hm u)).const_mul ((d k)⁻¹))
  exact tendsto_pi_nhds.mpr fun z => (hd z).hasDerivAt.tendsto_slope_zero_right.comp htt

private theorem continuous_finiteStateKick {m : ℕ} : Continuous (@finiteStateKick m) := by
  unfold finiteStateKick
  apply continuous_finsetSum
  intro i _
  apply ((ContinuousLinearMap.smulRightL ℝ (Field m) (FiniteStateField (Configuration m)))
    (EuclideanSpace.proj i)).continuous.comp
  apply (PiLp.continuous_toLp 2 _).comp
  fun_prop

private theorem energyPotential_bounded_on {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    {K : Set (FiniteStateField (Configuration m))} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ a H, H ∈ K → ‖energyPotential R a H‖ ≤ C := by
  let F := gtStateLogPartition (fun _ : Configuration m => 0)
  let vmax := fun i => (R.clock i 1 - R.clock i 0).toNNReal
  have hc (p : ℝ) : Continuous (fun z : (Fin m → ℝ≥0) × FiniteStateField (Configuration m) =>
      finiteStateGaussianStep p (finiteStateKick z.1) F z.2) := by
    have hF : LipschitzWith 1 F := finiteStateGaussianTerminal_lipschitz _
    exact continuous_finiteStateGaussianStep_family (P := (Fin m → ℝ≥0) × FiniteStateField (Configuration m))
      (S := Configuration m) (I := Fin m) p (fun _ => F)
      (hF.continuous.comp continuous_snd) 1 (fun _ => hF) (fun z => finiteStateKick z.1)
      (continuous_finiteStateKick.comp continuous_fst) Prod.snd continuous_snd
  have hbox : IsCompact ((Icc 0 vmax) ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C₀, h₀⟩ := hbox.exists_bound_of_continuousOn (hc 0).continuousOn
  obtain ⟨C₁, h₁⟩ := hbox.exists_bound_of_continuousOn (hc 1).continuousOn
  refine ⟨max C₀ C₁, fun a H hH => ?_⟩
  let v := fun i => (R.clock i 1 - R.clock i a).toNNReal
  have hv : (v, H) ∈ (Icc 0 vmax) ×ˢ K := by
    refine ⟨⟨fun _ => bot_le, fun i => Real.toNNReal_le_toNNReal ?_⟩, hH⟩
    exact sub_le_sub_left (hR i (show 0 ≤ a from a.property.1)) _
  have hL : gridKick R a 1 0 = finiteStateKick v := by simp [gridKick, gridMark, v]
  have hcollapse (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
      gridEnergyPotential R a (2 ^ k) (2 ^ k) (fun _ => p) =
        gridEnergyPotential R a 1 1 (fun _ => p) := by
    induction k with
    | zero => rfl
    | succ j ih =>
        rw [pow_succ', ← ih]
        exact gridEnergyPotential_double R hR a _ _ (fun _ => p) (fun _ => hp)
  have hlo (k : ℕ) : gridEnergyPotential R a 1 1 (fun _ => 0) H ≤ dyadicEnergyPotential R a k H := by
    rw [← hcollapse 0 le_rfl k]
    exact gridEnergyPotential_mass_mono R a _ _ _ _ (fun _ => le_rfl)
      (fun _ => Paper.parisiCDF_nonneg R.μ _) H
  have hhi (k : ℕ) : dyadicEnergyPotential R a k H ≤ gridEnergyPotential R a 1 1 (fun _ => 1) H := by
    rw [← hcollapse 1 zero_le_one k]
    exact gridEnergyPotential_mass_mono R a _ _ _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _)
      (fun _ => Paper.parisiCDF_le_one R.μ _) H
  have hlo' := ge_of_tendsto' (dyadicEnergyPotential_tendsto R hR a H) hlo
  have hhi' := le_of_tendsto' (dyadicEnergyPotential_tendsto R hR a H) hhi
  change finiteStateGaussianStep 0 (gridKick R a 1 0) F H ≤ energyPotential R a H at hlo'
  change energyPotential R a H ≤ finiteStateGaussianStep 1 (gridKick R a 1 0) F H at hhi'
  rw [hL] at hlo' hhi'
  have hleft := (abs_le.mp (h₀ (v,H) hv)).1
  have hright := (abs_le.mp (h₁ (v,H) hv)).2
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hleft.trans hlo'),
    hhi'.trans (hright.trans (le_max_right _ _))⟩

private theorem edgeField_in_compact {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (a : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    ∃ K : Set (Fin m → ℝ), IsCompact K ∧ ∀ q, edgeField R a x w q ∈ K := by
  let vmax := fun i => (R.clock i 1 - R.clock i a).toNNReal
  let E := fun (t : Fin m → ℝ≥0) i => x i + Paper.canonicalBrownian (t i) (w i)
  have hE : Continuous E := continuous_pi fun i =>
    continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp (continuous_apply i))
  refine ⟨E '' Icc 0 vmax, isCompact_Icc.image hE, fun q => ?_⟩
  refine ⟨fun i => (R.clock i q - R.clock i a).toNNReal, ⟨fun _ => bot_le, fun i => ?_⟩, rfl⟩
  exact Real.toNNReal_le_toNNReal (sub_le_sub_right (hR i (show q ≤ 1 from q.property.2)) _)

private theorem rowPotential_integrable_along_edge {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) (ν : Measure Level) [IsFiniteMeasure ν] :
    Integrable (fun q => rowPotential R g q (edgeField R a x w q)) ν := by
  obtain ⟨K, hK, hmem⟩ := edgeField_in_compact R hR a x w
  let H := fun y => WithLp.toLp 2 (rowEnergy R g y)
  have hH : Continuous H := by
    apply (PiLp.continuous_toLp 2 _).comp
    unfold rowEnergy
    fun_prop
  obtain ⟨C, hC⟩ := energyPotential_bounded_on R hR (hK.image hH)
  refine Integrable.of_bound ?_ C ?_
  · apply Measurable.aestronglyMeasurable
    exact (measurable_rowPotential R hR).comp (measurable_const.prodMk
      (measurable_id.prodMk (measurable_edgeField R hR measurable_const measurable_id
        measurable_const measurable_const)))
  · exact .of_forall fun q => by
      rw [rowPotential_eq_energyPotential]
      exact hC q _ (mem_image_of_mem H (hmem q))

private theorem bondLineSharpV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (q : Level) (y : Fin m → ℝ) (u : ℝ) :
    let U := fun t => rowPotential (rowBondPerturbation R e t) g q y
    ContDiff ℝ 2 U ∧ |deriv U u| ≤ 1 ∧
      Paper.parisiCDF R.μ q * (1 - (deriv U u)^2) ≤ deriv (deriv U) u ∧
      deriv (deriv U) u ≤ 1 - (deriv U u)^2 := by
  intro U
  let v := WithLp.toLp 2 (bondEdgeFeatureV4 e)
  let H := WithLp.toLp 2 (rowEnergy R g y)
  let F := energyPotential R q
  have hF := (energyPotential_derivatives R hR q).1
  have hf : U = fun t : ℝ => F (H + t • v) := by
    funext t
    rw [show U t = _ from rowPotential_eq_energyPotential
      (rowBondPerturbation R e t) g q y]
    change F _ = F _
    congr 1
    ext σ
    exact rowEnergy_bond_shiftV4 e R g y σ t
  have hshift (t : ℝ) : HasDerivAt (fun r : ℝ => H + r • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add H
  have hD (t : ℝ) : HasDerivAt U (fderiv ℝ F (H + t • v) v) t := by
    rw [hf]
    exact (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hshift t)
  have h' := (hF.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hD₂ : HasDerivAt (deriv U) (fderiv ℝ (fderiv ℝ F) (H + u • v) v v) u := by
    rw [show deriv U = _ from funext fun t => (hD t).deriv]
    simpa only [Function.comp_apply, map_zero, add_zero] using
      (((h' _).hasFDerivAt.comp_hasDerivAt u (hshift u)).clm_apply
      (hasDerivAt_const (x := u) v))
  have hsq (σ : Configuration m) : v σ * v σ = 1 := by
    change bondEdgeFeatureV4 e σ * bondEdgeFeatureV4 e σ = 1
    rw [← pow_two]
    simp [bondEdgeFeatureV4, mul_pow]
  obtain ⟨hm, hlo, hhi⟩ := energyPotential_binary_bounds R hR q (H + u • v) v hsq
  refine ⟨by rw [hf]; exact hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_⟩
  rw [(hD u).deriv, hD₂.deriv]
  exact ⟨hm, hlo, hhi⟩

private theorem incidentBond_line_sharp (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (q : Level) (y : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    let U := fun t => rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g q y
    ContDiff ℝ 2 U ∧ |deriv U u| ≤ 1 ∧
      Paper.parisiCDF R.μ q * (1 - (deriv U u)^2) ≤ deriv (deriv U) u ∧
      deriv (deriv U) u ≤ 1 - (deriv U u)^2 :=
  bondLineSharpV4 (sourceEdge D color i) R hR g q y u

public theorem bondLineBoundsV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (q : Level) (y : Fin m → ℝ) (u : ℝ) :
    let U := fun t => rowPotential (rowBondPerturbation R e t) g q y
    ContDiff ℝ 2 U ∧ |deriv U u| ≤ 1 ∧ |deriv (deriv U) u| ≤ 1 := by
  intro U
  obtain ⟨hU, hm, hlo, hhi⟩ := bondLineSharpV4 e R hR g q y u
  refine ⟨hU, hm, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hnon := mul_nonneg (Paper.parisiCDF_nonneg R.μ q)
      (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hm))
    exact le_trans (by norm_num) (hnon.trans hlo)
  · exact hhi.trans (sub_le_self _ (sq_nonneg _))

public theorem incidentBond_line_bounds (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (q : Level) (y : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    let U := fun t => rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g q y
    ContDiff ℝ 2 U ∧ |deriv U u| ≤ 1 ∧ |deriv (deriv U) u| ≤ 1 :=
  bondLineBoundsV4 (sourceEdge D color i) R hR g q y u

public theorem measurableBondGradientV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (u : ℝ) :
    Measurable (fun v : Level × (Fin m → ℝ) => deriv (fun t =>
      rowPotential (rowBondPerturbation R e t) g v.1 v.2) u) := by
  let R' := fun t => rowBondPerturbation R e t
  let U := fun t (v : Level × (Fin m → ℝ)) => rowPotential (R' t) g v.1 v.2
  have hm (t) : Measurable (U t) := (measurable_rowPotential (R' t) hR).comp
    (f := fun v : Level × (Fin m → ℝ) => (g,v)) (measurable_const.prodMk measurable_id)
  exact measurable_parameter_deriv U hm u (fun v =>
    (bondLineBoundsV4 e R hR g v.1 v.2 u).1.differentiable (by norm_num) u)

public theorem measurable_incidentBond_gradient (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (u : ℝ) :
    Measurable (fun v : Level × (Fin ((D.N-1)+2) → ℝ) => deriv (fun t =>
      rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g v.1 v.2) u) :=
  measurableBondGradientV4 (sourceEdge D color i) R hR g u

private theorem bondStieltjesDerivativesV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) (ν : Measure Level) [IsFiniteMeasure ν] (u : ℝ) :
    let U := fun q t => rowPotential (rowBondPerturbation R e t) g q
      (edgeField R a x w q)
    let I := fun t => ∫ q in Ioo a b, U q t ∂ν
    HasDerivAt I (∫ q in Ioo a b, deriv (U q) u ∂ν) u ∧
      HasDerivAt (deriv I) (∫ q in Ioo a b, deriv (deriv (U q)) u ∂ν) u := by
  intro U I
  let ν' := ν.restrict (Ioo a b)
  have hfield : Measurable (fun q => edgeField R a x w q) := measurable_edgeField R hR
    (a := fun _ : Level => a) (b := id) (x := fun _ => x) (w := fun _ => w)
    measurable_const measurable_id measurable_const measurable_const
  have hm (t : ℝ) : Measurable (fun q => U q t) :=
    (measurable_rowPotential (rowBondPerturbation R e t) hR).comp
      (f := fun q : Level => (g, q, edgeField R a x w q))
      (measurable_const.prodMk (measurable_id.prodMk hfield))
  have hb q t := bondLineBoundsV4 e R hR g q (edgeField R a x w q) t
  have h₁ q t : DifferentiableAt ℝ (U q) t := (hb q t).1.differentiable (by norm_num) t
  have h₂ q t : DifferentiableAt ℝ (deriv (U q)) t :=
    (hb q t).1.differentiable_deriv_two t
  have hm₁ t := measurable_parameter_deriv (fun s q => U q s) hm t (fun q => h₁ q t)
  have hm₂ t := measurable_parameter_deriv (fun s q => deriv (U q) s) hm₁ t (fun q => h₂ q t)
  have dI (t : ℝ) : HasDerivAt I (∫ q, deriv (U q) t ∂ν') t :=
    FRSB.hasDerivAt_integral_uniform ν' (fun s q => U q s) (fun s q => deriv (U q) s) t 1
      (fun s => (hm s).aestronglyMeasurable)
      (rowPotential_integrable_along_edge (rowBondPerturbation R e t) hR g a x w ν')
      (hm₁ t).aestronglyMeasurable (fun s q => (hb q s).2.1) (fun s q => (h₁ q s).hasDerivAt)
  refine ⟨dI u, ?_⟩
  rw [show deriv I = _ from funext fun t => (dI t).deriv]
  exact FRSB.hasDerivAt_integral_uniform ν' (fun s q => deriv (U q) s) (fun s q => deriv (deriv (U q)) s)
    u 1 (fun t => (hm₁ t).aestronglyMeasurable)
    (Integrable.of_bound (hm₁ u).aestronglyMeasurable 1 (.of_forall fun q => (hb q u).2.1))
    (hm₂ u).aestronglyMeasurable (fun t q => (hb q t).2.2) (fun t q => (h₂ q t).hasDerivAt)

private theorem incidentBond_stieltjes_derivatives (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (a b : Level) (x : Fin ((D.N-1)+2) → ℝ)
    (w : VectorBrownianSample ((D.N-1)+2)) (ν : Measure Level) [IsFiniteMeasure ν] (u : ℝ) :
    let U := fun q t => rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g q
      (edgeField R a x w q)
    let I := fun t => ∫ q in Ioo a b, U q t ∂ν
    HasDerivAt I (∫ q in Ioo a b, deriv (U q) u ∂ν) u ∧
      HasDerivAt (deriv I) (∫ q in Ioo a b, deriv (deriv (U q)) u ∂ν) u :=
  bondStieltjesDerivativesV4 (sourceEdge D color i) R hR g a b x w ν u

private def edgeLogWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
      Paper.parisiCDF R.μ a * rowPotential R g a x -
      ∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

private theorem freshEdge_density {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) :
    freshEdge R g a b x = (vectorBrownianMeasure m).withDensity
      (fun w => ENNReal.ofReal (Real.exp (edgeLogWeight R g a b x w))) := rfl

private theorem bondDensityDerivativesV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R e t
    let W := fun t => Real.exp (edgeLogWeight (R' t) g a b x w)
    let U := fun q t => rowPotential (R' t) g q (edgeField R a x w q)
    let action := fun J : Level → ℝ =>
      if a = b then 0 else (R.μ : Measure Level).real (Iio b) * J b -
        Paper.parisiCDF R.μ a * J a -
        ∫ q in Ioo a b, J q ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s
    let score := fun t => action (fun q => deriv (U q) t)
    let curvature := fun t => action (fun q => deriv (deriv (U q)) t)
    HasDerivAt W (W u * score u) u ∧
      HasDerivAt (deriv W) (W u * (score u ^ 2 + curvature u)) u := by
  intro R' W U action score curvature
  by_cases he : a = b
  · simp [W, edgeLogWeight, score, curvature, action, he, hasDerivAt_const]
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let I := fun t => ∫ q in Ioo a b, U q t ∂ν
  let L := fun t => edgeLogWeight (R' t) g a b x w
  let p := Paper.parisiCDF R.μ a
  let l := (R.μ : Measure Level).real (Iio b)
  have hL : L = fun t => l * U b t - p * U a t - I t := by
    funext t
    simp only [L, R', edgeLogWeight, ite_eq_right he, U, edgeField_at_start]
    rfl
  have hU q t : ContDiff ℝ 2 (U q) :=
    (bondLineBoundsV4 e R hR g q (edgeField R a x w q) t).1
  have hI := fun t => bondStieltjesDerivativesV4 e R hR g a b x w ν t
  have hI' : deriv I = fun t => ∫ q in Ioo a b, deriv (U q) t ∂ν :=
    funext fun t => (hI t).1.deriv
  have hl (t : ℝ) : HasDerivAt L (score t) t := by
    rw [hL]
    simp only [score, action, ite_eq_right he]
    exact ((((hU b t).differentiable (by norm_num) t).hasDerivAt.const_mul l).sub
      (((hU a t).differentiable (by norm_num) t).hasDerivAt.const_mul p)).sub (hI t).1
  have hs : HasDerivAt score (curvature u) u := by
    simp only [score, curvature, action, ite_eq_right he]
    exact ((((hU b u).differentiable_deriv_two u).hasDerivAt.const_mul l).sub
      (((hU a u).differentiable_deriv_two u).hasDerivAt.const_mul p)).sub (hI' ▸ (hI u).2)
  have hW (t : ℝ) : HasDerivAt W (W t * score t) t := (hl t).exp
  refine ⟨hW u, ?_⟩
  rw [show deriv W = fun t => W t * score t from funext fun t => (hW t).deriv]
  convert (hW u).mul hs using 1
  ring

private theorem incidentBond_edge_density_derivatives (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (a b : Level) (x : Fin ((D.N-1)+2) → ℝ)
    (w : VectorBrownianSample ((D.N-1)+2)) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R (sourceEdge D color i) t
    let W := fun t => Real.exp (edgeLogWeight (R' t) g a b x w)
    let U := fun q t => rowPotential (R' t) g q (edgeField R a x w q)
    let action := fun J : Level → ℝ =>
      if a = b then 0 else (R.μ : Measure Level).real (Iio b) * J b -
        Paper.parisiCDF R.μ a * J a -
        ∫ q in Ioo a b, J q ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s
    let score := fun t => action (fun q => deriv (U q) t)
    let curvature := fun t => action (fun q => deriv (deriv (U q)) t)
    HasDerivAt W (W u * score u) u ∧
      HasDerivAt (deriv W) (W u * (score u ^ 2 + curvature u)) u :=
  bondDensityDerivativesV4 (sourceEdge D color i) R hR g a b x w u

private theorem energyPotential_lipschitz {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) : LipschitzWith 1 (energyPotential R a) := by
  apply LipschitzWith.of_dist_le_mul
  intro H K
  apply le_of_tendsto' ((dyadicEnergyPotential_tendsto R hR a H).dist
    (dyadicEnergyPotential_tendsto R hR a K))
  intro j
  have hL : LipschitzWith 1 (dyadicEnergyPotential R a j) :=
    finiteStateGaussianTerminalCascade_lipschitz _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _
  exact hL.dist_le_mul H K

private theorem rowPotential_lower {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    (∑ e, (Real.sqrt (R.bondVar e) * g e + R.bondShift e)) ≤ rowPotential R g a x := by
  let C := ∑ e, (Real.sqrt (R.bondVar e) * g e + R.bondShift e)
  let V := fun _ : Configuration m => (0 : ℝ)
  let F := gtStateLogPartition V
  let L := gridKick R a 1 0
  let H := WithLp.toLp 2 (rowEnergy R g x)
  have hF : LipschitzWith 1 F := finiteStateGaussianTerminal_lipschitz V
  have hf (y : Fin m → ℝ) : C ≤ F (WithLp.toLp 2 (rowEnergy R g y)) := by
    let E := rowEnergy R g y
    have he (σ : Configuration m) : E σ ≤ Real.log (∑ τ, Real.exp (E τ)) := by
      calc
        E σ = Real.log (Real.exp (E σ)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum
          (fun τ _ => (Real.exp_pos (E τ)).le) (Finset.mem_univ σ))
    have hplus := he (fun _ => true)
    have hminus := he (fun _ => false)
    rw [show F (WithLp.toLp 2 (rowEnergy R g y)) = _ from logPartition_energy R g y,
      rowPotential_terminal]
    change C ≤ Real.log (∑ τ, Real.exp (E τ))
    have hpos : E (fun _ => true) = (∑ i, y i) + C := by
      simp [E, rowEnergy, Paper.spinSign, C]
    have hneg : E (fun _ => false) = -(∑ i, y i) + C := by
      simp [E, rowEnergy, Paper.spinSign, C]
    linarith only [hpos, hneg, hplus, hminus]
  let Q := finiteStateGaussianRawKernel L H
  have hlaw : (vectorBrownianMeasure m).map (endpointEnergy R g a x) = Q :=
    endpointEnergy_law R g a x
  have hq : Integrable F Q := by
    rw [show Q = _ from finiteStateGaussianRawKernel_apply L H]
    exact (integrable_map_measure hF.continuous.aestronglyMeasurable (by fun_prop)).mpr
      (integrable_finiteStateGaussian_lipschitz F hF L H)
  have hbound : ∀ᵐ y ∂Q, C ≤ F y := by
    rw [← hlaw, ae_map_iff (measurable_endpointEnergy R g a x).aemeasurable
      (measurableSet_le measurable_const hF.continuous.measurable)]
    exact .of_forall fun w => hf _
  have hlow : C ≤ finiteStateGaussianStep 0 L F H := by
    have hm := integral_mono_ae (integrable_const (μ := Q) C) hq hbound
    rw [integral_const] at hm
    have hqu : Q.real univ = 1 := by simp [Q]
    rw [hqu, one_smul] at hm
    rw [show Q = _ from finiteStateGaussianRawKernel_apply L H,
      integral_map (by fun_prop : Measurable (fun z => H + L z)).aemeasurable
        hF.continuous.aestronglyMeasurable] at hm
    simpa [finiteStateGaussianStep, OverlapPaper.sourceLogAverage] using hm
  have hbase : finiteStateGaussianStep 0 L F H ≤ dyadicEnergyPotential R a 0 H :=
    gridEnergyPotential_mass_mono R a 1 1 (fun _ => 0) (gridMass R a 1)
      (fun _ => le_rfl) (fun _ => Paper.parisiCDF_nonneg R.μ _) H
  rw [rowPotential_eq_energyPotential]
  exact hlow.trans (hbase.trans (ge_of_tendsto' (dyadicEnergyPotential_tendsto R hR a H)
    (fun k => dyadicEnergyPotential_mono R hR a H (Nat.zero_le k))))

private theorem integrable_exp_rowPotential_endpoint {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (t : ℝ) :
    Integrable (fun w => Real.exp (t * rowPotential R g b (edgeField R a x w b)))
      (vectorBrownianMeasure m) := by
  let E := fun w => WithLp.toLp 2 (rowEnergy R g (edgeField R a x w b))
  have hE : Measurable E := (measurable_rowEnergy R).comp
    (f := fun w => (g, edgeField R a x w b)) (measurable_const.prodMk
      (Measurable.of_eval fun i => measurable_const.add ((Paper.measurable_canonicalBrownian _).comp
        (measurable_pi_apply i))))
  let F := energyPotential R b
  let L := finiteStateKick (fun i => (R.clock i b - R.clock i a).toNNReal)
  let H := WithLp.toLp 2 (rowEnergy R g x)
  have hF : LipschitzWith 1 F := energyPotential_lipschitz R hR b
  have hm := (hF.continuous.measurable.const_mul t).exp
  have he := edgeEnergy_law R g a b x
  rw [finiteStateGaussianRawKernel_apply] at he
  simp_rw [rowPotential_eq_energyPotential]
  change Integrable ((fun y => Real.exp (t * F y)) ∘ E) (vectorBrownianMeasure m)
  apply (integrable_map_measure hm.aestronglyMeasurable hE.aemeasurable).mp
  change (vectorBrownianMeasure m).map E = _ at he
  rw [he]
  exact (integrable_map_measure hm.aestronglyMeasurable
    (by fun_prop : AEMeasurable (fun z => H + L z) (stdGaussian (Field m)))).mpr
    (integrable_exp_finiteStateGaussian_lipschitz F hF L H t)

private theorem integrable_freshEdge_density {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) :
    Integrable (fun w => Real.exp (edgeLogWeight R g a b x w)) (vectorBrownianMeasure m) := by
  by_cases h : a = b
  · simp [edgeLogWeight, h]
  let Q := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let C := ∑ e, (Real.sqrt (R.bondVar e) * g e + R.bondShift e)
  let c := Paper.parisiCDF R.μ a * rowPotential R g a x
  let l := (R.μ : Measure Level).real (Iio b)
  have hI (w : VectorBrownianSample m) :
      Q.real univ * C ≤ ∫ q, rowPotential R g q (edgeField R a x w q) ∂Q := by
    simpa only [integral_const, smul_eq_mul] using integral_mono (integrable_const (μ := Q) C)
      (rowPotential_integrable_along_edge R hR g a x w Q) (fun q => rowPotential_lower R hR g q _)
  have hm : Measurable (fun z : VectorBrownianSample m × Level =>
      rowPotential R g z.2 (edgeField R a x z.1 z.2)) :=
    (measurable_rowPotential R hR).comp (f := fun z : VectorBrownianSample m × Level =>
      (g, z.2, edgeField R a x z.1 z.2)) (measurable_const.prodMk (measurable_snd.prodMk
        (measurable_edgeField R hR measurable_const measurable_snd measurable_const measurable_fst)))
  have hb : Measurable (fun w => rowPotential R g b (edgeField R a x w b)) :=
    hm.comp (measurable_id.prodMk measurable_const)
  change Integrable (fun w => Real.exp (edgeLogWeight R g a b x w)) _
  refine ((integrable_exp_rowPotential_endpoint R hR g a b x l).const_mul
    (Real.exp (-c - Q.real univ * C))).mono' ?_ ?_
  · simp only [edgeLogWeight, ite_eq_right h]
    exact ((((hb.const_mul l).sub_const c).sub
      (hm.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable).exp).aestronglyMeasurable
  · refine .of_forall fun w => ?_
    simp only [edgeLogWeight, ite_eq_right h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change l * _ - c - _ ≤ -c - Q.real univ * C + l * _
    linarith only [hI w]

private theorem freshEdge_finite {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) :
    IsFiniteMeasure (freshEdge R g a b x) := by
  rw [freshEdge_density]
  exact isFiniteMeasure_withDensity (integrable_freshEdge_density R hR g a b x).lintegral_lt_top.ne

public theorem sourceConditionalMean_eq_endpointIntegral {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a : Level) (x : Fin m → ℝ)
    (f : Configuration m → ℝ) :
    sourceConditionalMean R g a x f =
      ∫ w, sourceConditionalMean R g 1 (edgeField R a x w 1) f ∂freshEdge R g a 1 x := by
  let V := fun _ : Configuration m => (0 : ℝ)
  let K := finiteStateGibbsKernel V
  let E := endpointEnergy R g a x
  let μ := freshEdge R g a 1 x
  have hE : Measurable E := measurable_endpointEnergy R g a x
  have : IsMarkovKernel K := isMarkovKernel_finiteStateGibbsKernel V
  have : IsFiniteMeasure μ := freshEdge_finite R hR g a 1 x
  have : IsFiniteMeasure (μ.map E) := inferInstance
  have hf : Measurable f := Measurable.of_discrete
  have hB (y) : (∫ σ, f σ ∂K y) = fderiv ℝ (gtStateLogPartition V) y (WithLp.toLp 2 f) := by
    rw [integral_finiteStateGibbsKernel, fderiv_gtStateLogPartition_apply]
  have hmeas : Measurable (fun y => ∫ σ, f σ ∂K y) := by
    simp_rw [hB]
    exact (((contDiff_gtStateLogPartition V).continuous_fderiv (by simp)).clm_apply
      continuous_const).measurable
  rw [sourceConditionalMean, ← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    sourcePath_spin_marginal]
  change (∫ σ, f σ ∂K ∘ₘ μ.map E) = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (f := f) Integrable.of_finite,
    Kernel.const_apply, integral_map hE.aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [hB, terminalMean_eq_differential]
  rfl

private theorem bondTerminalMeanV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (t : ℝ) :
    let R' := fun s => rowBondPerturbation R e s
    deriv (fun s => rowPotential (R' s) g 1 x) t =
      sourceConditionalMean (R' t) g 1 x (bondEdgeFeatureV4 e) := by
  intro R'
  let G := gtStateLogPartition (fun _ : Configuration m => 0)
  let H := WithLp.toLp 2 (rowEnergy R g x)
  let v := WithLp.toLp 2 (bondEdgeFeatureV4 e)
  have hH (s : ℝ) : WithLp.toLp 2 (rowEnergy (R' s) g x) = H + s • v := by
    ext σ
    exact rowEnergy_bond_shiftV4 e R g x σ s
  have hU : (fun s => rowPotential (R' s) g 1 x) = fun s => G (H + s • v) :=
    funext fun s => (logPartition_energy (R' s) g x).symm.trans (congrArg G (hH s))
  have hline : HasDerivAt (fun s : ℝ => H + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add H
  rw [hU, terminalMean_eq_differential, hH]
  exact (((contDiff_gtStateLogPartition _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    t hline).deriv

private theorem incidentBond_terminal_mean_at (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (g : Couplings ((D.N-1)+2))
    (x : Fin ((D.N-1)+2) → ℝ) (t : ℝ) :
    let R' := fun s => rowBondPerturbation R (sourceEdge D color i) s
    deriv (fun s => rowPotential (R' s) g 1 x) t =
      sourceConditionalMean (R' t) g 1 x (sourceIncidentFeature D color i) :=
  bondTerminalMeanV4 (sourceEdge D color i) R g x t

private def edgeAction {m : ℕ} (R : CascadeRow m) (a b : Level) (J : Level → ℝ) :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * J b - Paper.parisiCDF R.μ a * J a -
      ∫ q in Ioo a b, J q ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

private theorem edgeAction_bounded {m : ℕ} (R : CascadeRow m) (a b : Level) :
    ∃ C : ℝ≥0, ∀ J : Level → ℝ, (∀ q, |J q| ≤ 1) → |edgeAction R a b J| ≤ C := by
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let l := (R.μ : Measure Level).real (Iio b)
  let p := Paper.parisiCDF R.μ a
  have hC := add_nonneg (add_nonneg (abs_nonneg l) (abs_nonneg p)) (measureReal_nonneg (μ := ν) (s := univ))
  refine ⟨⟨|l| + |p| + ν.real univ, hC⟩, fun J hJ => ?_⟩
  by_cases h : a = b
  · rw [show edgeAction R a b J = 0 from ite_eq_left h, abs_zero]
    exact NNReal.coe_nonneg _
  simp only [edgeAction, ite_eq_right h]
  have hi : |∫ q, J q ∂ν| ≤ ν.real univ := by
    have hb : ∀ᵐ q ∂ν, ‖J q‖ ≤ 1 := .of_forall fun q => by simpa only [Real.norm_eq_abs] using hJ q
    simpa only [Real.norm_eq_abs, one_mul] using norm_integral_le_of_norm_le_const hb
  have hmul (c : ℝ) (q) : |c * J q| ≤ |c| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hJ q) (abs_nonneg c)
  have hsub (v w : ℝ) : |v - w| ≤ |v| + |w| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le v (-w)
  exact (hsub _ _).trans (add_le_add ((hsub _ _).trans (add_le_add (hmul l b) (hmul p a))) hi)

private theorem integral_weighted_derivative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L G S T : ℝ → Ω → ℝ) (C : ℝ≥0)
    (hL : ∀ t w, HasDerivAt (fun s => L s w) (S t w) t)
    (hG : ∀ t w, HasDerivAt (fun s => G s w) (T t w) t)
    (hS : ∀ t w, |S t w| ≤ C) (hb : ∀ t w, |G t w| ≤ 1) (hT : ∀ t w, |T t w| ≤ 1)
    (hW : ∀ t, Measurable (fun w => Real.exp (L t w) * G t w)) (u : ℝ)
    (hi : Integrable (fun w => Real.exp (L u w)) μ) :
    HasDerivAt (fun t => ∫ w, Real.exp (L t w) * G t w ∂μ)
      (∫ w, Real.exp (L u w) * (S u w * G u w + T u w) ∂μ) u := by
  let W := fun t w => Real.exp (L t w) * G t w
  let W' := fun t w => Real.exp (L t w) * (S t w * G t w + T t w)
  have hd (t w) : HasDerivAt (fun s => W s w) (W' t w) t := by
    convert (hL t w).exp.mul (hG t w) using 1
    unfold W'
    ring
  have hlip w : LipschitzWith C (fun s => L s w) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hL t w).differentiableAt)
    intro t
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun s => L s w) t‖ ≤ (C : ℝ)
    simpa only [(hL t w).deriv, Real.norm_eq_abs] using hS t w
  have hloc (w) (t : ℝ) (ht : t ∈ Metric.ball u 1) :
      Real.exp (L t w) ≤ Real.exp (C : ℝ) * Real.exp (L u w) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hx := (hlip w).dist_le_mul t u
    have hc : (C : ℝ) * dist t u ≤ C := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Metric.mem_ball.mp ht).le C.coe_nonneg
    have hy : |L t w - L u w| ≤ C := hx.trans hc
    linarith only [(abs_le.mp hy).2]
  have hm : Measurable (W' u) := by
    simpa only [fun w => (hd u w).deriv] using measurable_parameter_deriv W hW u
      (fun w => (hd u w).differentiableAt)
  let B := fun w => ((C : ℝ) + 1) * Real.exp (C : ℝ) * Real.exp (L u w)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := W) (F' := W') (bound := B)
    (Metric.ball_mem_nhds u zero_lt_one) (.of_forall fun t => (hW t).aestronglyMeasurable)
    (hi.mono' (hW u).aestronglyMeasurable (.of_forall fun w => ?_)) hm.aestronglyMeasurable
    (.of_forall fun w t ht => ?_) (hi.const_mul _) (.of_forall fun w t _ => hd t w)).2
  · change |Real.exp (L u w) * G u w| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb u w) (Real.exp_pos _).le
  · have hs : |S t w * G t w| ≤ C := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hS t w) (hb t w) (abs_nonneg _) C.coe_nonneg
    have hs' := (abs_add_le _ _).trans (add_le_add hs (hT t w))
    change |Real.exp (L t w) * (S t w * G t w + T t w)| ≤ B w
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp (C : ℝ) * Real.exp (L u w)) * ((C : ℝ) + 1) :=
        mul_le_mul (hloc w t ht) hs' (abs_nonneg _) (by positivity)
      _ = _ := by unfold B; ring

private theorem measurable_edgeLogWeight {m : ℕ} (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) : Measurable (edgeLogWeight R g a b x) := by
  have hm : Measurable (fun z : VectorBrownianSample m × Level =>
      rowPotential R g z.2 (edgeField R a x z.1 z.2)) :=
    (measurable_rowPotential R hR).comp (f := fun z : VectorBrownianSample m × Level =>
      (g, z.2, edgeField R a x z.1 z.2)) (measurable_const.prodMk (measurable_snd.prodMk
        (measurable_edgeField R hR measurable_const measurable_snd measurable_const measurable_fst)))
  have hb : Measurable (fun w => rowPotential R g b (edgeField R a x w b)) :=
    hm.comp (measurable_id.prodMk measurable_const)
  change Measurable (fun w => edgeLogWeight R g a b x w)
  by_cases he : a = b
  · simp [edgeLogWeight, he, measurable_const]
  · simp only [edgeLogWeight, ite_eq_right he]
    exact ((hb.const_mul _).sub_const _).sub
      (hm.stronglyMeasurable.integral_prod_right' (ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict
        (Ioo a b))).measurable

private theorem integral_freshEdge_density {m : ℕ} (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (J : VectorBrownianSample m → ℝ) :
    (∫ w, J w ∂freshEdge R g a b x) =
      ∫ w, Real.exp (edgeLogWeight R g a b x w) * J w ∂vectorBrownianMeasure m := by
  rw [freshEdge_density, integral_withDensity_eq_integral_toReal_smul
    (measurable_edgeLogWeight R hR g a b x).exp.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem bondConditionalMeanDerivativeV4 {m : ℕ} (e : Edge m) (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R e t
    let U := fun w q t => rowPotential (R' t) g q (edgeField R a x w q)
    let score := fun w => edgeAction R a 1 (fun q => deriv (U w q) u)
    HasDerivAt (fun t => sourceConditionalMean (R' t) g a x (bondEdgeFeatureV4 e))
      (∫ w, score w * deriv (U w 1) u + deriv (deriv (U w 1)) u ∂freshEdge (R' u) g a 1 x) u := by
  intro R' U score
  let μ := vectorBrownianMeasure m
  let L := fun t w => edgeLogWeight (R' t) g a 1 x w
  let S := fun t w => edgeAction R a 1 (fun q => deriv (U w q) t)
  let G := fun t w => deriv (U w 1) t
  let T := fun t w => deriv (deriv (U w 1)) t
  have hW (t w) := bondDensityDerivativesV4 e R hR g a 1 x w t
  have hlog (t w) : HasDerivAt (fun s => L s w) (S t w) t := by
    have h : HasDerivAt (fun s => Real.exp (L s w)) (Real.exp (L t w) * S t w) t := (hW t w).1
    simpa only [Real.log_exp, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)] using h.log (Real.exp_ne_zero _)
  have hjet w q t := bondLineBoundsV4 e R hR g q (edgeField R a x w q) t
  have hterm (t w) : G t w = sourceConditionalMean (R' t) g 1
      (edgeField R a x w 1) (bondEdgeFeatureV4 e) := bondTerminalMeanV4 _ _ _ _ _
  have hG (t) : Measurable (G t) := by
    have he := measurable_endpointEnergy (R' t) g a x
    let V := fun _ : Configuration m => (0 : ℝ)
    have hc := ((contDiff_gtStateLogPartition V).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := WithLp.toLp 2 (bondEdgeFeatureV4 e)))
    change Measurable (fun w => G t w)
    simp_rw [hterm, terminalMean_eq_differential]
    exact hc.measurable.comp he
  have hi (t) : Integrable (fun w => Real.exp (L t w)) μ :=
    integrable_freshEdge_density (R' t) hR g a 1 x
  have hLmeas (t) : Measurable (fun w => Real.exp (L t w)) :=
    (measurable_edgeLogWeight (R' t) hR g a 1 x).exp
  have weight (t : ℝ) (J : VectorBrownianSample m → ℝ) :
      (∫ w, J w ∂freshEdge (R' t) g a 1 x) = ∫ w, Real.exp (L t w) * J w ∂μ :=
    integral_freshEdge_density (R' t) hR g a 1 x J
  have hm (t) : sourceConditionalMean (R' t) g a x (bondEdgeFeatureV4 e) =
      ∫ w, Real.exp (L t w) * G t w ∂μ := by
    rw [sourceConditionalMean_eq_endpointIntegral (R' t) hR, weight]
    simp_rw [hterm]
    rfl
  obtain ⟨C, hC⟩ := edgeAction_bounded R a 1
  simp_rw [hm]
  rw [weight]
  exact integral_weighted_derivative μ L G S T C hlog
    (fun t w => ((hjet w 1 t).1.differentiable_deriv_two t).hasDerivAt)
    (fun t w => hC _ (fun q => (hjet w q t).2.1))
    (fun t w => (hjet w 1 t).2.1) (fun t w => (hjet w 1 t).2.2)
    (fun t => (hLmeas t).mul (hG t)) u (hi u)

private theorem incidentBond_conditionalMean_derivative (D : Trial) (color : Fin 2)
    (i : Fin (D.N-1)) (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R (sourceEdge D color i) t
    let U := fun w q t => rowPotential (R' t) g q (edgeField R a x w q)
    let score := fun w => edgeAction R a 1 (fun q => deriv (U w q) u)
    HasDerivAt (fun t => sourceConditionalMean (R' t) g a x (sourceIncidentFeature D color i))
      (∫ w, score w * deriv (U w 1) u + deriv (deriv (U w 1)) u ∂freshEdge (R' u) g a 1 x) u :=
  bondConditionalMeanDerivativeV4 (sourceEdge D color i) R hR g a x u

private theorem bondEdgeMassDerivativeV4 {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R e t
    let U := fun w q t => rowPotential (R' t) g q (edgeField R a x w q)
    HasDerivAt (fun t => (freshEdge (R' t) g a b x).real univ)
      (∫ w, edgeAction R a b (fun q => deriv (U w q) u) ∂freshEdge (R' u) g a b x) u := by
  intro R' U
  let L := fun t w => edgeLogWeight (R' t) g a b x w
  let S := fun t w => edgeAction R a b (fun q => deriv (U w q) t)
  let μ := vectorBrownianMeasure m
  have hL t w : HasDerivAt (fun s => L s w) (S t w) t := by
    have hd : HasDerivAt (fun s => Real.exp (L s w)) (Real.exp (L t w) * S t w) t :=
      (bondDensityDerivativesV4 e R hR g a b x w t).1
    simpa only [Real.log_exp, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)] using hd.log (Real.exp_ne_zero _)
  have hm (t) : Measurable (fun w => Real.exp (L t w)) := (measurable_edgeLogWeight (R' t) hR g a b x).exp
  have hmass t : (freshEdge (R' t) g a b x).real univ = ∫ w, Real.exp (L t w) ∂μ := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      integral_freshEdge_density (R' t) hR g a b x (fun _ => 1)
  obtain ⟨C, hC⟩ := edgeAction_bounded R a b
  simp_rw [hmass]
  rw [integral_freshEdge_density (R' u) hR]
  simpa only [mul_one, add_zero] using integral_weighted_derivative μ L (fun _ _ => 1) S
    (fun _ _ => 0) C hL (fun t _ => hasDerivAt_const t 1)
    (fun t w => hC _ (fun q => (bondLineBoundsV4 e R hR g q _ t).2.1))
    (by simp) (by simp) (fun t => by simpa using hm t) u (integrable_freshEdge_density (R' u) hR g a b x)

private theorem incidentBond_edge_mass_derivative (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (g : Couplings ((D.N-1)+2)) (a b : Level) (x : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R (sourceEdge D color i) t
    let U := fun w q t => rowPotential (R' t) g q (edgeField R a x w q)
    HasDerivAt (fun t => (freshEdge (R' t) g a b x).real univ)
      (∫ w, edgeAction R a b (fun q => deriv (U w q) u) ∂freshEdge (R' u) g a b x) u :=
  bondEdgeMassDerivativeV4 (sourceEdge D color i) R hR g a b x u

private theorem openInterval_mean_unique (ν : Measure Level) [IsFiniteMeasure ν] (a : Level)
    (p : ℝ) (hp : 0 < p) (e : Level → ℝ) (B : ℝ) (hb : ∀ q, a < q → |e q| ≤ B)
    (he : ∀ q, a < q → (p + ν.real (Ioo a q)) * e q = ∫ r in Ioo a q, e r ∂ν) :
    ∀ b, a < b → e b = 0 := by
  intro b hab
  let A := (fun q => |e q|) '' Ioi a
  let C := sSup A
  have hne : A.Nonempty := ⟨_, mem_image_of_mem _ hab⟩
  have hbd : BddAbove A := ⟨B, by rintro _ ⟨q, hq, rfl⟩; exact hb q hq⟩
  have hsup q (hq : a < q) : |e q| ≤ C := le_csSup hbd (mem_image_of_mem _ hq)
  let V := ν.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hden : 0 < p + V := add_pos_of_pos_of_nonneg hp hV
  have hcontr q (hq : a < q) : |e q| ≤ C * V / (p + V) := by
    let v := ν.real (Ioo a q)
    have hv : 0 ≤ v := measureReal_nonneg
    have hvV : v ≤ V := measureReal_mono (subset_univ _)
    have hbound : ∀ᵐ r ∂ν.restrict (Ioo a q), ‖e r‖ ≤ C :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by simpa only [Real.norm_eq_abs] using hsup r hr.1
    have hi := norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, measureReal_restrict_apply_univ, ← he q hq, abs_mul,
      abs_of_nonneg (add_nonneg hp.le hv)] at hi
    apply (le_div_iff₀ hden).mpr
    have hdiff := mul_nonneg (sub_nonneg.mpr hvV) (sub_nonneg.mpr (hsup q hq))
    change (p + v) * |e q| ≤ C * v at hi
    nlinarith only [hi, hdiff]
  have hc : C ≤ C * V / (p + V) := by
    apply csSup_le hne
    rintro _ ⟨q, hq, rfl⟩
    exact hcontr q hq
  have h₀ : C ≤ 0 := by
    have := (le_div_iff₀ hden).mp hc
    by_contra! h
    nlinarith only [this, mul_pos hp h]
  exact abs_nonpos_iff.mp ((hsup b hab).trans h₀)

private theorem leftMass_eq_cdf_add_open (D : Trial) {a b : Level} (hab : a < b) :
    (D.profile.val : Measure Level).real (Iio b) = cdf D a + (freeMeasure D).real (Ioo a b) := by
  let μ : Measure Level := D.profile.val
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hd := QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property
  have h0 : QuantitativePaper.zeroOverlap ∉ Ioo a b := fun h => (not_lt_of_ge a.property.1) h.1
  have hopen : μ (Ioo a b) = (freeMeasure D) (Ioo a b) := by
    change (D.profile.val : Measure Level) _ = _
    rw [← hd, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioo,
      indicator_of_notMem h0, smul_zero, zero_add]
    rfl
  have hset : Iio b = Iic a ∪ Ioo a b := by
    ext q
    exact ⟨fun h => (le_or_gt q a).elim Or.inl (fun hq => Or.inr ⟨hq, h⟩),
      fun h => h.elim (fun hq => hq.trans_lt hab) (fun hq => hq.2)⟩
  have hdis : Disjoint (Iic a) (Ioo a b) := disjoint_left.mpr fun _ h h' => h'.1.not_ge h
  change μ.real (Iio b) = μ.real (Iic a) + _
  rw [hset, measureReal_union hdis measurableSet_Ioo]
  exact congrArg (_ + ·) (congrArg ENNReal.toReal hopen)

private theorem mean_eq_entrance_of_edge_scores {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Level) [IsFiniteMeasure ν] (a : Level) (p : ℝ) (hp : 0 < p)
    (c : ℝ) (K : Level → Measure Ω) (z : Ω → Level → ℝ)
    (hz : Measurable (Function.uncurry z)) (hb : ∀ w q, |z w q| ≤ 1)
    (hK : ∀ b, a < b → IsProbabilityMeasure (K b))
    (hprefix : ∀ b q, a < q → q < b → (∫ w, z w q ∂K b) = ∫ w, z w q ∂K q)
    (hscore : ∀ b, a < b →
      (∫ w, (p + ν.real (Ioo a b)) * z w b - p*c - ∫ q in Ioo a b, z w q ∂ν ∂K b) = 0) :
    ∀ b, a < b → (∫ w, z w b ∂K b) = c := by
  let M := fun b => ∫ w, z w b ∂K b
  have hM (b) (hab : a < b) : |M b| ≤ 1 := by
    have := hK b hab
    have h : ∀ᵐ w ∂K b, ‖z w b‖ ≤ 1 := .of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w b
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h
  have he (b) (hab : a < b) :
      (p + ν.real (Ioo a b)) * (M b - c) = ∫ r in Ioo a b, (M r - c) ∂ν := by
    let τ := ν.restrict (Ioo a b)
    let l := p + ν.real (Ioo a b)
    have := hK b hab
    have hi : Integrable (Function.uncurry z) ((K b).prod τ) :=
      Integrable.of_bound hz.aestronglyMeasurable 1 (.of_forall fun w => by
        change ‖z w.1 w.2‖ ≤ 1
        simpa only [Real.norm_eq_abs] using hb w.1 w.2)
    have hz' : Measurable (fun w => z w b) := hz.comp (measurable_id.prodMk measurable_const)
    have hi' : Integrable (fun w => z w b) (K b) := Integrable.of_bound hz'.aestronglyMeasurable 1
      (.of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w b)
    have hpre : (fun q => ∫ w, z w q ∂K b) =ᵐ[τ] M :=
      (ae_restrict_mem measurableSet_Ioo).mono fun q hq => hprefix b q hq.1 hq.2
    have hIM : Integrable M τ := hi.integral_prod_right.congr hpre
    have h := hscore b hab
    change (∫ w, l * z w b - p*c - ∫ q, z w q ∂τ ∂K b) = 0 at h
    rw [integral_sub (f := fun w => l*z w b - p*c) (g := fun w => ∫ q, z w q ∂τ)
      ((hi'.const_mul l).sub (integrable_const _)) hi.integral_prod_left,
      integral_sub (hi'.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_integral_swap hi, integral_congr_ae hpre] at h
    change l * M b - p*c - ∫ q, M q ∂τ = 0 at h
    rw [integral_sub hIM (integrable_const _), integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    dsimp only [l] at h
    linarith only [h]
  have hb' (q) (hq : a < q) : |M q - c| ≤ 1 + |c| := by
    simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le (M q) (-c)).trans
      (add_le_add (hM q hq) (le_refl |-c|))
  exact fun b hab => sub_eq_zero.mp (openInterval_mean_unique ν a p hp (fun q => M q - c)
    (1 + |c|) hb' he b hab)

attribute [local irreducible] rowPotential gridPotential

set_option maxHeartbeats 350000 in
public theorem bondMeanOfPrefixV4 (D : Trial) {m : ℕ} (e : Edge m) (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (hμ : R.μ = D.profile.val) (hs₀ : R.s = D.s) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R e t
    let K := fun t b => freshEdge (R' t) g a b x
    (∀ t b, a < b → IsProbabilityMeasure (K t b)) →
    (∀ b q, a < q → q < b →
      (K u b).map (fun w => edgeField R a x w q) = (K u q).map (fun w => edgeField R a x w q)) →
    HasDerivAt (fun t => rowPotential (R' t) g a x)
      (sourceConditionalMean (R' u) g a x (bondEdgeFeatureV4 e)) u := by
  intro R' K hnorm hprefix
  let U := fun q y t => rowPotential (R' t) g q y
  let d := fun q y => deriv (U q y) u
  have hU q y := (bondLineBoundsV4 e R hR g q y u).1
  have hd : HasDerivAt (U a x) (d a x) u := ((hU a x).differentiable (by norm_num) u).hasDerivAt
  apply hd.congr_deriv
  rcases (show a ≤ 1 from a.property.2).lt_or_eq with ha | ha
  swap
  · subst a
    exact bondTerminalMeanV4 e R g x u
  let Y := fun w q => edgeField R a x w q
  let z := fun w q => d q (Y w q)
  have hm : Measurable (fun v : Level × (Fin m → ℝ) => d v.1 v.2) :=
    measurableBondGradientV4 e R hR g u
  have hY : Measurable (Function.uncurry Y) :=
    measurable_edgeField R hR measurable_const measurable_snd measurable_const measurable_fst
  have hz : Measurable (Function.uncurry z) :=
    hm.comp (f := fun v : VectorBrownianSample m × Level => (v.2, Y v.1 v.2))
      (measurable_snd.prodMk hY)
  have hb w q : |z w q| ≤ 1 := (bondLineBoundsV4 e R hR g q (Y w q) u).2.1
  have hs b (hab : a < b) : (∫ w, edgeAction R a b (z w) ∂K u b) = 0 := by
    have h := bondEdgeMassDerivativeV4 e R hR g a b x u
    change HasDerivAt (fun t => (K t b).real univ) (∫ w, edgeAction R a b (z w) ∂K u b) u at h
    have hconst : (fun t => (K t b).real univ) = fun _ => 1 := by
      funext t
      have := hnorm t b hab
      exact probReal_univ
    rw [hconst] at h
    exact h.unique (hasDerivAt_const u 1)
  let ν := freeMeasure D
  let p := cdf D a
  have : IsFiniteMeasure ν :=
    inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
  have hp : 0 < p := D.floorRange.1.trans_le
    (parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property a)
  have he b (hab : a < b) : (∫ w, (p + ν.real (Ioo a b)) * z w b - p*d a x -
      ∫ q in Ioo a b, z w q ∂ν ∂K u b) = 0 := by
    refine Eq.trans ?_ (hs b hab)
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    have hza : z w a = d a x := congrArg (d a) (edgeField_at_start R a x w)
    simp only [edgeAction, ite_eq_right hab.ne, hza]
    rw [hμ, hs₀]
    exact congrArg (fun l => l * z w b - p * d a x - ∫ q in Ioo a b, z w q ∂ν)
      (leftMass_eq_cdf_add_open D hab).symm
  have hpre b q (haq : a < q) (hqb : q < b) : (∫ w, z w q ∂K u b) = ∫ w, z w q ∂K u q := by
    have hYq : Measurable (fun w => Y w q) := hY.comp (f := fun w => (w,q)) (measurable_id.prodMk measurable_const)
    have hdq : Measurable (d q) := hm.comp (f := fun y => (q,y)) (measurable_const.prodMk measurable_id)
    calc
      _ = (∫ y, d q y ∂(K u b).map (fun w => Y w q)) :=
        (integral_map_of_stronglyMeasurable hYq hdq.stronglyMeasurable).symm
      _ = (∫ y, d q y ∂(K u q).map (fun w => Y w q)) :=
        congrArg (fun μ => ∫ y, d q y ∂μ) (hprefix b q haq hqb)
      _ = _ := integral_map_of_stronglyMeasurable hYq hdq.stronglyMeasurable
  have h1 := mean_eq_entrance_of_edge_scores ν a p hp (d a x) (K u) z hz hb (hnorm u) hpre he 1 ha
  calc
    d a x = ∫ w, z w 1 ∂K u 1 := h1.symm
    _ = ∫ w, sourceConditionalMean (R' u) g 1 (Y w 1) (bondEdgeFeatureV4 e) ∂K u 1 :=
      integral_congr_ae (.of_forall fun w => bondTerminalMeanV4 e R g (Y w 1) u)
    _ = _ := (sourceConditionalMean_eq_endpointIntegral (R' u) hR g a x (bondEdgeFeatureV4 e)).symm

public theorem incidentBond_mean_of_prefix (D : Trial) (color : Fin 2)
    (i : Fin (D.N-1)) (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (hμ : R.μ = D.profile.val) (hs₀ : R.s = D.s) (g : Couplings ((D.N-1)+2))
    (a : Level) (x : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R (sourceEdge D color i) t
    let K := fun t b => freshEdge (R' t) g a b x
    (∀ t b, a < b → IsProbabilityMeasure (K t b)) →
    (∀ b q, a < q → q < b →
      (K u b).map (fun w => edgeField R a x w q) = (K u q).map (fun w => edgeField R a x w q)) →
    HasDerivAt (fun t => rowPotential (R' t) g a x)
      (sourceConditionalMean (R' u) g a x (sourceIncidentFeature D color i)) u :=
  bondMeanOfPrefixV4 D (sourceEdge D color i) R hR hμ hs₀ g a x u

private theorem integrated_terminal_score {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : Measure Level) [IsFiniteMeasure ν] (z : Ω → Level → ℝ)
    (hz : Measurable (Function.uncurry z)) (hb : ∀ w q, |z w q| ≤ 1) (l p c : ℝ) :
    (∫ w, (l*z w 1 - p*c - ∫ q, z w q ∂ν) * z w 1 + (1 - (z w 1)^2) ∂μ) =
      1 - (1-l) * (∫ w, (z w 1)^2 ∂μ) - p*c*(∫ w, z w 1 ∂μ) -
        ∫ q, ∫ w, z w q * z w 1 ∂μ ∂ν := by
  let t := fun w => z w 1
  have ht : Measurable t := hz.comp (measurable_id.prodMk measurable_const)
  have hi : Integrable t μ := Integrable.of_bound ht.aestronglyMeasurable 1
    (.of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w 1)
  have hi₂ : Integrable (fun w => (t w)^2) μ := Integrable.of_bound (ht.pow_const 2).aestronglyMeasurable
    1 (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (hb w 1))
  let F := fun w q => z w q * t w
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := Integrable.of_bound
    (hz.mul (ht.comp measurable_fst)).aestronglyMeasurable 1 (.of_forall fun v => by
      change |z v.1 v.2 * t v.1| ≤ 1
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hb v.1 v.2) (hb v.1 1) (abs_nonneg _) zero_le_one)
  have he (w) :
      (l*z w 1 - p*c - ∫ q, z w q ∂ν) * z w 1 + (1 - (z w 1)^2) =
        1 - (1-l) * (t w)^2 - p*c*t w - ∫ q, F w q ∂ν := by
    simp only [F, integral_mul_const, t]
    ring
  simp_rw [he]
  rw [integral_sub (f := fun w => 1 - (1-l)*(t w)^2 - p*c*t w)
      (g := fun w => ∫ q, F w q ∂ν) (((integrable_const _).sub (hi₂.const_mul _)).sub (hi.const_mul _))
      hF.integral_prod_left, integral_sub (f := fun w => 1 - (1-l)*(t w)^2)
      (g := fun w => p*c*t w) ((integrable_const _).sub (hi₂.const_mul _)) (hi.const_mul _),
    integral_sub (integrable_const _) (hi₂.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_integral_swap hF]

private theorem tail_integral_with_atom (D : Trial) {a : Level} (ha : a < 1) (F : Level → ℝ)
    (hi : IntegrableOn F (Ioo a 1) (freeMeasure D)) :
    (∫ q in Ioi a, F q ∂freeMeasure D) =
      (∫ q in Ioo a 1, F q ∂freeMeasure D) +
      (1 - (D.profile.val : Measure Level).real (Iio 1)) * F 1 := by
  let ν := freeMeasure D
  have : IsFiniteMeasure (freeMeasure D) :=
    inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
  have : IsFiniteMeasure ν := ‹IsFiniteMeasure (freeMeasure D)›
  have hset : Ioi a = Ioo a 1 ∪ ({1} : Set Level) := by
    ext q
    constructor
    · intro h
      rcases (show q ≤ 1 from q.property.2).lt_or_eq with hq | hq
      · exact Or.inl ⟨h, hq⟩
      · exact Or.inr hq
    · rintro (h | h)
      · exact h.1
      · exact (show q = 1 from h) ▸ ha
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hmass := QuantitativeFollowup.parisiFreeMeasure_real_Ioi D.profile.val D.s hs D.profile.property a
  change ν.real (Ioi a) = 1 - cdf D a at hmass
  have hdis : Disjoint (Ioo a 1) ({1} : Set Level) := by simp
  rw [hset, measureReal_union hdis (measurableSet_singleton _)] at hmass
  have htop : ν.real {1} = 1 - (D.profile.val : Measure Level).real (Iio 1) := by
    rw [leftMass_eq_cdf_add_open D ha]
    change ν.real {1} = 1 - (cdf D a + ν.real (Ioo a 1))
    linarith only [hmass]
  rw [hset, setIntegral_union hdis (measurableSet_singleton _) hi (integrableOn_singleton (by finiteness)),
    integral_singleton, smul_eq_mul]
  exact congrArg (fun t => (∫ q in Ioo a 1, F q ∂ν) + t * F 1) htop

set_option maxHeartbeats 350000 in
public theorem bondHessianOfTowerV4 (D : Trial) {m : ℕ} (e : Edge m) (R : CascadeRow m) (hR : ∀ j, Monotone (R.clock j))
    (hμ : R.μ = D.profile.val) (hs₀ : R.s = D.s) (g : Couplings m)
    (a : Level) (ha : a < 1) (x : Fin m → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R e t
    let U := fun q y t => rowPotential (R' t) g q y
    let M := fun t q y => sourceConditionalMean (R' t) g q y (bondEdgeFeatureV4 e)
    let Y := fun w q => edgeField R a x w q
    let K := fun b => freshEdge (R' u) g a b x
    (∀ t q y, deriv (U q y) t = M t q y) →
    IsProbabilityMeasure (K 1) →
    (∀ q ∈ Ioo a 1, ∀ φ : (Fin m → ℝ) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
      (∫ w, φ (Y w q) * M u 1 (Y w 1) ∂K 1) = ∫ w, φ (Y w q) * M u q (Y w q) ∂K q) →
    HasDerivAt (deriv (U a x))
      (1 - cdf D a * (M u a x)^2 -
        ∫ r in Ioi a, sourceFutureSquare (R' u) g a r x (bondEdgeFeatureV4 e) ∂freeMeasure D) u := by
  intro R' U M Y K hmean hnorm htower
  have : IsProbabilityMeasure (K 1) := hnorm
  have : IsFiniteMeasure (freeMeasure D) :=
    inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
  let d := fun q y => deriv (U q y) u
  let z := fun w q => d q (Y w q)
  let τ := (freeMeasure D).restrict (Ioo a 1)
  let F := fun q => sourceFutureSquare (R' u) g a q x (bondEdgeFeatureV4 e)
  let p := cdf D a
  let l := (D.profile.val : Measure Level).real (Iio 1)
  have hj q y := bondLineBoundsV4 e R hR g q y u
  have hm : Measurable (fun v : Level × (Fin m → ℝ) => d v.1 v.2) :=
    measurableBondGradientV4 e R hR g u
  have hY : Measurable (Function.uncurry Y) :=
    measurable_edgeField R hR measurable_const measurable_snd measurable_const measurable_fst
  have hz : Measurable (Function.uncurry z) :=
    hm.comp (f := fun v : VectorBrownianSample m × Level => (v.2, Y v.1 v.2))
      (measurable_snd.prodMk hY)
  have hb (w) (q) : |z w q| ≤ 1 := (hj q (Y w q)).2.1
  have hF q : F q = ∫ w, (z w q)^2 ∂K q := by
    change (∫ w, (M u q (Y w q))^2 ∂K q) = _
    apply integral_congr_ae
    exact .of_forall fun w => congrArg (· ^ 2) (hmean u q _).symm
  have ht q (hq : q ∈ Ioo a 1) : (∫ w, z w q * z w 1 ∂K 1) = F q := by
    have hq' : Measurable (d q) := hm.comp (f := fun y => (q,y)) (measurable_const.prodMk measurable_id)
    calc
      _ = ∫ w, d q (Y w q) * M u 1 (Y w 1) ∂K 1 :=
        integral_congr_ae (.of_forall fun w => congrArg (d q (Y w q) * ·) (hmean u 1 (Y w 1)))
      _ = ∫ w, d q (Y w q) * M u q (Y w q) ∂K q :=
        htower q hq (d q) hq' (fun y => (hj q y).2.1)
      _ = ∫ w, (z w q)^2 ∂K q := integral_congr_ae (.of_forall fun w => by
        change d q (Y w q) * M u q (Y w q) = (d q (Y w q))^2
        rw [← hmean u q (Y w q), sq])
      _ = F q := (hF q).symm
  have hi : IntegrableOn F (Ioo a 1) (freeMeasure D) := by
    have hm1 : Measurable (fun w => z w 1) := hz.comp (f := fun w => (w,1)) (measurable_id.prodMk measurable_const)
    have hp : Integrable (fun v : VectorBrownianSample m × Level =>
        z v.1 v.2 * z v.1 1) ((K 1).prod τ) := Integrable.of_bound
      (hz.mul (hm1.comp measurable_fst)).aestronglyMeasurable 1 (.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [one_mul] using mul_le_mul (hb v.1 v.2) (hb v.1 1) (abs_nonneg _) zero_le_one)
    apply hp.integral_prod_right.congr
    exact (ae_restrict_mem measurableSet_Ioo).mono ht
  have hlast (y) : deriv (deriv (U 1 y)) u = 1 - (d 1 y)^2 := by
    obtain ⟨_, _, hlo, hhi⟩ := bondLineSharpV4 e R hR g 1 y u
    have htop : Paper.parisiCDF R.μ ((1 : Level) : ℝ) = 1 :=
      Paper.parisiCDF_eq_one_of_one_le R.μ le_rfl
    rw [htop, one_mul] at hlo
    exact le_antisymm hhi hlo
  have hfirst : (∫ w, z w 1 ∂K 1) = M u a x := by
    rw [show M u a x = _ from sourceConditionalMean_eq_endpointIntegral (R' u) hR g a x _]
    apply integral_congr_ae
    exact .of_forall fun w => hmean u 1 (Y w 1)
  have hs := bondConditionalMeanDerivativeV4 e R hR g a x u
  rw [show deriv (U a x) = fun t => M t a x from funext fun t => hmean t a x]
  apply hs.congr_deriv
  have hstart (w) : z w a = M u a x :=
    (congrArg (d a) (edgeField_at_start R a x w)).trans (hmean u a x)
  have hid : (∫ w, edgeAction R a 1 (z w) * z w 1 + deriv (deriv (U 1 (Y w 1))) u ∂K 1) =
      ∫ w, (l*z w 1 - p*M u a x - ∫ q, z w q ∂τ) * z w 1 + (1 - (z w 1)^2) ∂K 1 := by
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    change edgeAction R a 1 (z w) * z w 1 + deriv (deriv (U 1 (Y w 1))) u =
      (l*z w 1 - p*M u a x - ∫ q, z w q ∂τ) * z w 1 + (1 - (z w 1)^2)
    rw [hlast (Y w 1)]
    simp only [edgeAction, ite_eq_right ha.ne, hstart, hμ, hs₀]
    rfl
  change (∫ w, edgeAction R a 1 (z w) * z w 1 + deriv (deriv (U 1 (Y w 1))) u ∂K 1) =
    1 - p * (M u a x)^2 - ∫ r in Ioi a, F r ∂freeMeasure D
  rw [hid, integrated_terminal_score (K 1) τ z hz hb l p (M u a x), hfirst, ← hF,
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono ht), tail_integral_with_atom D ha F hi]
  dsimp only [l, τ]
  ring

public theorem incidentBond_hessian_of_tower (D : Trial) (color : Fin 2)
    (i : Fin (D.N-1)) (R : CascadeRow ((D.N-1)+2)) (hR : ∀ j, Monotone (R.clock j))
    (hμ : R.μ = D.profile.val) (hs₀ : R.s = D.s) (g : Couplings ((D.N-1)+2))
    (a : Level) (ha : a < 1) (x : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    let R' := fun t => rowBondPerturbation R (sourceEdge D color i) t
    let U := fun q y t => rowPotential (R' t) g q y
    let M := fun t q y => sourceConditionalMean (R' t) g q y (sourceIncidentFeature D color i)
    let Y := fun w q => edgeField R a x w q
    let K := fun b => freshEdge (R' u) g a b x
    (∀ t q y, deriv (U q y) t = M t q y) →
    IsProbabilityMeasure (K 1) →
    (∀ q ∈ Ioo a 1, ∀ φ : (Fin ((D.N-1)+2) → ℝ) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
      (∫ w, φ (Y w q) * M u 1 (Y w 1) ∂K 1) = ∫ w, φ (Y w q) * M u q (Y w q) ∂K q) →
    HasDerivAt (deriv (U a x))
      (1 - cdf D a * (M u a x)^2 -
        ∫ r in Ioi a, sourceFutureSquare (R' u) g a r x (sourceIncidentFeature D color i) ∂freeMeasure D) u :=
  bondHessianOfTowerV4 D (sourceEdge D color i) R hR hμ hs₀ g a ha x u

end SKUpper.Marked.IncidentAnalysis
