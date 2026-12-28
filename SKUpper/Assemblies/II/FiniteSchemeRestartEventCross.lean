module
public import QuantitativePaper.VectorSpinOffsetDirections
public import QuantitativePaper.VectorFutureCovarianceKernels
public import Paper.ParisiSchemeMeasure
public import QuantitativePaper.VectorRestartFiniteCellBackward
public import QuantitativePaper.FiniteLinearObservableJets
public import QuantitativePaper.VectorTerminalLinear
public import QuantitativePaper.VectorConditionalLaw
public import QuantitativeFollowup.SupportingNativeConditionalHessianIntegralSquareCell
public import QuantitativePaper.VectorItoIncrementBounds
public import QuantitativePaper.VectorAdditiveBounds
public import QuantitativePaper.VectorJointResponseSampleTest
public import QuantitativePaper.VectorJointResponseIntervalPast
public import QuantitativePaper.VectorJointResponseSquareTest
public import FourPapersCommon.BoundedConditionalPairing
public import FourPapersCommon.DerivativeInterpolation
public import FourPapersCommon.BoundedTimeInterval
public import FourPapersCommon.NonnegativeTimeTranslation
public import QuantitativePaper.FiniteGeneratorBounds
public import FRSB.MartingaleCrossSum
public import QuantitativePaper.VectorProfilePosteriorMomentLaw
public import QuantitativePaper.VectorNoiseRestartConditional
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import QuantitativePaper.VectorRestartGridPathLaw
public import QuantitativePaper.VectorFiniteFuturePairing
public import QuantitativePaper.VectorClampedScheme
public import QuantitativePaper.VectorHessianComparison
public import SKUpper.Assemblies.II.ArbitraryFiniteSKRestart

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set QuantitativePaper FourPapersCommon OverlapPaper
open SpinGlass SpinGlass.Targets
open scoped NNReal BigOperators

namespace SKUpper

set_option maxHeartbeats 1600000

def finiteRestartEventCrossCovariance {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (b d : QuantitativePaper.Configuration n → ℝ) (j : ℕ) (x : VectorState n) : ℝ :=
  vectorConditionalCrossCovariance s β t x.1 (fun _ => 0) b d j 0 x.2

private theorem finiteRestartEventCrossCovariance_measurable {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (b d : QuantitativePaper.Configuration n → ℝ) (j : ℕ) :
    Measurable (finiteRestartEventCrossCovariance s β t b d j) := by
  unfold finiteRestartEventCrossCovariance vectorConditionalCrossCovariance
  exact (measurable_vectorConditionalMean_state_zero s β t _ j).sub
    ((measurable_vectorConditionalMean_state_zero s β t b j).mul
      (measurable_vectorConditionalMean_state_zero s β t d j))

private theorem finiteRestartEventCrossCovariance_abs_le {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (b d : QuantitativePaper.Configuration n → ℝ) (hb : ∀ σ, |b σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (j : ℕ) (x : VectorState n) : |finiteRestartEventCrossCovariance s β t b d j x| ≤ 2 := by
  have hbd (σ : QuantitativePaper.Configuration n) : |b σ * d σ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hb σ) (hd σ) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  let B := vectorConditionalMean s β t x.1 (fun _ => 0) b j 0 x.2
  let D := vectorConditionalMean s β t x.1 (fun _ => 0) d j 0 x.2
  let W := vectorConditionalMean s β t x.1 (fun _ => 0) (fun σ => b σ * d σ) j 0 x.2
  have hB : |B| ≤ 1 := abs_vectorConditionalMean_le s β t x.1 (fun _ => 0) b 1 hb j 0 x.2
  have hD : |D| ≤ 1 := abs_vectorConditionalMean_le s β t x.1 (fun _ => 0) d 1 hd j 0 x.2
  have hW : |W| ≤ 1 := abs_vectorConditionalMean_le s β t x.1 (fun _ => 0) _ 1 hbd j 0 x.2
  have hprod : |B * D| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hB hD (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  change |W - B * D| ≤ 2
  have htri : |W - B * D| ≤ |W| + |B * D| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le W 0 (B * D)
  exact htri.trans (by linarith)

def finiteRestartEventFutureCrossCovariance {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (b d : QuantitativePaper.Configuration n → ℝ) (j : ℕ) (x : VectorState n) : ℝ :=
  ∑ p ∈ Finset.range j, (observableDepthMass s p - observableDepthMass s (p + 1)) *
    sourceKernelExpectation (fun u => vectorDepthKernel s β t (p + u)) (j - p)
      (finiteRestartEventCrossCovariance s β t b d p) x

private theorem finiteRestartEventFutureCrossCovariance_step {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (b d : QuantitativePaper.Configuration n → ℝ) (hb : ∀ σ, |b σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (j : ℕ) (x : VectorState n) :
    finiteRestartEventFutureCrossCovariance s β t b d (j + 1) x =
      ∫ y, (observableDepthMass s j - observableDepthMass s (j + 1)) *
        finiteRestartEventCrossCovariance s β t b d j y +
          finiteRestartEventFutureCrossCovariance s β t b d j y
        ∂vectorDepthKernel s β t j x := by
  let K := vectorDepthKernel (n := n) s β t
  let C := finiteRestartEventCrossCovariance s β t b d
  let m := observableDepthMass s
  let T := fun p y => sourceKernelExpectation (fun u => K (p + u)) (j - p) (C p) y
  have hCm (p : ℕ) : Measurable (C p) := finiteRestartEventCrossCovariance_measurable s β t b d p
  have hCb (p : ℕ) (y : VectorState n) : |C p y| ≤ 2 :=
    finiteRestartEventCrossCovariance_abs_le s β t b d hb hd p y
  have hT (p : ℕ) : Measurable (T p) :=
    sourceKernelExpectation_measurable _ _ (hCm p) _
  have hbT (p : ℕ) (y) : |T p y| ≤ 2 :=
    sourceKernelExpectation_abs_le _ (fun _ => inferInstance) _ (hCm p) _ (by norm_num)
      (hCb p) _ y
  have hi (p : ℕ) : Integrable (fun y => (m p - m (p+1)) * T p y) (K j x) :=
    (source_bounded_integrable _ _ (hT p) _ (hbT p)).const_mul _
  have hCj : Integrable (fun y => (m j - m (j+1)) * C j y) (K j x) :=
    (source_bounded_integrable _ _ (hCm j) _ (hCb j)).const_mul _
  have hSum : Integrable (fun y => ∑ p ∈ Finset.range j, (m p - m (p+1)) * T p y) (K j x) :=
    integrable_finsetSum _ (fun p _ => hi p)
  change (∑ p ∈ Finset.range (j+1), (m p - m (p+1)) *
    sourceKernelExpectation (fun u => K (p+u)) (j+1-p) (C p) x) =
      ∫ y, (m j - m (j+1)) * C j y + ∑ p ∈ Finset.range j, (m p - m (p+1)) * T p y ∂K j x
  rw [integral_add hCj hSum, integral_const_mul, integral_finsetSum _ (fun p _ => hi p),
    Finset.sum_range_succ]
  have hlast : sourceKernelExpectation (fun u => K (j+u)) (j+1-j) (C j) x = ∫ y, C j y ∂K j x := by
    simp only [show j+1-j=1 by omega, sourceKernelExpectation, add_zero]
  rw [hlast, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_const_mul]
  have hj : j+1-p=(j-p)+1 := by have := Finset.mem_range.mp hp; omega
  have hpj : p+(j-p)=j := by have := Finset.mem_range.mp hp; omega
  simp only [hj, sourceKernelExpectation, hpj, T]

theorem finiteRestartEventCrossResponse_eq_covarianceSum {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (b d : QuantitativePaper.Configuration n → ℝ) (hb : ∀ σ, |b σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (j : ℕ) (x : VectorState n) :
    vectorObservableCrossResponse s β t x.1 b d j 0 x.2 =
      observableDepthMass s j * finiteRestartEventCrossCovariance s β t b d j x +
        finiteRestartEventFutureCrossCovariance s β t b d j x := by
  induction j generalizing x with
  | zero =>
    simp [finiteRestartEventFutureCrossCovariance, finiteRestartEventCrossCovariance,
      observableDepthMass, vectorObservableCrossResponse, vectorConditionalCrossCovariance,
      vectorConditionalMean, terminalCovariance]
  | succ j ih =>
    have hdef := vectorObservableCrossResponse_defect_step s β t x.1 b d hb hd j x.2
    have hEq :
        (fun z => vectorObservableCrossResponse s β t x.1 b d j 0 z -
          s.m (k+1-j) * vectorConditionalCrossCovariance s β t x.1 (fun _ => 0) b d j 0 z) =
        fun z => (observableDepthMass s j - observableDepthMass s (j+1)) *
          finiteRestartEventCrossCovariance s β t b d j (x.1,z) +
            finiteRestartEventFutureCrossCovariance s β t b d j (x.1,z) := by
      funext z
      have h := ih (x.1,z)
      dsimp only [Prod.fst, Prod.snd] at h
      rw [h, observableDepthMass_succ]
      unfold finiteRestartEventCrossCovariance
      ring
    rw [hEq] at hdef
    let F := fun y : VectorState n => (observableDepthMass s j - observableDepthMass s (j+1)) *
      finiteRestartEventCrossCovariance s β t b d j y +
        finiteRestartEventFutureCrossCovariance s β t b d j y
    have hF : Measurable F := by
      unfold F finiteRestartEventFutureCrossCovariance
      refine ((finiteRestartEventCrossCovariance_measurable s β t b d j).const_mul _).add ?_
      exact Finset.measurable_sum _ (fun p _ => (sourceKernelExpectation_measurable _ _
        (finiteRestartEventCrossCovariance_measurable s β t b d p) _).const_mul _)
    have hK : (∫ y, F y ∂vectorDepthKernel s β t j x) =
        vectorStepResponse ((1-t)*(β^2*(s.q (k+2-j)-s.q (k+1-j)))) (s.m (k+1-j))
          (vectorRecursion s β t x.1 j) (fun z => F (x.1,z)) x.2 := by
      rw [vectorDepthKernel, integral_vectorStateKernel_response _ (measurable_vectorRecursion s β t j)
        (Real.sqrt (n:ℝ)).toNNReal (fun p => vectorRecursion_lipschitz s β t p j) F hF]
    have hf := finiteRestartEventFutureCrossCovariance_step s β t b d hb hd j x
    rw [observableDepthMass_succ]
    change vectorObservableCrossResponse s β t x.1 b d (j+1) 0 x.2 =
      s.m (k+1-j) * vectorConditionalCrossCovariance s β t x.1 (fun _ => 0) b d (j+1) 0 x.2 + _
    exact (sub_eq_iff_eq_add.mp (hdef.trans (hK.symm.trans hf.symm))).trans (add_comm _ _)

theorem hasDerivAt_finiteRestartConstantEvent_coordinate {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (p : Couplings n × ℝ) (x : Field n) (i : Fin n) (node : ℕ)
    (selected : QuantitativePaper.Configuration n → Bool) :
    let b := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ i)
    let d := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    let j := k + 2 - node
    HasDerivAt (fun y : ℝ => vectorBackwardMean s β t d node (p, x + y • EuclideanSpace.single i 1))
      (observableDepthMass s j * finiteRestartEventCrossCovariance s β t b d j (p,x) +
        finiteRestartEventFutureCrossCovariance s β t b d j (p,x)) 0 := by
  let b := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ i)
  let d := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
  let j := k + 2 - node
  have hb (σ) : |b σ| ≤ 1 := by simp [b]
  have hd (σ) : |d σ| ≤ 1 := by by_cases h : selected σ = true <;> simp [d, h]
  have hbq : vectorTerminalExponent n β t (0 : Couplings n × ℝ) (EuclideanSpace.single i 1) = b := by
    funext σ
    simp [vectorTerminalExponent, energy, Paper.skHamiltonian, fieldDot, b]
  have hline (y : ℝ) :
      vectorConditionalMean s β t p b d j y x =
        vectorBackwardMean s β t d node (p, x + y • EuclideanSpace.single i 1) := by
    have h := vectorConditionalMean_joint_line s β t p (0 : Couplings n × ℝ) x
      (EuclideanSpace.single i 1) d j y
    rw [hbq, smul_zero, add_zero] at h
    exact h
  have hder := hasDerivAt_vectorConditionalMean_offset s β t p b d 1 1
    (by simpa using hb) (by simpa using hd) j 0 x
  rw [show (fun y => vectorConditionalMean s β t p b d j y x) =
    (fun y => vectorBackwardMean s β t d node (p, x + y • EuclideanSpace.single i 1)) from funext hline] at hder
  have hscore : vectorObservableCrossResponse s β t p b d j 0 x =
      observableDepthMass s j * finiteRestartEventCrossCovariance s β t b d j (p,x) +
        finiteRestartEventFutureCrossCovariance s β t b d j (p,x) :=
    finiteRestartEventCrossResponse_eq_covarianceSum s β t b d hb hd j (p,x)
  rw [hscore] at hder
  exact hder

theorem finiteRestartEventDepth_rightCDF_and_strictFuture {k : ℕ} (s : RSBScheme k)
    (node : ℕ) (hnode : node ≤ k + 1) (hgap : s.q node < s.q (node + 1)) :
    observableDepthMass s (k + 2 - node) = Paper.parisiCDF (Paper.parisiSchemeMeasure s) (s.q node) ∧
    ∀ p ∈ Finset.range (k + 2 - node), s.q node < s.q (k + 2 - p) := by
  constructor
  · rw [observableDepthMass, ite_eq_right (by omega : k + 2 - node ≠ 0),
      Paper.parisiCDF_scheme_cell s hnode ⟨le_rfl, hgap⟩]
    congr 1
    omega
  · intro p hp
    have hp' := Finset.mem_range.mp hp
    exact hgap.trans_le (s.q_mono' (k + 2 - p) (by omega) (node + 1) (by omega))

end SKUpper

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon StochasticCalculus
open scoped NNReal BigOperators

namespace SKUpper

set_option maxHeartbeats 1200000

def finiteGridRestartResponse {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (i : ℕ)
    (G : VectorParameter n → ℝ) (r : ℝ≥0) : Field n → ℝ :=
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  vectorStepResponse (((1-t)*β^2)*((s.q (i+1)-(q:ℝ))-(r:ℝ))) (s.m i)
    (vectorRecursion s β t p (vectorDyadicIndex j+2-i)) (fun y => G (p,y))

theorem finiteGridRestart_cell_square_past {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (i : ℕ) (hi : i ≤ vectorDyadicIndex j+2)
    {G : VectorParameter n → ℝ} (hG : VectorBoundedC3 G)
    (a b : ℝ≥0) (hab : a ≤ b)
    (ha : (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i ≤ (q:ℝ)+(a:ℝ))
    (hb : (q:ℝ)+(b:ℝ) < (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (i+1))
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n a] Z) (C : ℝ≥0) (hC : ∀ w, ‖Z w‖ ≤ C) :
    let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
    let X := vectorRestartState ν β t ht.le q p x
    let R := finiteGridRestartResponse μ j β t q p i G
    Integrable (fun w => Z w * ((R b (X b w))^2 - (R a (X a w))^2))
      (vectorDisorderBrownianMeasure n) ∧
    (∫ w, Z w * ((R b (X b w))^2 - (R a (X a w))^2) ∂vectorDisorderBrownianMeasure n) =
      ∫ w, (∫ r in Ioc a b, Z w * (((1-t)*β^2) * ∑ l : Fin n,
        (fderiv ℝ (R r) (X r w) (EuclideanSpace.single l 1))^2)
        ∂nonnegativeLebesgueMeasure) ∂vectorDisorderBrownianMeasure n := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let X := vectorRestartState ν β t ht.le q p x
  let c : ℝ := (1-t)*β^2
  let Q : ℝ := s.q (i+1)-(q:ℝ)
  let d := vectorAdditiveDrift (vectorRestartDriftData ν β t ht.le q p)
    (Real.sqrt c) x (vectorRestartHorizon q)
  let F : VectorParameter n → ℝ := fun y => vectorRecursion s β t p (vectorDyadicIndex j+2-i) y.2
  let G₀ : VectorParameter n → ℝ := fun y => G (p,y.2)
  let R := finiteGridRestartResponse μ j β t q p i G
  let data : VectorJointResponseTestData F G₀ :=
    ((vectorRecursionJointResponseData s β t (vectorDyadicIndex j+2-i) hG).fieldData p).fixedParameter
  have hc : 0 < c := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ)
  have hbQ : (b:ℝ) < Q := by dsimp only [Q,s]; linarith
  have hIto : VectorItoCharacteristics X d (Real.sqrt c) :=
    vectorItoCharacteristics_vectorRestartState ν β t ht.le q p x
  have h := native_jointResponse_square_interval_past data (m := s.m i) hIto
    (Real.sq_sqrt hc.le) hc a b hab hbQ Z hZ C hC
  change Integrable (fun w => Z w * ((R b (X b w))^2 - (R a (X a w))^2))
      (vectorDisorderBrownianMeasure n) ∧ _
  refine ⟨h.1, h.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with w
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr₁ : (a:ℝ) < r := hr.1
  have hr₂ : (r:ℝ) ≤ b := hr.2
  have hrCell : (q:ℝ)+(r:ℝ) ∈ Ioo (s.q i) (s.q (i+1)) := ⟨by linarith, by linarith⟩
  have hvar : Q-(r:ℝ) = s.q (i+1)-((q:ℝ)+(r:ℝ)) := by dsimp only [Q]; ring
  have hd : d r w = c • (s.m i • gradient
      (vectorColeHopfStep (c*(Q-r)) (s.m i) (fun y => F (w.1,y))) (X r w)) := by
    rw [hvar]
    exact vectorRestart_grid_cell_drift μ j β t ht.le q p x i hi r hrCell w
  rw [native_jointResponse_square_source_drift_cancellation F G₀ (s.m i) c Q X d r w hd]
  rfl

theorem boundedC3_vectorBackwardMean {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (v : QuantitativePaper.Configuration n → ℝ) (i : ℕ) : Nonempty (VectorBoundedC3 (vectorBackwardMean s β t v i)) := by
  let G := finiteLinearObservable (vectorTerminalLinear n β t) v
  have hG : BoundedJets G := boundedJets_finiteLinearObservable _ _
  choose B hB hb using hG.2
  let data : VectorBoundedC3 G := ⟨hG.1.of_le (by simp), B, hB, fun l _ => hb l⟩
  have he (l : ℕ) : vectorJointObservableRecursion s β t G l =
      fun x => vectorConditionalMean s β t x.1 (fun _ => 0) v l 0 x.2 := by
    induction l with
    | zero =>
      funext x
      simp only [vectorJointObservableRecursion, vectorConditionalMean, G,
        finiteLinearObservable, vectorTerminalLinear_apply]
      congr 1
      funext σ
      simp [terminalTilt]
    | succ l ih =>
      funext x
      simp only [vectorJointObservableRecursion, ih, vectorJointResponse,
        vectorConditionalMean, vectorPerturbedRecursion_zero]
  unfold vectorBackwardMean
  rw [← he]
  exact boundedC3_vectorJointObservableRecursion s β t data _

def finiteGridRestartSpinMean {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (i : ℕ)
    (v : QuantitativePaper.Configuration n → ℝ) (r : ℝ≥0) : Field n → ℝ :=
  finiteGridRestartResponse μ j β t q p i
    (vectorBackwardMean (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t v (i+1)) r

theorem finiteGridRestart_cell_spin_square_past {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (i : ℕ) (hi : i ≤ vectorDyadicIndex j+2)
    (v : QuantitativePaper.Configuration n → ℝ) (a b : ℝ≥0) (hab : a ≤ b)
    (ha : (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i ≤ (q:ℝ)+(a:ℝ))
    (hb : (q:ℝ)+(b:ℝ) < (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (i+1))
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n a] Z) (C : ℝ≥0) (hC : ∀ w, ‖Z w‖ ≤ C) :
    let X := vectorRestartState (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le q p x
    let R := finiteGridRestartSpinMean μ j β t q p i v
    Integrable (fun w => Z w * ((R b (X b w))^2 - (R a (X a w))^2))
      (vectorDisorderBrownianMeasure n) ∧
    (∫ w, Z w * ((R b (X b w))^2 - (R a (X a w))^2) ∂vectorDisorderBrownianMeasure n) =
      ∫ w, (∫ r in Ioc a b, Z w * (((1-t)*β^2) * ∑ l : Fin n,
        (fderiv ℝ (R r) (X r w) (EuclideanSpace.single l 1))^2)
        ∂nonnegativeLebesgueMeasure) ∂vectorDisorderBrownianMeasure n := by
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean
    (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t v (i+1)
  exact finiteGridRestart_cell_square_past μ j β t hβ ht q p x i hi hG a b hab ha hb Z hZ C hC

end SKUpper

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper FourPapersCommon
open scoped NNReal BigOperators Topology
open StochasticCalculus

namespace SKUpper

set_option maxHeartbeats 900000

theorem integral_wiener_CLM_coordinate_cross {n : ℕ} (a b : ℝ≥0) (hab : a ≤ b)
    (L : VectorDisorderBrownianSample n → Field n →L[ℝ] ℝ)
    (hL : Measurable[vectorBrownianFiltration n a] L)
    (hLi : Integrable L (vectorDisorderBrownianMeasure n)) (i : Fin n) :
    let W := disorderVectorBrownianIncrement (n := n) a b
    Integrable (fun ω => L ω (W ω) * W ω i) (vectorDisorderBrownianMeasure n) ∧
    (∫ ω, L ω (W ω) * W ω i ∂vectorDisorderBrownianMeasure n) =
      ((b:ℝ)-(a:ℝ)) * ∫ ω, L ω (EuclideanSpace.single i 1) ∂vectorDisorderBrownianMeasure n := by
  classical
  let P := vectorDisorderBrownianMeasure n
  let W := disorderVectorBrownianIncrement (n := n) a b
  let A := fun l ω => L ω (EuclideanSpace.single l 1)
  have hA (l : Fin n) : Measurable[vectorBrownianFiltration n a] (A l) :=
    ((ContinuousLinearMap.apply ℝ ℝ) (EuclideanSpace.single l 1)).continuous.measurable.comp hL
  have hAi (l : Fin n) : Integrable (A l) P := hLi.apply_continuousLinearMap _
  have hI (l : Fin n) : Integrable (fun ω => A l ω * (W ω l * W ω i)) P :=
    integrable_known_mul_increment_coordinates a b hab (A l) (hA l) (hAi l) l i
  have hsum : (fun ω => L ω (W ω) * W ω i) =
      fun ω => ∑ l : Fin n, A l ω * (W ω l * W ω i) := by
    funext ω
    rw [vector_linear_apply_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  change Integrable (fun ω => L ω (W ω) * W ω i) P ∧ _
  refine ⟨hsum ▸ integrable_finsetSum _ (fun l _ => hI l), ?_⟩
  change (∫ ω, L ω (W ω) * W ω i ∂P) = _
  rw [hsum, integral_finsetSum _ (fun l _ => hI l)]
  simp_rw [W, P, integral_known_mul_increment_coordinates a b hab _ (hA _) (hAi _)]
  simp [A, mul_comm]

theorem wiener_coordinate_cross_error {n : ℕ} (a b : ℝ≥0) (hab : a ≤ b)
    (L : VectorDisorderBrownianSample n → Field n →L[ℝ] ℝ)
    (hL : Measurable[vectorBrownianFiltration n a] L)
    (hLi : Integrable L (vectorDisorderBrownianMeasure n))
    (V : VectorDisorderBrownianSample n → ℝ) (hV : Measurable V) (i : Fin n)
    (K : ℝ) (hK : 0 ≤ K)
    (hRem : ∀ ω, ‖V ω - L ω (disorderVectorBrownianIncrement (n := n) a b ω)‖ ≤
      K*(((b:ℝ)-(a:ℝ)) + ‖disorderVectorBrownianIncrement a b ω‖^2)) :
    let W := disorderVectorBrownianIncrement (n := n) a b
    let Δ : ℝ := (b:ℝ)-(a:ℝ)
    let P := vectorDisorderBrownianMeasure n
    Integrable (fun ω => V ω * W ω i) P ∧
    ‖(∫ ω, V ω * W ω i ∂P) - Δ * ∫ ω, L ω (EuclideanSpace.single i 1) ∂P‖ ≤
      K*(Δ * Real.sqrt Δ * vectorGaussianNormMoment n 1 +
        Real.sqrt Δ ^ 3 * vectorGaussianNormMoment n 3) := by
  let P := vectorDisorderBrownianMeasure n
  let W := disorderVectorBrownianIncrement (n := n) a b
  let Δ : ℝ := (b:ℝ)-(a:ℝ)
  let E := fun ω => (V ω - L ω (W ω)) * W ω i
  have h1 : Integrable (fun ω => ‖W ω‖) P := by
    simpa only [W, P, pow_one] using integrable_disorderVectorBrownianIncrement_norm_pow (n := n) a b hab 1
  have h3 : Integrable (fun ω => ‖W ω‖^3) P :=
    integrable_disorderVectorBrownianIncrement_norm_pow (n := n) a b hab 3
  have hDom : Integrable (fun ω => K*(Δ*‖W ω‖+‖W ω‖^3)) P :=
    ((h1.const_mul Δ).add h3).const_mul K
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (show (a:ℝ) ≤ b from hab)
  have hW : Measurable W := measurable_disorderVectorBrownianIncrement a b
  have hLm : Measurable L := hL.mono ((vectorBrownianFiltration n).le a) le_rfl
  have hEval : Measurable (fun z : (Field n →L[ℝ] ℝ) × Field n => z.1 z.2) := by fun_prop
  have hE : Measurable E := (hV.sub (hEval.comp (hLm.prodMk hW))).mul
    ((EuclideanSpace.proj i).continuous.measurable.comp hW)
  have hEB (ω : VectorDisorderBrownianSample n) : ‖E ω‖ ≤ K*(Δ*‖W ω‖+‖W ω‖^3) := by
    have hi : ‖W ω i‖ ≤ ‖W ω‖ := PiLp.norm_apply_le (W ω) i
    rw [show E ω = (V ω - L ω (W ω))*W ω i by rfl, norm_mul]
    refine (mul_le_mul (hRem ω) hi (norm_nonneg _) (mul_nonneg hK (add_nonneg hΔ (sq_nonneg _)))).trans_eq ?_
    ring
  have hEi : Integrable E P := hDom.mono' hE.aestronglyMeasurable (.of_forall hEB)
  have hc := integral_wiener_CLM_coordinate_cross a b hab L hL hLi i
  change Integrable (fun ω => L ω (W ω)*W ω i) P ∧ _ at hc
  have he : (fun ω => V ω * W ω i) = E + fun ω => L ω (W ω)*W ω i := by
    funext ω
    simp only [Pi.add_apply, E]
    ring
  change Integrable (fun ω => V ω * W ω i) P ∧ _
  refine ⟨he ▸ hEi.add hc.1, ?_⟩
  dsimp only
  change ‖(∫ ω, V ω * W ω i ∂P) - Δ * (∫ ω, L ω (EuclideanSpace.single i 1) ∂P)‖ ≤ _
  have hcEq : (∫ ω, L ω (W ω)*W ω i ∂P) = Δ * (∫ ω, L ω (EuclideanSpace.single i 1) ∂P) := hc.2
  rw [he]
  change ‖(∫ ω, E ω + L ω (W ω)*W ω i ∂P) - Δ * (∫ ω, L ω (EuclideanSpace.single i 1) ∂P)‖ ≤ _
  rw [integral_add hEi hc.1, ← hcEq, add_sub_cancel_right]
  have hnorm := norm_integral_le_of_norm_le hDom (.of_forall hEB)
  refine hnorm.trans_eq ?_
  have hsum := integral_add (h1.const_mul Δ) h3
  have hm₁ := integral_disorderVectorBrownianIncrement_norm_pow (n := n) a b hab 1
  have hm₃ := integral_disorderVectorBrownianIncrement_norm_pow (n := n) a b hab 3
  change (∫ ω, ‖W ω‖ ^ 1 ∂P) = Real.sqrt Δ ^ 1 * _ at hm₁
  change (∫ ω, ‖W ω‖ ^ 3 ∂P) = Real.sqrt Δ ^ 3 * _ at hm₃
  simp only [pow_one] at hm₁
  rw [integral_const_mul]
  change K*(∫ ω, Δ*‖W ω‖+‖W ω‖^3 ∂P) = _
  rw [hsum, integral_const_mul, hm₁, hm₃]
  ring

private theorem timeFTC_increment_bound {n : ℕ} {T : ℝ≥0}
    (f : TimeFTCData (VectorDisorderBrownianSample n) (Field n) T)
    (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (ω : VectorDisorderBrownianSample n) (z : Field n) :
    ‖f.f b ω z - f.f a ω z‖ ≤ f.bound * ((b:ℝ)-(a:ℝ)) := by
  let w : ℝ≥0 → VectorDisorderBrownianSample n → ℝ :=
    fun r u => if r ∈ Ioc a b then f.ft r u z else 0
  have hW (r : ℝ≥0) (u : VectorDisorderBrownianSample n) : ‖w r u‖ ≤ f.bound := by
    by_cases hr : r ∈ Ioc a b
    · rw [show w r u = f.ft r u z from ite_eq_left hr]
      exact f.ft_bound r ⟨r.coe_nonneg, show (r:ℝ) ≤ T from hr.2.trans hb⟩ u z
    · rw [show w r u = 0 from ite_eq_right hr, norm_zero]
      exact f.bound.coe_nonneg
  have he : (∫ r in Ioc a b, f.ft r ω z ∂nonnegativeLebesgueMeasure) =
      ∫ r in Ioc a b, w r ω ∂nonnegativeLebesgueMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (ite_eq_left hr).symm
  rw [f.increment_eq_integral a b hab hb, he]
  simpa only [max_eq_left (sub_nonneg.mpr (show (a:ℝ)≤b from hab))] using
    norm_nnreal_intervalIntegral_le w a b f.bound hW ω

theorem vectorIto_test_noise_remainder {n : ℕ} {T : ℝ≥0}
    {X d : ℝ≥0 → VectorDisorderBrownianSample n → Field n} {σ : ℝ}
    (hc : VectorItoCharacteristics X d σ)
    (f : TimeFTCData (VectorDisorderBrownianSample n) (Field n) T)
    (hf : VectorSpatialItoTest (fun q => f.f q) X)
    (D : ℝ≥0) (hD : ∀ r ω, ‖d r ω‖ ≤ D) (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T)
    (ω : VectorDisorderBrownianSample n) :
    let W := disorderVectorBrownianIncrement a b ω
    let K : ℝ := f.bound + hf.firstBound * D + hf.secondBound * σ^2
    ‖f.f b ω (X b ω) - f.f a ω (X a ω) - σ * fderiv ℝ (f.f a ω) (X a ω) W‖ ≤
      K * (((b:ℝ)-(a:ℝ)) + ‖W‖^2) := by
  let W := disorderVectorBrownianIncrement a b ω
  let Y := X a ω + σ • W
  let δ : ℝ := (b:ℝ)-(a:ℝ)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (show (a:ℝ) ≤ b from hab)
  have ht := timeFTC_increment_bound f a b hab hb ω (X b ω)
  have hx : ‖X b ω - Y‖ ≤ D * δ := by
    change ‖X b ω - (X a ω + σ • W)‖ ≤ _
    rw [hc.increment a b ω]
    have he : X a ω + σ • W + (vectorIntegratedDrift (fun s => d s ω) b -
      vectorIntegratedDrift (fun s => d s ω) a) - (X a ω + σ • W) =
      vectorIntegratedDrift (fun s => d s ω) b - vectorIntegratedDrift (fun s => d s ω) a := by abel
    rw [he]
    exact vectorIntegratedDrift_increment_bound _ hc.measurable_drift.of_uncurry_right D (fun r => hD r ω) hab
  have hreg := hf.regularity a ω
  have hF : Differentiable ℝ (f.f a ω) := hreg.differentiable (by norm_num)
  have hLip : LipschitzWith hf.firstBound (f.f a ω) := by
    apply lipschitzWith_of_nnnorm_fderiv_le hF
    intro x
    exact_mod_cast hf.first_le a ω x
  have hs := (hLip.norm_sub_le (X b ω) Y).trans
    (mul_le_mul_of_nonneg_left hx hf.firstBound.coe_nonneg)
  have hLip' : LipschitzWith hf.secondBound (fderiv ℝ (f.f a ω)) := by
    simpa only [Real.toNNReal_coe] using lipschitzWith_fderiv_of_jet_bound (f.f a ω)
      (hreg.of_le (by norm_num)) (hf.secondBound : ℝ) hf.secondBound.coe_nonneg (hf.second_le a ω)
  have hT := firstTaylor_remainder_Banach (f.f a ω) hF hf.secondBound hLip' (X a ω) (σ • W)
  simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hT
  have he : f.f b ω (X b ω) - f.f a ω (X a ω) - σ * fderiv ℝ (f.f a ω) (X a ω) W =
    ((f.f b ω (X b ω) - f.f a ω (X b ω)) + (f.f a ω (X b ω) - f.f a ω Y)) +
      (f.f a ω Y - f.f a ω (X a ω) - σ * fderiv ℝ (f.f a ω) (X a ω) W) := by ring
  change ‖f.f b ω (X b ω) - f.f a ω (X a ω) - σ * fderiv ℝ (f.f a ω) (X a ω) W‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht hs)) hT) |>.trans ?_
  change (f.bound:ℝ)*δ + (hf.firstBound:ℝ)*(D*δ) + hf.secondBound*(σ^2*‖W‖^2) ≤ _
  nlinarith [mul_nonneg (add_nonneg f.bound.coe_nonneg (mul_nonneg hf.firstBound.coe_nonneg D.coe_nonneg))
    (sq_nonneg ‖W‖), mul_nonneg (mul_nonneg hf.secondBound.coe_nonneg (sq_nonneg σ)) hδ]

theorem vectorIto_test_weighted_coordinate_cross_error {n : ℕ} {T : ℝ≥0}
    {X d : ℝ≥0 → VectorDisorderBrownianSample n → Field n} {σ : ℝ}
    (hc : VectorItoCharacteristics X d σ)
    (f : TimeFTCData (VectorDisorderBrownianSample n) (Field n) T)
    (hf : VectorSpatialItoTest (fun q => f.f q) X)
    (D : ℝ≥0) (hD : ∀ r ω, ‖d r ω‖ ≤ D) (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T)
    (Z : VectorDisorderBrownianSample n → ℝ) (hZ : Measurable[vectorBrownianFiltration n a] Z)
    (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C) (i : Fin n) :
    let W := disorderVectorBrownianIncrement (n := n) a b
    let δ : ℝ := (b:ℝ)-(a:ℝ)
    let P := vectorDisorderBrownianMeasure n
    let A := fun ω => Z ω * (f.f b ω (X b ω) - f.f a ω (X a ω))
    let G := fun ω => Z ω * (σ * fderiv ℝ (f.f a ω) (X a ω) (EuclideanSpace.single i 1))
    let K : ℝ := C * (f.bound + hf.firstBound * D + hf.secondBound * σ^2)
    Integrable (fun ω => A ω * W ω i) P ∧
    ‖(∫ ω, A ω * W ω i ∂P) - δ * ∫ ω, G ω ∂P‖ ≤
      K*(δ * Real.sqrt δ * vectorGaussianNormMoment n 1 +
        Real.sqrt δ ^ 3 * vectorGaussianNormMoment n 3) := by
  let P := vectorDisorderBrownianMeasure n
  let W := disorderVectorBrownianIncrement (n := n) a b
  let δ : ℝ := (b:ℝ)-(a:ℝ)
  let A := fun ω => Z ω * (f.f b ω (X b ω) - f.f a ω (X a ω))
  let L := fun ω => Z ω • (σ • fderiv ℝ (f.f a ω) (X a ω))
  let K : ℝ := C * (f.bound + hf.firstBound * D + hf.secondBound * σ^2)
  have hL : Measurable[vectorBrownianFiltration n a] L := hZ.smul ((hf.adapted_first a a).const_smul σ)
  have hLi : Integrable L P := by
    apply (integrable_const ((C:ℝ)*|σ| *hf.firstBound)).mono'
      (hL.mono ((vectorBrownianFiltration n).le a) le_rfl).aestronglyMeasurable
    refine .of_forall fun ω => ?_
    change ‖Z ω • (σ • fderiv ℝ (f.f a ω) (X a ω))‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs σ]
    calc
      _ ≤ (C:ℝ)*(|σ| *‖fderiv ℝ (f.f a ω) (X a ω)‖) :=
        mul_le_mul_of_nonneg_right (hC ω) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hf.first_le a ω _)
          (mul_nonneg C.coe_nonneg (abs_nonneg σ))
  have hval (r : ℝ≥0) : Measurable (fun ω => f.f r ω (X r ω)) :=
    (hf.measurable r).comp (measurable_id.prodMk (hc.measurable_state.of_uncurry_left (x := r)))
  have hA : Measurable A := (hZ.mono ((vectorBrownianFiltration n).le a) le_rfl).mul ((hval b).sub (hval a))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRem (ω : VectorDisorderBrownianSample n) : ‖A ω - L ω (W ω)‖ ≤ K*(δ+‖W ω‖^2) := by
    have he : A ω - L ω (W ω) = Z ω *
        (f.f b ω (X b ω) - f.f a ω (X a ω) - σ * fderiv ℝ (f.f a ω) (X a ω) (W ω)) := by
      simp only [A, L, smul_apply, smul_eq_mul]
      ring
    rw [he, norm_mul]
    have ht := vectorIto_test_noise_remainder hc f hf D hD a b hab hb ω
    exact (mul_le_mul (hC ω) ht (norm_nonneg _) C.coe_nonneg).trans_eq (by dsimp only [K]; ring)
  have h := wiener_coordinate_cross_error a b hab L hL hLi A hA i K hK hRem
  simpa only [L, smul_apply, smul_eq_mul] using h

theorem tested_martingale_cross_sum {Ω T : Type} [m : MeasurableSpace Ω] [Preorder T]
    (P : Measure Ω) (F : Filtration T m) [SigmaFiniteFiltration P F]
    (M J : T → Ω → ℝ) (hM : Martingale M F P) (hJ : Martingale J F P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P)
    (u : ℕ → T) (hu : Monotone u) (N : ℕ)
    (Z : Ω → ℝ) (hZ : StronglyMeasurable[F (u 0)] Z) (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C) :
    (∫ ω, (M (u N) ω - M (u 0) ω) * (Z ω * (J (u N) ω - J (u 0) ω)) ∂P) =
      ∑ l ∈ Finset.range N, ∫ ω,
        (M (u (l+1)) ω - M (u l) ω) * Z ω * (J (u (l+1)) ω - J (u l) ω) ∂P := by
  let V : ℕ → Ω → ℝ := fun l ω =>
    (M (u N) ω - M (u 0) ω) * (Z ω * (J (u (l+1)) ω - J (u l) ω))
  have hV (l : ℕ) : Integrable (V l) P := memLp_one_iff_integrable.mp
    (((hM2 (u N)).sub (hM2 (u 0))).mul (FRSB.memLp_two_mul_bounded Z _
      (hZ.mono (F.le _)).aestronglyMeasurable ((hJ2 (u (l+1))).sub (hJ2 (u l))) C hC))
  have he : (fun ω => (M (u N) ω - M (u 0) ω) * (Z ω * (J (u N) ω - J (u 0) ω))) =
      fun ω => ∑ l ∈ Finset.range N, V l ω := by
    funext ω
    rw [← Finset.sum_range_sub (fun l => J (u l) ω) N, Finset.mul_sum, Finset.mul_sum]
  rw [he, integral_finsetSum _ (fun l _ => hV l)]
  apply Finset.sum_congr rfl
  intro l hl
  exact FRSB.terminal_martingale_cross_increment hM hJ hM2 hJ2
    (hu (Nat.zero_le l)) (hu (Nat.le_succ l)) (hu (Finset.mem_range.mp hl)) Z
    (hZ.mono (F.mono (hu (Nat.zero_le l)))) C hC

theorem tested_martingale_cross_of_local_error {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration ℝ≥0 m) [SigmaFiniteFiltration P F]
    (M J : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P) (hJ : Martingale J F P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hJ2 : ∀ t, MemLp (J t) 2 P)
    (a b : ℝ≥0) (hab : a ≤ b) (Z : Ω → ℝ) (hZ : StronglyMeasurable[F a] Z)
    (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C)
    (g : ℝ≥0 → Ω → ℝ) (hg : ∀ r, StronglyMeasurable (g r))
    (hgc : ∀ ω, Continuous (fun r => g r ω)) (B : ℝ≥0) (hB : ∀ r ω, ‖g r ω‖ ≤ B)
    (K : ℝ) (_hK : 0 ≤ K)
    (hloc : ∀ r s : ℝ≥0, a ≤ r → r ≤ s → s ≤ b →
      ‖(∫ ω, (M s ω - M r ω) * Z ω * (J s ω - J r ω) ∂P) -
        ((s:ℝ)-(r:ℝ)) * ∫ ω, Z ω * g r ω ∂P‖ ≤
        K * (((s:ℝ)-(r:ℝ)) * Real.sqrt ((s:ℝ)-(r:ℝ)))) :
    (∫ ω, (M b ω - M a ω) * (Z ω * (J b ω - J a ω)) ∂P) =
      ∫ ω, (∫ r in Ioc a b, Z ω * g r ω ∂nonnegativeLebesgueMeasure) ∂P := by
  let T := b-a
  have hT : a+T=b := add_tsub_cancel_of_le hab
  let u (N l : ℕ) := a+uniformPartitionTime T (N+1) l
  let δ (N : ℕ) : ℝ := (T:ℝ) / ((N+1:ℕ):ℝ)
  let G (r : ℝ≥0) (ω : Ω) := Z ω * g (a+r) ω
  let S (N : ℕ) := ∫ ω, boundedPartitionLeftSum (fun r => G r ω) T (N+1) ∂P
  let E := ∫ ω, (M b ω - M a ω) * (Z ω * (J b ω - J a ω)) ∂P
  have hG (r : ℝ≥0) : StronglyMeasurable (G r) := (hZ.mono (F.le a)).mul (hg _)
  have hGb (r : ℝ≥0) (ω : Ω) : ‖G r ω‖ ≤ ((C*B:ℝ≥0):ℝ) := by
    rw [NNReal.coe_mul, show G r ω = Z ω * g (a+r) ω from rfl, norm_mul]
    exact mul_le_mul (hC ω) (hB _ _) (norm_nonneg _) C.coe_nonneg
  have hS₀ := tendsto_integral_boundedPartitionLeftSum P G hG
    (fun ω => continuous_const.mul ((hgc ω).comp (continuous_const.add continuous_id)))
    (C*B) T (fun r _ ω => by simpa only [Real.norm_eq_abs] using hGb r ω)
  have hlim : Tendsto S atTop (𝓝 (∫ ω,(∫ r in Ioc a b,Z ω*g r ω ∂nonnegativeLebesgueMeasure) ∂P)) := by
    have htime (ω : Ω) : (∫ r in Ioc 0 T,G r ω∂nonnegativeLebesgueMeasure) =
        ∫ r in Ioc a b,Z ω*g r ω ∂nonnegativeLebesgueMeasure := by
      rw [← hT]
      exact integral_nonnegativeTime_add _ (continuous_const.mul (hgc ω)).aestronglyMeasurable a T
    simpa only [htime] using hS₀
  have hu (N : ℕ) : Monotone (u N) := fun i j hij =>
    add_le_add_right (monotone_uniformPartitionTime T (N+1) hij) _
  have h0 (N : ℕ) : u N 0 = a := by simp [u,uniformPartitionTime]
  have hN (N : ℕ) : u N (N+1) = b := by simp [u,uniformPartitionTime,hT]
  have hmesh (N l : ℕ) : ((u N (l+1):ℝ)-(u N l:ℝ)) = δ N := by
    have h := dist_uniformPartitionTime_succ_eq T (Nat.succ_pos N) l
    have hstep : uniformPartitionTime T (N+1) l ≤ uniformPartitionTime T (N+1) (l+1) :=
      monotone_uniformPartitionTime T (N+1) (Nat.le_succ l)
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show
      (uniformPartitionTime T (N+1) l:ℝ) ≤ uniformPartitionTime T (N+1) (l+1) from hstep))] at h
    simpa only [u,δ,NNReal.coe_add,add_sub_add_left_eq_sub,NNReal.coe_div,NNReal.coe_natCast] using h
  let V (r s : ℝ≥0) := ∫ ω, (M s ω-M r ω)*Z ω*(J s ω-J r ω) ∂P
  have hE (N : ℕ) : E = ∑ l ∈ Finset.range (N+1), V (u N l) (u N (l+1)) := by
    have hz : StronglyMeasurable[F (u N 0)] Z := by rw [h0 N]; exact hZ
    simpa only [hN N,h0 N,E,V] using tested_martingale_cross_sum P F M J hM hJ hM2 hJ2
      (u N) (hu N) (N+1) Z hz C hC
  have hS (N : ℕ) : S N = ∑ l ∈ Finset.range (N+1), δ N * (∫ ω,Z ω*g (u N l) ω∂P) := by
    have hI (r : ℝ≥0) : Integrable (G r) P :=
      Integrable.of_bound (hG r).aestronglyMeasurable _ (.of_forall (hGb r))
    change (∫ ω, ∑ l∈Finset.range (N+1), G (uniformPartitionTime T (N+1) l) ω * δ N ∂P) = _
    rw [integral_finsetSum _ (fun l _ => (hI (uniformPartitionTime T (N+1) l)).mul_const (δ N))]
    exact Finset.sum_congr rfl (fun l _ => by rw [integral_mul_const,mul_comm])
  have hErr (N : ℕ) : ‖E-S N‖ ≤ K*(T:ℝ)*Real.sqrt (δ N) := by
    rw [hE N,hS N,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      K*(δ N*Real.sqrt (δ N))) fun l hl => ?_).trans_eq ?_)
    · have ha : a ≤ u N l := by simpa only [h0] using hu N (Nat.zero_le l)
      have hstep := hu N (Nat.le_succ l)
      have hb : u N (l+1) ≤ b := by simpa only [hN] using hu N (Finset.mem_range.mp hl)
      simpa only [V,hmesh N l] using hloc _ _ ha hstep hb
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hprod : ((N+1:ℕ):ℝ)*δ N = T := by
        dsimp only [δ]
        field_simp
      calc
        _ = K*(((N+1:ℕ):ℝ)*δ N)*Real.sqrt (δ N) := by ring
        _ = _ := by rw [hprod]
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,div_eq_mul_inv,one_mul,Nat.cast_add,Nat.cast_one,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  have hzero := squeeze_zero_norm hErr (by
    simpa only [Real.sqrt_zero,mul_zero,Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp hδ).const_mul (K*(T:ℝ)))
  exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub hlim) hzero)

theorem vectorIto_test_coordinate_cross_past {n : ℕ} {T : ℝ≥0}
    {X d : ℝ≥0 → VectorDisorderBrownianSample n → Field n} {σ : ℝ}
    (hc : VectorItoCharacteristics X d σ)
    (f : TimeFTCData (VectorDisorderBrownianSample n) (Field n) T)
    (hf : VectorSpatialItoTest (fun q => f.f q) X)
    (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T)
    (M : ℝ≥0 → VectorDisorderBrownianSample n → ℝ)
    (hM : Martingale M (vectorBrownianFiltration n) (vectorDisorderBrownianMeasure n))
    (hM2 : ∀ r, MemLp (M r) 2 (vectorDisorderBrownianMeasure n))
    (hMf : ∀ r, a ≤ r → r ≤ b → ∀ ω, M r ω = f.f r ω (X r ω))
    (Z : VectorDisorderBrownianSample n → ℝ) (hZ : Measurable[vectorBrownianFiltration n a] Z)
    (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C) (i : Fin n) :
    let P := vectorDisorderBrownianMeasure n
    (∫ ω, (M b ω - M a ω) * (Z ω * disorderVectorBrownianIncrement a b ω i) ∂P) =
      ∫ ω,(∫ r in Ioc a b,Z ω * (σ * fderiv ℝ (f.f r ω) (X r ω) (EuclideanSpace.single i 1))
        ∂nonnegativeLebesgueMeasure) ∂P := by
  let P := vectorDisorderBrownianMeasure n
  let F := vectorBrownianFiltration n
  let J := fun r (ω : VectorDisorderBrownianSample n) => disorderVectorBrownian r ω i
  let g := fun (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) =>
    σ * fderiv ℝ (f.f r ω) (X r ω) (EuclideanSpace.single i 1)
  let B : ℝ≥0 := ‖σ‖₊ * hf.firstBound
  have hJ : Martingale J F P := martingale_disorderVectorBrownian_coordinate i
  have hJ2 (r : ℝ≥0) : MemLp (J r) 2 P := by
    let pr : Field n →L[ℝ] ℝ := EuclideanSpace.proj i
    change MemLp (fun ω => pr (disorderVectorBrownian r ω)) 2 (vectorDisorderBrownianMeasure n)
    exact (memLp_disorderVectorBrownian (n := n) r).continuousLinearMap_comp pr
  let op := (ContinuousLinearMap.apply ℝ ℝ) (EuclideanSpace.single i (1:ℝ))
  have hg (r : ℝ≥0) : StronglyMeasurable (g r) :=
    (op.continuous.measurable.comp ((hf.adapted_first r r).mono (F.le r) le_rfl)).const_mul σ |>.stronglyMeasurable
  have hgc (ω : VectorDisorderBrownianSample n) : Continuous (fun r => g r ω) :=
    (op.continuous.comp (hf.continuous_first_path ω)).const_mul σ
  have hB (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) : ‖g r ω‖ ≤ B := by
    rw [show g r ω = σ * fderiv ℝ (f.f r ω) (X r ω) (EuclideanSpace.single i 1) from rfl, norm_mul]
    have h := (fderiv ℝ (f.f r ω) (X r ω)).le_opNorm (EuclideanSpace.single i (1:ℝ))
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    exact mul_le_mul_of_nonneg_left (h.trans (hf.first_le r ω (X r ω))) (norm_nonneg σ)
  obtain ⟨D,hD⟩ := hc.bounded_drift
  let K₀ : ℝ := C * (f.bound + hf.firstBound * D + hf.secondBound * σ^2)
  let K := K₀ * (vectorGaussianNormMoment n 1 + vectorGaussianNormMoment n 3)
  have hK : 0 ≤ K := mul_nonneg (by dsimp only [K₀]; positivity)
    (add_nonneg (vectorGaussianNormMoment_nonneg n _) (vectorGaussianNormMoment_nonneg n _))
  refine tested_martingale_cross_of_local_error P F M J hM hJ hM2 hJ2 a b hab Z
    hZ.stronglyMeasurable C hC g hg hgc B hB K hK ?_
  intro r s har hrs hsb
  let δ := (s:ℝ)-(r:ℝ)
  have hz : Measurable[F r] Z := hZ.mono (F.mono har) le_rfl
  have hlocal := (vectorIto_test_weighted_coordinate_cross_error hc f hf D hD r s hrs
    (hsb.trans hb) Z hz C hC i).2
  have hL : (fun ω => (M s ω - M r ω) * Z ω * (J s ω - J r ω)) =
      (fun ω => (Z ω * (f.f s ω (X s ω) - f.f r ω (X r ω))) *
        disorderVectorBrownianIncrement r s ω i) := by
    funext ω
    rw [hMf s (har.trans hrs) hsb ω, hMf r har (hrs.trans hsb) ω]
    change _ * _ * (disorderVectorBrownianIncrement r s ω i) = _
    ring
  rw [hL]
  refine hlocal.trans_eq ?_
  have hδ : 0 ≤ δ := sub_nonneg.mpr (show (r:ℝ) ≤ s from hrs)
  have hsqrt : Real.sqrt δ ^ 3 = δ * Real.sqrt δ := by
    rw [show (3:ℕ) = 2+1 by decide,pow_succ,Real.sq_sqrt hδ]
  change K₀ * (δ * Real.sqrt δ * vectorGaussianNormMoment n 1 +
    Real.sqrt δ ^ 3 * vectorGaussianNormMoment n 3) = K * (δ * Real.sqrt δ)
  rw [hsqrt]
  dsimp only [K]
  ring

theorem vectorJointResponse_cell_coordinate_cross_past {n : ℕ} {U V : VectorParameter n → ℝ}
    (data : VectorJointResponseTestData U V)
    {X d : ℝ≥0 → VectorDisorderBrownianSample n → Field n} {σ m c Q : ℝ}
    (hc : VectorItoCharacteristics X d σ) (hσ : σ^2 = c) (hcpos : 0 < c)
    (a b : ℝ≥0) (hab : a ≤ b) (hbQ : (b:ℝ) < Q)
    (hd : ∀ r ∈ Ioc a b, ∀ ω, d r ω =
      c • (m • gradient (vectorColeHopfStep (c*(Q-r)) m (fun y => U (ω.1,y))) (X r ω)))
    (Z : VectorDisorderBrownianSample n → ℝ) (hZ : Measurable[vectorBrownianFiltration n a] Z)
    (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C) (i : Fin n) :
    let P := vectorDisorderBrownianMeasure n
    let R := fun (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) =>
      vectorStepResponse (c*(Q-r)) m (fun y => U (ω.1,y)) (fun y => V (ω.1,y))
    (∫ ω, (R b ω (X b ω) - R a ω (X a ω)) * (Z ω * disorderVectorBrownianIncrement a b ω i) ∂P) =
      ∫ ω,(∫ r in Ioc a b,Z ω * (σ * fderiv ℝ (R r ω) (X r ω) (EuclideanSpace.single i 1))
        ∂nonnegativeLebesgueMeasure) ∂P := by
  let P := vectorDisorderBrownianMeasure n
  let F := vectorBrownianFiltration n
  let H := data.jointBounds m
  let f := vectorJointResponseSampleTimeData data m H c Q hcpos b hbQ
  let hf := vectorJointResponseSampleSpatialTest data m H c Q b X hc.continuous_state hc.adapted_state
  let v := fun (r : ℝ≥0) ω => f.f r ω (X r ω)
  let R := fun (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) =>
    vectorStepResponse (c*(Q-r)) m (fun y => U (ω.1,y)) (fun y => V (ω.1,y))
  let K := data.observableBounds 0
  have hK : 0 ≤ K := data.observableBounds_nonneg 0
  have hR (r : ℝ≥0) (hr : r ≤ b) (ω : VectorDisorderBrownianSample n) : f.f r ω = R r ω := by
    change vectorCappedResponse (fun y => U (ω.1, y)) (fun y => V (ω.1, y)) m c Q b r =
      vectorStepResponse (c*(Q-r)) m (fun y => U (ω.1, y)) (fun y => V (ω.1, y))
    unfold vectorCappedResponse
    rw [vectorResponseCapVariance_of_le c Q b r (show (r:ℝ) ≤ b from hr)]
  have hv (r : ℝ≥0) : Measurable[F r] (v r) := by
    let input : VectorDisorderBrownianSample n → ℝ × ((Couplings n × ℝ) × Field n) :=
      fun ω => (r,(ω.1,X r ω))
    have hm : Measurable[F r] input := measurable_const.prodMk
      ((stronglyMeasurable_initialVectorDisorder n r).measurable.prodMk (hc.adapted_state r).measurable)
    exact (data.measurable_cappedResponse_parameter m c Q b).comp hm
  have hvb (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) : ‖v r ω‖ ≤ K := by
    have h := norm_vectorJointCappedResponse_le data m c Q b r ω.1 (X r ω)
    rw [Real.coe_toNNReal _ (data.observableBounds_nonneg 0)] at h
    exact h
  have hL (r : ℝ≥0) : MemLp (v r) 2 P :=
    MemLp.of_bound ((hv r).mono (F.le r) le_rfl).aestronglyMeasurable K (.of_forall (hvb r))
  have hProj (r : ℝ≥0) (har : a ≤ r) (hrb : r ≤ b) : P[v b | F r] =ᵐ[P] v r := by
    apply condExp_of_bounded_past_pairings (F r) P (F.le r) _ _
      ((hv b).mono (F.le b) le_rfl) (hv r).stronglyMeasurable K
    · simpa only [Real.norm_eq_abs] using hvb b
    · simpa only [Real.norm_eq_abs] using hvb r
    · intro Y hY hYb
      have hY' : Measurable Y := hY.mono (F.le r) le_rfl
      have hI (s : ℝ≥0) : Integrable (fun ω => Y ω * v s ω) P := by
        apply Integrable.of_bound (hY'.mul ((hv s).mono (F.le s) le_rfl)).aestronglyMeasurable K
        exact .of_forall fun ω => by
          change ‖Y ω * v s ω‖ ≤ K
          rw [norm_mul]
          exact (mul_le_mul (hYb ω) (hvb s ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
      have hPair := (vector_jointResponse_interval_martingale_past data (m := m) hc hσ hcpos
        r b hrb hbQ (fun s hs => hd s ⟨har.trans_lt hs.1,hs.2⟩) Y hY 1
        (by simpa only [NNReal.coe_one] using hYb)).2
      have he (s : ℝ≥0) (hs : s ≤ b) (ω : VectorDisorderBrownianSample n) :
          vectorJointResponse U V (c*(Q-s)) m (ω.1,X s ω) = v s ω :=
        (congrFun (hR s hs ω) (X s ω)).symm
      simp_rw [he b le_rfl,he r hrb,mul_sub] at hPair
      rw [integral_sub (hI b) (hI r)] at hPair
      exact sub_eq_zero.mp hPair
  let M (r : ℝ≥0) : VectorDisorderBrownianSample n → ℝ :=
    if a ≤ r then v (min b r) else P[v b | F r]
  have hMce (r : ℝ≥0) : P[v b | F r] =ᵐ[P] M r := by
    by_cases hr : a ≤ r
    · rw [show M r = v (min b r) from ite_eq_left hr]
      by_cases hrb : r ≤ b
      · rw [min_eq_right hrb]
        exact hProj r hr hrb
      · have hbr := le_of_not_ge hrb
        rw [min_eq_left hbr]
        exact .of_eq (condExp_of_stronglyMeasurable (F.le r)
          ((hv b).stronglyMeasurable.mono (F.mono hbr)) ((hL b).integrable (by norm_num)))
    · rw [show M r = P[v b | F r] from ite_eq_right hr]
  have hM : Martingale M F P := by
    constructor
    · intro r
      by_cases hr : a ≤ r
      · rw [show M r = v (min b r) from ite_eq_left hr]
        exact (hv _).stronglyMeasurable.mono (F.mono (min_le_right _ _))
      · rw [show M r = P[v b | F r] from ite_eq_right hr]
        exact stronglyMeasurable_condExp
    · intro r s hrs
      exact (condExp_congr_ae (hMce s).symm).trans
        ((condExp_condExp_of_le (F.mono hrs) (F.le s)).trans (hMce r))
  have hM2 (r : ℝ≥0) : MemLp (M r) 2 P := ((hL b).condExp (m := F r) (by norm_num)).ae_eq (hMce r)
  have hMf (r : ℝ≥0) (har : a ≤ r) (hrb : r ≤ b) (ω : VectorDisorderBrownianSample n) :
      M r ω = f.f r ω (X r ω) := by
    rw [show M r = v (min b r) from ite_eq_left har, min_eq_right hrb]
  have he := vectorIto_test_coordinate_cross_past hc f hf a b hab le_rfl M hM hM2 hMf Z hZ C hC i
  simp_rw [hMf b hab le_rfl, hMf a le_rfl hab, hR b le_rfl, hR a hab] at he
  dsimp only
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [hR r hr.2]

end SKUpper

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal BigOperators

namespace SKUpper

set_option maxHeartbeats 1400000

theorem grid_endpointMean_eq_clampedBackwardMean {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ) :
    (∫ σ, v σ ∂cavityVectorEndpointSpinKernel
      (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le q (p,x)) =
      vectorBackwardMean (vectorClampedScheme
        (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) q q.property) β t v 1 (p,x) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let S := vectorClampedScheme s q q.property
  let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let J := vectorDyadicIndex j+3
  let R := vectorRestartHorizon q
  let f : VectorState n → ℝ := fun z => terminalMean (vectorTerminalExponent n β t z.1 z.2) v
  let h := vectorRestartGridHistory μ j β t ht.le q p x J
  let F : FiniteHistory (VectorState n) J → ℝ := fun z => f (z (Fin.last J))
  have hf : Measurable f := (continuous_vectorTerminalMean_joint β t v).measurable
  rw [cavityVectorEndpointSpinKernel_mean]
  have hfresh := integral_vectorNoiseRestartStatePath_eq_fresh
    (vectorMeasureDriftData ν β t ht.le) (Real.sqrt ((1-t)*β^2)) q p x R le_rfl
    (fun y => f (p,y)) (hf.comp (measurable_const.prodMk measurable_id))
  have hR : (R:ℝ) = 1-(q:ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)
  rw [hR] at hfresh
  change (∫ W, f (p,vectorNoiseRestartStatePath (vectorMeasureDriftData ν β t ht.le)
      (Real.sqrt ((1-t)*β^2)) q ((p,x),W) (1-(q:ℝ))) ∂vectorWienerMeasure n) = _
  rw [hfresh]
  have hj : s.q J = 1 := by simpa only [s,J,Nat.add_assoc] using s.q_top
  have htime : vectorRestartGridElapsed μ j q J = R := by
    change (max (q:ℝ) (s.q J)-(q:ℝ)).toNNReal = _
    rw [hj, max_eq_right q.property.2]
    rfl
  have hend (ω : VectorDisorderBrownianSample n) :
      f (p,vectorRestartState ν β t ht.le q p x R ω) = F (h ω) := by
    change _ = f (vectorRestartJointState ν β t ht.le q p x
      (vectorRestartGridElapsed μ j q J) ω)
    rw [htime]
    rfl
  change (∫ ω, f (p,vectorRestartState ν β t ht.le q p x R ω) ∂vectorDisorderBrownianMeasure n) = _
  simp_rw [hend]
  have hmap := integral_map (μ := vectorDisorderBrownianMeasure n)
    (measurable_vectorRestartGridHistory_full μ j β t ht.le q p x).aemeasurable
    (f := F) (hf.comp (measurable_pi_apply (Fin.last J))).aestronglyMeasurable
  change (∫ z, F z ∂(vectorDisorderBrownianMeasure n).map h) = _ at hmap
  rw [vectorRestartGrid_full_history_law μ j β t hβ ht q p x] at hmap
  rw [← hmap]
  have hp : Integrable (fun z : FiniteHistory (VectorState n) J × QuantitativePaper.Configuration n => v z.2)
      (vectorTailPosteriorLaw S β t p x J) :=
    Integrable.of_bound ((measurable_of_finite v).comp measurable_snd).aestronglyMeasurable
      (∑ σ, ‖v σ‖) (.of_forall fun z =>
        Finset.single_le_sum (fun σ _ => norm_nonneg (v σ)) (Finset.mem_univ z.2))
  have hpost : (∫ z, v z.2 ∂vectorTailPosteriorLaw S β t p x J) =
      ∫ z, F z ∂vectorTailFieldLaw S β t p x J := by
    rw [vectorTailPosteriorLaw, Measure.integral_compProd hp]
    apply integral_congr_ae
    filter_upwards with z
    change (∫ σ, v σ ∂terminalLaw
      (vectorTerminalExponent n β t (z (Fin.last J)).1 (z (Fin.last J)).2)) = _
    rw [integral_terminalLaw]
  rw [← hpost, integral_vectorTailPosteriorLaw_spin S β t p x J (by dsimp [S,J]; omega)]
  change vectorConditionalMean S β t p (fun _ => 0) v J 0 x = vectorBackwardMean S β t v 1 (p,x)
  unfold vectorBackwardMean
  rfl

private theorem vectorConditionalMean_clamped_prefix {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (q : Paper.Overlap) (p : Couplings n × ℝ) (v : QuantitativePaper.Configuration n → ℝ)
    (l : ℕ) (hl : l ≤ k+2) (hq : (q:ℝ) ≤ s.q (k+2-l)) :
    vectorConditionalMean (vectorClampedScheme s q q.property) β t p (fun _ => 0) v l 0 =
      vectorConditionalMean s β t p (fun _ => 0) v l 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hlow : (q:ℝ) ≤ s.q (k+1-l) := by
      simpa only [show k+2-(l+1)=k+1-l by omega] using hq
    have hhigh : (q:ℝ) ≤ s.q (k+2-l) :=
      hlow.trans (s.q_mono' _ (by omega) _ (by omega))
    have hpot := (vectorTailRecursion_eq_clamped s β t q q.property p (j := l) (by omega)).symm.trans
      (vectorTailRecursion_prefix_of_le s β t q p (by omega) hhigh)
    simp only [vectorConditionalMean, vectorPerturbedRecursion_zero, hpot, ih (by omega) hhigh]
    rw [show k+1+1-l=(k+1-l)+1 by omega, show k+1+2-l=(k+2-l)+1 by omega,
      vectorClampedScheme_mass_succ, vectorClampedScheme_overlap_succ, vectorClampedScheme_overlap_succ,
      max_eq_right hhigh, max_eq_right hlow]
    rw [show k+1-l+1=k+2-l by omega]

private theorem vectorConditionalMean_clamped_suffix {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (q : Paper.Overlap) (p : Couplings n × ℝ) (v : QuantitativePaper.Configuration n → ℝ)
    (L : ℕ) (hL : L ≤ k+2) (hq : s.q (k+2-L) ≤ (q:ℝ)) (l : ℕ) (hl : l ≤ k+2) (hLl : L ≤ l) :
    vectorConditionalMean (vectorClampedScheme s q q.property) β t p (fun _ => 0) v l 0 =
      vectorConditionalMean (vectorClampedScheme s q q.property) β t p (fun _ => 0) v L 0 := by
  induction l with
  | zero =>
    have := Nat.eq_zero_of_le_zero hLl
    subst L
    rfl
  | succ l ih =>
    by_cases he : L = l+1
    · rw [he]
    · have hLl' : L ≤ l := by omega
      have hhigh : s.q (k+2-l) ≤ (q:ℝ) :=
        (s.q_mono' _ (by omega) _ (by omega)).trans hq
      have hlow : s.q (k+1-l) ≤ (q:ℝ) :=
        (s.q_mono' _ (by omega) _ (by omega)).trans hhigh
      funext y
      rw [vectorConditionalMean, show k+1+2-l=(k+2-l)+1 by omega,
        show k+1+1-l=(k+1-l)+1 by omega, vectorClampedScheme_overlap_succ,
        vectorClampedScheme_overlap_succ, show k+1-l+1=k+2-l by omega,
        max_eq_left hhigh, max_eq_left hlow]
      simp only [sub_self, mul_zero, vectorStepResponse_zero]
      exact congrFun (ih (by omega) hLl') y

theorem clampedBackwardMean_openCell {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (v : QuantitativePaper.Configuration n → ℝ)
    (i : ℕ) (hi : i ≤ k+1) (hq : (q:ℝ) ∈ Icc (s.q i) (s.q (i+1))) (x : Field n) :
    vectorBackwardMean (vectorClampedScheme s q q.property) β t v 1 (p,x) =
      vectorBackwardMean (vectorClampedScheme s q q.property) β t v (i+1) (p,x) ∧
    vectorBackwardMean (vectorClampedScheme s q q.property) β t v (i+1) (p,x) =
      vectorStepResponse (((1-t)*β^2)*(s.q (i+1)-(q:ℝ))) (s.m i)
        (vectorRecursion s β t p (k+1-i)) (fun y => vectorBackwardMean s β t v (i+1) (p,y)) x := by
  let S := vectorClampedScheme s q q.property
  let G (l : ℕ) := vectorConditionalMean S β t p (fun _ => 0) v l 0
  have hq' : s.q (k+2-(k+2-i)) ≤ (q:ℝ) := by
    simpa only [show k+2-(k+2-i)=i by omega] using hq.1
  have hs := vectorConditionalMean_clamped_suffix s β t q p v (k+2-i) (by omega) hq' (k+2) le_rfl (by omega)
  have hlow : (q:ℝ) ≤ s.q (k+2-(k+1-i)) := by
    simpa only [show k+2-(k+1-i)=i+1 by omega] using hq.2
  have hpot := (vectorTailRecursion_eq_clamped s β t q q.property p (j := k+1-i) (by omega)).symm.trans
    (vectorTailRecursion_prefix_of_le s β t q p (by omega) hlow)
  have hpre := vectorConditionalMean_clamped_prefix s β t q p v (k+1-i) (by omega) hlow
  constructor
  · unfold vectorBackwardMean
    change G (k+1+2-1) x = G (k+1+2-(i+1)) x
    rw [show k+1+2-1=k+2 by omega, show k+1+2-(i+1)=k+2-i by omega]
    exact congrFun hs x
  · unfold vectorBackwardMean
    change G (k+1+2-(i+1)) x = vectorStepResponse _ _ _
      (vectorConditionalMean s β t p (fun _ => 0) v (k+2-(i+1)) 0) x
    rw [show k+1+2-(i+1)=(k+1-i)+1 by omega, show k+2-(i+1)=k+1-i by omega]
    simp only [G, S, vectorConditionalMean, vectorPerturbedRecursion_zero, hpot, hpre]
    rw [show k+1+1-(k+1-i)=i+1 by omega, show k+1+2-(k+1-i)=(i+1)+1 by omega]
    simp only [vectorClampedScheme_mass_succ, vectorClampedScheme_overlap_succ, max_eq_left hq.1, max_eq_right hq.2]
    congr 1
    ring

theorem grid_endpointMean_eq_openCellResponse {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ)
    (i : ℕ) (hi : i ≤ vectorDyadicIndex j+2)
    (hq : (q:ℝ) ∈ Icc ((Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i)
      ((Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (i+1))) :
    (∫ σ, v σ ∂cavityVectorEndpointSpinKernel
      (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le q (p,x)) =
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    vectorStepResponse (((1-t)*β^2)*(s.q (i+1)-(q:ℝ))) (s.m i)
      (vectorRecursion s β t p (vectorDyadicIndex j+2-i))
      (fun y => vectorBackwardMean s β t v (i+1) (p,y)) x := by
  rw [grid_endpointMean_eq_clampedBackwardMean μ j β t hβ ht q p x v]
  obtain ⟨h₁,h₂⟩ := clampedBackwardMean_openCell
    (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t q p v i hi hq x
  exact h₁.trans h₂

theorem grid_endpointMean_eq_nodeBackwardMean {n : ℕ} (μ : Paper.ParisiMeasure) (j : ℕ)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ)
    (u : ℕ) (hu : u ≤ vectorDyadicIndex j+3)
    (hq : (q:ℝ) = (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q u) :
    (∫ σ, v σ ∂cavityVectorEndpointSpinKernel
      (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le q (p,x)) =
      vectorBackwardMean (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t v u (p,x) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let S := vectorClampedScheme s q q.property
  let L := vectorDyadicIndex j+3-u
  have hq' : (q:ℝ) = s.q (vectorDyadicIndex j+1+2-L) := by
    rw [show vectorDyadicIndex j+1+2-L=u by dsimp only [L]; omega]
    exact hq
  rw [grid_endpointMean_eq_clampedBackwardMean μ j β t hβ ht q p x v]
  have hs := vectorConditionalMean_clamped_suffix s β t q p v L (by dsimp only [L]; omega)
    hq'.ge (vectorDyadicIndex j+3) (by omega) (by dsimp only [L]; omega)
  have hp := vectorConditionalMean_clamped_prefix s β t q p v L
    (by dsimp only [L]; omega) hq'.le
  change vectorConditionalMean S β t p (fun _ => 0) v (vectorDyadicIndex j+3) 0 x =
    vectorConditionalMean s β t p (fun _ => 0) v L 0 x
  exact congrFun (hs.trans hp) x

theorem clampedBackwardMean_eq_nodeBackwardMean {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ)
    (u : ℕ) (hu : u ≤ k+2) (hq : (q:ℝ) ≤ s.q u) :
    vectorBackwardMean (vectorClampedScheme s q q.property) β t v (u+1) (p,x) =
      vectorBackwardMean s β t v u (p,x) := by
  have hp := vectorConditionalMean_clamped_prefix s β t q p v (k+2-u) (by omega)
    (by simpa only [show k+2-(k+2-u)=u by omega] using hq)
  unfold vectorBackwardMean
  rw [show k+1+2-(u+1)=k+2-u by omega]
  exact congrFun hp x

end SKUpper

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper FourPapersCommon OverlapPaper
open SpinGlass SpinGlass.Targets
open scoped NNReal

namespace SKUpper

def finiteSchemeRestartElapsed {k : ℕ} (s : RSBScheme k) (q : Paper.Overlap) (u : ℕ) : ℝ≥0 :=
  (max (q:ℝ) (s.q u)-(q:ℝ)).toNNReal

def finiteSchemeRestartJointState {n k : ℕ} (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n) (u : ℕ) :
    VectorDisorderBrownianSample n → VectorState n :=
  vectorRestartJointState (Paper.parisiSchemeMeasure s) β t ht q p x (finiteSchemeRestartElapsed s q u)

theorem finiteSchemeRestart_futureExpectation_of_transition {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (hTransition : ∀ u : ℕ, u ≤ k+1 →
      ∀ (f : VectorState n → ℝ), Measurable f → ∀ B : ℝ, (∀ y, ‖f y‖ ≤ B) →
        (vectorDisorderBrownianMeasure n)[(fun w => f (finiteSchemeRestartJointState s β t ht q p x (u+1) w)) |
            vectorBrownianFiltration n (finiteSchemeRestartElapsed s q u)] =ᵐ[vectorDisorderBrownianMeasure n]
          fun w => ∫ y, f y ∂vectorProfileKernel (vectorClampedScheme s q q.property) β t (u+1)
            (finiteSchemeRestartJointState s β t ht q p x u w))
    (i : ℕ) (hi : s.q i ≤ (q:ℝ)) (u : ℕ) (hiu : i ≤ u) (hu : u ≤ k+2)
    (f : VectorState n → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    vectorFiniteFutureExpectation (vectorClampedScheme s q q.property) β t (i+1) (u+1) f (p,x) =
      ∫ w, f (finiteSchemeRestartJointState s β t ht q p x u w) ∂vectorDisorderBrownianMeasure n := by
  let P := vectorDisorderBrownianMeasure n
  let S := vectorClampedScheme s q q.property
  let Y := finiteSchemeRestartJointState s β t ht q p x
  have h0 : Y i = fun _ => (p,x) := by
    have hzi : finiteSchemeRestartElapsed s q i = 0 := by
      unfold finiteSchemeRestartElapsed
      rw [max_eq_left hi, sub_self,Real.toNNReal_zero]
    funext w
    change (p,vectorRestartState _ β t ht q p x (finiteSchemeRestartElapsed s q i) w) = _
    rw [hzi,vectorRestartState_zero]
  have hbase (g : VectorState n → ℝ) : vectorFiniteFutureExpectation S β t (i+1) (i+1) g (p,x) =
      ∫ w, g (Y i w) ∂P := by
    rw [h0]
    simp [vectorFiniteFutureExpectation,sourceKernelExpectation,P]
  change vectorFiniteFutureExpectation S β t (i+1) (u+1) f (p,x) = ∫ w, f (Y u w) ∂P
  induction u generalizing f with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hiu
    exact hbase f
  | succ u ih =>
    by_cases he : i = u+1
    · rw [← he]
      exact hbase f
    · have hui : i ≤ u := by omega
      have hstep : u ≤ k+1 := by omega
      let κ := vectorProfileKernel (n := n) S β t (u+1)
      let g := fun y => ∫ z, f z ∂κ y
      have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
      let : IsMarkovKernel κ := vectorProfileKernel_markov S β t (u+1)
      have hgb (y : VectorState n) : ‖g y‖ ≤ B := by
        simpa only [probReal_univ,mul_one] using
          norm_integral_le_of_norm_le_const (μ := κ y) (.of_forall hB)
      rw [vectorFiniteFutureExpectation_step S β t (i+1) (u+1) (by omega) (by omega) f (p,x)]
      refine (ih hui (by omega) g hg hgb).trans ?_
      have hF := hTransition u hstep f hf B hB
      calc
        _ = ∫ w, P[(fun w => f (Y (u+1) w)) | vectorBrownianFiltration n (finiteSchemeRestartElapsed s q u)] w ∂P :=
          integral_congr_ae hF.symm
        _ = _ := integral_condExp ((vectorBrownianFiltration n).le _)

end SKUpper

open MeasureTheory Set QuantitativePaper SpinGlass SpinGlass.Targets
open scoped ENNReal BigOperators

namespace SKUpper

set_option maxHeartbeats 1100000

theorem integral_parisiScheme_strictFuture_eq_clampedDepthSum {k : ℕ} (s : RSBScheme k)
    (q : Paper.Overlap) (i : ℕ) (hi : i ≤ k+1) (hq : (q:ℝ) ∈ Ico (s.q i) (s.q (i+1)))
    (G : Paper.Overlap → ℝ) :
    let S := vectorClampedScheme s q q.property
    let R (l : ℕ) := projIcc (0:ℝ) 1 zero_le_one (s.q (k+2-l))
    (∫ r in Ioi q, G r ∂(Paper.parisiSchemeMeasure s : Measure Paper.Overlap)) =
      ∑ l ∈ Finset.range (k+2-i), (observableDepthMass S l-observableDepthMass S (l+1))*G (R l) := by
  let S := vectorClampedScheme s q q.property
  let U (a : ℕ) := projIcc (0:ℝ) 1 zero_le_one (s.q (a+1))
  let R (l : ℕ) := projIcc (0:ℝ) 1 zero_le_one (s.q (k+2-l))
  let F (a : ℕ) := if i ≤ a then (s.m (a+1)-s.m a)*G (U a) else 0
  have hIntegral : (∫ r in Ioi q, G r ∂(Paper.parisiSchemeMeasure s : Measure Paper.Overlap)) =
      ∑ a ∈ Finset.range (k+1), F a := by
    rw [← integral_indicator measurableSet_Ioi]
    change (∫ r, (Ioi q).indicator G r ∂(Paper.parisiSchemeRawMeasure s)) = _
    unfold Paper.parisiSchemeRawMeasure
    rw [integral_finsetSum_measure]
    · rw [← Fin.sum_univ_eq_sum_range F]
      apply Finset.sum_congr rfl
      intro a _
      have ha : (a:ℕ) ≤ k := by have := a.isLt; omega
      have hU : U a = Paper.parisiSchemeAtom s a := by
        exact projIcc_of_mem zero_le_one ⟨s.q_nonneg (by omega),s.q_le_one (by omega)⟩
      have hmem : Paper.parisiSchemeAtom s a ∈ Ioi q ↔ i ≤ (a:ℕ) := by
        change (q:ℝ) < s.q ((a:ℕ)+1) ↔ _
        constructor
        · intro h
          by_contra! he
          exact (not_lt_of_ge ((s.q_mono' i (by omega) ((a:ℕ)+1) (by omega)).trans hq.1)) h
        · intro he
          exact hq.2.trans_le (s.q_mono' _ (by omega) _ (by omega))
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr (s.m_mono _ ha)),
        smul_eq_mul]
      by_cases h : i ≤ (a:ℕ)
      · rw [indicator_of_mem (hmem.mpr h), show F a = (s.m ((a:ℕ)+1)-s.m a)*G (U a) from ite_eq_left h, hU]
      · rw [indicator_of_notMem (hmem.not.mpr h),mul_zero,show F a=0 from ite_eq_right h]
    · intro a _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h0 : observableDepthMass S 0-observableDepthMass S 1 = 0 := by
    have hm : observableDepthMass S 1 = S.m ((k+1)+1) := observableDepthMass_succ S 0
    rw [show observableDepthMass S 0=1 from rfl, hm]
    simp only [S, vectorClampedScheme_mass_succ, s.m_top, sub_self]
  have hWeight (l : ℕ) (hl : l < k+1-i) :
      observableDepthMass S (l+1)-observableDepthMass S (l+1+1) =
        s.m (k-l+1)-s.m (k-l) := by
    simp only [observableDepthMass_succ,S]
    rw [show k+1+1-l=(k+1-l)+1 by omega,
      show k+1+1-(l+1)=(k-l)+1 by omega, vectorClampedScheme_mass_succ,
      vectorClampedScheme_mass_succ, show k+1-l=k-l+1 by omega]
  have hRef (l : ℕ) (hl : l < k+1-i) :
      F (k+1-1-l) = (observableDepthMass S (l+1)-observableDepthMass S (l+1+1))*G (R (l+1)) := by
    rw [hWeight l hl]
    have h : i ≤ k+1-1-l := by omega
    unfold F
    rw [ite_eq_left h]
    have hU : U (k+1-1-l) = R (l+1) := by
      unfold U R
      rw [show k+1-1-l+1=k+2-(l+1) by omega]
    rw [hU, show k+1-1-l=k-l by omega]
  have hlen : k+2-i=(k+1-i)+1 := by omega
  have hshort : (∑ l∈Finset.range (k+1-i), F (k+1-1-l)) =
      ∑ l∈Finset.range (k+1), F (k+1-1-l) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) ?_
    intro l hl hnl
    have hl' := Finset.mem_range.mp hl
    have hnl' : ¬l < k+1-i := fun t => hnl (Finset.mem_range.mpr t)
    exact ite_eq_right (by omega : ¬ i ≤ k+1-1-l)
  change (∫ r in Ioi q, G r ∂(Paper.parisiSchemeMeasure s : Measure Paper.Overlap)) =
      ∑ l∈Finset.range (k+2-i), (observableDepthMass S l-observableDepthMass S (l+1))*G (R l)
  rw [hIntegral, ← Finset.sum_range_reflect F (k+1), ← hshort, hlen, Finset.sum_range_succ']
  simp only [h0, zero_mul, zero_add, add_zero]
  exact Finset.sum_congr rfl (fun l hl => hRef l (Finset.mem_range.mp hl))

end SKUpper

namespace SKUpper

theorem finiteSchemeRestart_cell_drift {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (i : ℕ) (hi : i ≤ k+1)
    (r : ℝ≥0) (hr : (q:ℝ)+(r:ℝ) ∈ Ioo (s.q i) (s.q (i+1)))
    (ω : VectorDisorderBrownianSample n) :
    let ν := Paper.parisiSchemeMeasure s
    let c := (1-t)*β^2
    let X := vectorRestartState ν β t ht.le q p x
    vectorAdditiveDrift (vectorRestartDriftData ν β t ht.le q p)
      (Real.sqrt c) x (vectorRestartHorizon q) r ω =
      c • (s.m i • gradient (vectorColeHopfStep (c*(s.q (i+1)-((q:ℝ)+(r:ℝ)))) (s.m i)
        (vectorRecursion s β t p (k+1-i))) (X r ω)) := by
  let ν := Paper.parisiSchemeMeasure s
  let c := (1-t)*β^2
  let X := vectorRestartState ν β t ht.le q p x
  have hr1 : (q:ℝ)+(r:ℝ) ≤ 1 := hr.2.le.trans (s.q_le_one (by omega))
  have hrr : r ≤ vectorRestartHorizon q := by
    rw [←NNReal.coe_le_coe,vectorRestartHorizon,Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
    linarith
  change vectorAdditiveDrift (vectorRestartDriftData ν β t ht.le q p)
      (Real.sqrt c) x (vectorRestartHorizon q) r ω = _
  rw [vectorAdditiveDrift, ite_eq_left hrr]
  change vectorMeasureDrift ν β t ht.le ((q:ℝ).toNNReal+r) p (X r ω) = _
  unfold vectorMeasureDrift
  rw [NNReal.coe_add,Real.coe_toNNReal (q:ℝ) q.property.1,
    vectorMeasureGradient_scheme_eq_finite hn s β t hβ ht, Paper.parisiCDF_scheme_cell s hi ⟨hr.1.le,hr.2⟩,
    projIcc_of_mem _ ⟨add_nonneg q.property.1 r.coe_nonneg,hr1⟩,
    vectorTailRecursion_eq_finiteCell s β t ((q:ℝ)+r) p i hi ⟨hr.1.le,hr.2.le⟩]
  simp only [smul_smul]
  rfl

def finiteSchemeRestartSpinMean {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (i : ℕ)
    (v : QuantitativePaper.Configuration n → ℝ) (r : ℝ≥0) : Field n → ℝ :=
  vectorStepResponse (((1-t)*β^2)*((s.q (i+1)-(q:ℝ))-(r:ℝ))) (s.m i)
    (vectorRecursion s β t p (k+1-i)) (fun y => vectorBackwardMean s β t v (i+1) (p,y))

theorem finiteSchemeRestart_cell_spin_coordinate_cross_past {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (i : ℕ) (hi : i ≤ k+1) (v : QuantitativePaper.Configuration n → ℝ)
    (a b : ℝ≥0) (hab : a ≤ b) (ha : s.q i ≤ (q:ℝ)+(a:ℝ))
    (hb : (q:ℝ)+(b:ℝ) < s.q (i+1))
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n a] Z) (C : ℝ≥0) (hC : ∀ w, ‖Z w‖ ≤ C)
    (l : Fin n) :
    let P := vectorDisorderBrownianMeasure n
    let X := vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le q p x
    let R := finiteSchemeRestartSpinMean s β t q p i v
    (∫ w, (R b (X b w) - R a (X a w)) * (Z w * disorderVectorBrownianIncrement a b w l) ∂P) =
      ∫ w,(∫ r in Ioc a b, Z w * (Real.sqrt ((1-t)*β^2) *
        fderiv ℝ (R r) (X r w) (EuclideanSpace.single l 1)) ∂nonnegativeLebesgueMeasure) ∂P := by
  let ν := Paper.parisiSchemeMeasure s
  let X := vectorRestartState ν β t ht.le q p x
  let c : ℝ := (1-t)*β^2
  let Q : ℝ := s.q (i+1)-(q:ℝ)
  let d := vectorAdditiveDrift (vectorRestartDriftData ν β t ht.le q p)
    (Real.sqrt c) x (vectorRestartHorizon q)
  let U : VectorParameter n → ℝ := fun y => vectorRecursion s β t p (k+1-i) y.2
  let V : VectorParameter n → ℝ := fun y => vectorBackwardMean s β t v (i+1) (p,y.2)
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t v (i+1)
  let data : VectorJointResponseTestData U V :=
    ((vectorRecursionJointResponseData s β t (k+1-i) hG).fieldData p).fixedParameter
  have hc : 0 < c := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ)
  have hbQ : (b:ℝ) < Q := by dsimp only [Q]; linarith
  have hIto : VectorItoCharacteristics X d (Real.sqrt c) :=
    vectorItoCharacteristics_vectorRestartState ν β t ht.le q p x
  have hd (r : ℝ≥0) (hr : r ∈ Ioc a b) (w : VectorDisorderBrownianSample n) :
      d r w = c • (s.m i • gradient
        (vectorColeHopfStep (c*(Q-r)) (s.m i) (fun y => U (w.1,y))) (X r w)) := by
    have hr₁ : (a:ℝ) < r := hr.1
    have hr₂ : (r:ℝ) ≤ b := hr.2
    have hrCell : (q:ℝ)+(r:ℝ) ∈ Ioo (s.q i) (s.q (i+1)) := ⟨by linarith, by linarith⟩
    have hvar : Q-(r:ℝ) = s.q (i+1)-((q:ℝ)+(r:ℝ)) := by dsimp only [Q]; ring
    rw [hvar]
    exact finiteSchemeRestart_cell_drift hn s β t hβ ht q p x i hi r hrCell w
  exact vectorJointResponse_cell_coordinate_cross_past data hIto (Real.sq_sqrt hc.le) hc
    a b hab hbQ hd Z hZ C hC l

end SKUpper

namespace SKUpper

theorem clamped_startMean_eq_nodeBackwardMean {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ)
    (u : ℕ) (hu : u ≤ k+2) (hq : (q:ℝ) = s.q u) :
    vectorBackwardMean (vectorClampedScheme s q q.property) β t v 1 (p,x) =
      vectorBackwardMean s β t v u (p,x) := by
  let S := vectorClampedScheme s q q.property
  let L := k+2-u
  have hq' : (q:ℝ) = s.q (k+2-L) := by
    rw [show k+2-L=u by dsimp only [L]; omega,hq]
  have hs := vectorConditionalMean_clamped_suffix s β t q p v L (by dsimp only [L]; omega)
    hq'.ge (k+2) le_rfl (by dsimp only [L]; omega)
  have hp := vectorConditionalMean_clamped_prefix s β t q p v L
    (by dsimp only [L]; omega) hq'.le
  change vectorConditionalMean S β t p (fun _ => 0) v (k+2) 0 x =
    vectorConditionalMean s β t p (fun _ => 0) v L 0 x
  exact congrFun (hs.trans hp) x

def schemeEndpointSpinCovariance {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (v w : QuantitativePaper.Configuration n → ℝ)
    (x : VectorState n) : ℝ :=
  let K := cavityVectorEndpointSpinKernel (Paper.parisiSchemeMeasure s) β t ht q x
  (∫ σ, v σ*w σ ∂K) - (∫ σ, v σ ∂K) * ∫ σ, w σ ∂K

def finiteSchemeRestartFreshCovariance {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (v w : QuantitativePaper.Configuration n → ℝ) (r : Paper.Overlap) : ℝ :=
  ∫ ω, schemeEndpointSpinCovariance s β t ht r v w
    (p,vectorRestartState (Paper.parisiSchemeMeasure s) β t ht q p x
      ((r:ℝ)-(q:ℝ)).toNNReal ω) ∂vectorDisorderBrownianMeasure n

theorem hasDerivAt_scheme_restart_spin_event_coordinate_integral_of_kernels {n k : ℕ}
    (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (hEndpoint : ∀ (r : Paper.Overlap) (z : VectorState n) (f : QuantitativePaper.Configuration n → ℝ),
      (∫ σ, f σ ∂cavityVectorEndpointSpinKernel (Paper.parisiSchemeMeasure s) β t ht r z) =
        vectorBackwardMean (vectorClampedScheme s r r.property) β t f 1 z)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (hTransition : ∀ u : ℕ, u ≤ k+1 →
      ∀ (f : VectorState n → ℝ), Measurable f → ∀ B : ℝ, (∀ y, ‖f y‖ ≤ B) →
        (vectorDisorderBrownianMeasure n)[(fun w => f (finiteSchemeRestartJointState s β t ht q p x (u+1) w)) |
            vectorBrownianFiltration n (finiteSchemeRestartElapsed s q u)] =ᵐ[vectorDisorderBrownianMeasure n]
          fun w => ∫ y, f y ∂vectorProfileKernel (vectorClampedScheme s q q.property) β t (u+1)
            (finiteSchemeRestartJointState s β t ht q p x u w))
    (i : ℕ) (hi : i ≤ k+1) (hq : (q:ℝ) ∈ Ico (s.q i) (s.q (i+1)))
    (l : Fin n) (selected : QuantitativePaper.Configuration n → Bool) :
    let ν := Paper.parisiSchemeMeasure s
    let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
    let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    HasDerivAt (fun y : ℝ => ∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht q
      (p,x+y • EuclideanSpace.single l 1))
      (Paper.parisiCDF ν q * schemeEndpointSpinCovariance s β t ht q v w (p,x) +
        ∫ r in Ioi q, finiteSchemeRestartFreshCovariance s β t ht q p x v w r ∂(ν : Measure Paper.Overlap)) 0 := by
  let ν := Paper.parisiSchemeMeasure s
  let S := vectorClampedScheme s q q.property
  let L := k+2-i
  let R (z : ℕ) := projIcc (0:ℝ) 1 zero_le_one (s.q (k+2-z))
  let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
  let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
  let G := finiteSchemeRestartFreshCovariance s β t ht q p x v w
  have hL : k+1+2-(i+1) = L := by dsimp only [L]; omega
  have hMass : observableDepthMass S L = Paper.parisiCDF ν q := by
    rw [Paper.parisiCDF_scheme_cell s hi hq, observableDepthMass, ite_eq_right (by dsimp only [L]; omega : L ≠ 0),
      show k+1+2-L=i+1 by dsimp only [L]; omega]
    exact vectorClampedScheme_mass_succ s q q.property i
  have hv (σ : QuantitativePaper.Configuration n) : |v σ| ≤ 1 := by simp [v]
  have hw (σ : QuantitativePaper.Configuration n) : |w σ| ≤ 1 := by by_cases h : selected σ <;> simp [w,h]
  have hCurrentMean (z : VectorState n) (d : QuantitativePaper.Configuration n → ℝ) :
      (∫ σ,d σ ∂cavityVectorEndpointSpinKernel ν β t ht q z) = vectorBackwardMean S β t d (i+1) z := by
    rw [hEndpoint]
    exact (clampedBackwardMean_openCell s β t q z.1 d i hi ⟨hq.1,hq.2.le⟩ z.2).1
  have hCurrent : finiteRestartEventCrossCovariance S β t v w L (p,x) =
      schemeEndpointSpinCovariance s β t ht q v w (p,x) := by
    dsimp only [schemeEndpointSpinCovariance, finiteRestartEventCrossCovariance, vectorConditionalCrossCovariance]
    rw [hCurrentMean (p,x) v, hCurrentMean (p,x) w, hCurrentMean (p,x) (fun σ => v σ*w σ)]
    simp only [vectorBackwardMean, hL]
  have hAtoms := integral_parisiScheme_strictFuture_eq_clampedDepthSum s q i hi hq G
  have hFuture : finiteRestartEventFutureCrossCovariance S β t v w L (p,x) =
      ∫ r in Ioi q,G r ∂(ν : Measure Paper.Overlap) := by
    rw [hAtoms]
    unfold finiteRestartEventFutureCrossCovariance
    apply Finset.sum_congr rfl
    intro z hz
    congr 1
    let u := k+2-z
    have hu : u ≤ k+2 := Nat.sub_le _ _
    have hz' := Finset.mem_range.mp hz
    have hiu : i+1 ≤ u := by dsimp only [u,L] at *; omega
    have hr : (R z:ℝ) = s.q u := congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨s.q_nonneg hu,s.q_le_one hu⟩)
    have hqr : (q:ℝ) ≤ s.q u := hq.2.le.trans (s.q_mono' u hu (i+1) hiu)
    let f := finiteRestartEventCrossCovariance S β t v w z
    have hf : Measurable f := finiteRestartEventCrossCovariance_measurable S β t v w z
    have hb (y : VectorState n) : ‖f y‖ ≤ 2 := by
      simpa only [Real.norm_eq_abs, f] using finiteRestartEventCrossCovariance_abs_le S β t v w hv hw z y
    have hPair := finiteSchemeRestart_futureExpectation_of_transition s β t ht q p x hTransition
      i hq.1 u (by omega) hu f hf 2 hb
    unfold vectorFiniteFutureExpectation at hPair
    rw [show k+1+2-(u+1)=z by dsimp only [u]; omega, show u+1-(i+1)=L-z by dsimp only [u,L]; omega] at hPair
    refine hPair.trans ?_
    have hNode (d : QuantitativePaper.Configuration n → ℝ) (y : VectorState n) :
        (∫ σ,d σ ∂cavityVectorEndpointSpinKernel ν β t ht (R z) y) =
          vectorConditionalMean S β t y.1 (fun _ => 0) d z 0 y.2 := by
      rw [hEndpoint, clamped_startMean_eq_nodeBackwardMean s β t (R z) y.1 y.2 d u hu hr,
        ← clampedBackwardMean_eq_nodeBackwardMean s β t q y.1 y.2 d u hu hqr]
      simp only [vectorBackwardMean, S, show k+1+2-(u+1)=z by dsimp only [u];omega]
    have hCov (y : VectorState n) : f y = schemeEndpointSpinCovariance s β t ht (R z) v w y := by
      dsimp only [f, schemeEndpointSpinCovariance, finiteRestartEventCrossCovariance, vectorConditionalCrossCovariance]
      rw [hNode v y, hNode w y, hNode (fun σ => v σ*w σ) y]
    have htime : finiteSchemeRestartElapsed s q u = ((R z:ℝ)-(q:ℝ)).toNNReal := by
      unfold finiteSchemeRestartElapsed
      rw [max_eq_right hqr, ← hr]
    unfold G finiteSchemeRestartFreshCovariance
    apply integral_congr_ae
    filter_upwards with ω
    rw [hCov]
    simp only [finiteSchemeRestartJointState, vectorRestartJointState, htime, R]
  have hd := hasDerivAt_finiteRestartConstantEvent_coordinate S β t p x l (i+1) selected
  dsimp only at hd
  rw [hL,hMass,hCurrent,hFuture] at hd
  have he (y : ℝ) := hCurrentMean (p,x+y • EuclideanSpace.single l 1) w
  rw [← funext he] at hd
  exact hd

end SKUpper

namespace SKUpper

theorem scheme_endpointMean_eq_openCellResponse {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ)
    (i : ℕ) (hi : i ≤ k+1) (hq : (q:ℝ) ∈ Icc (s.q i) (s.q (i+1))) :
    (∫ σ, v σ ∂cavityVectorEndpointSpinKernel (Paper.parisiSchemeMeasure s) β t ht.le q (p,x)) =
    vectorStepResponse (((1-t)*β^2)*(s.q (i+1)-(q:ℝ))) (s.m i)
      (vectorRecursion s β t p (k+1-i)) (fun y => vectorBackwardMean s β t v (i+1) (p,y)) x := by
  rw [scheme_endpointMean_eq_clampedBackwardMean hn s β t hβ ht q p x v]
  have h := clampedBackwardMean_openCell s β t q p v i hi hq x
  exact h.1.trans h.2

theorem hasDerivAt_scheme_restart_spin_event_coordinate_integral {n k : ℕ}
    (hn : 0 < n) (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (i : ℕ) (hi : i ≤ k+1) (hq : (q:ℝ) ∈ Ico (s.q i) (s.q (i+1)))
    (l : Fin n) (selected : QuantitativePaper.Configuration n → Bool) :
    let ν := Paper.parisiSchemeMeasure s
    let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
    let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    HasDerivAt (fun y : ℝ => ∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le q
      (p,x+y • EuclideanSpace.single l 1))
      (Paper.parisiCDF ν q * schemeEndpointSpinCovariance s β t ht.le q v w (p,x) +
        ∫ r in Ioi q, finiteSchemeRestartFreshCovariance s β t ht.le q p x v w r ∂(ν : Measure Paper.Overlap)) 0 := by
  refine hasDerivAt_scheme_restart_spin_event_coordinate_integral_of_kernels s β t ht.le
    (fun r z f => scheme_endpointMean_eq_clampedBackwardMean hn s β t hβ ht r z.1 z.2 f)
    q p x ?_ i hi hq l selected
  intro u hu f hf B hB
  exact vectorRestartScheme_transition_condExp hn s β t hβ ht q p x u hu f hf B hB

end SKUpper

namespace SKUpper

theorem finiteSchemeRestart_cell_event_coordinate_cross_past {n k : ℕ}
    (hn : 0 < n) (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (q : Paper.Overlap) (p : Couplings n × ℝ) (x : Field n)
    (i : ℕ) (hi : i ≤ k+1) (selected : QuantitativePaper.Configuration n → Bool)
    (a b : ℝ≥0) (hab : a ≤ b) (ha : s.q i ≤ (q:ℝ)+(a:ℝ))
    (hb : (q:ℝ)+(b:ℝ) < s.q (i+1))
    (Z : VectorDisorderBrownianSample n → ℝ)
    (hZ : Measurable[vectorBrownianFiltration n a] Z) (C : ℝ≥0) (hC : ∀ ω, ‖Z ω‖ ≤ C)
    (l : Fin n) :
    let P := vectorDisorderBrownianMeasure n
    let ν := Paper.parisiSchemeMeasure s
    let X := vectorRestartState ν β t ht.le q p x
    let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
    let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    let Q (r : ℝ≥0) := projIcc (0:ℝ) 1 zero_le_one ((q:ℝ)+(r:ℝ))
    let M (r : ℝ≥0) (ω : VectorDisorderBrownianSample n) :=
      ∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q r) (p,X r ω)
    (∫ ω, (M b ω - M a ω) * (Z ω * disorderVectorBrownianIncrement a b ω l) ∂P) =
      ∫ ω, (∫ r in Ioc a b, Z ω * (Real.sqrt ((1-t)*β^2) *
        (Paper.parisiCDF ν (Q r) * schemeEndpointSpinCovariance s β t ht.le (Q r) v w (p,X r ω) +
          ∫ u in Ioi (Q r), finiteSchemeRestartFreshCovariance s β t ht.le (Q r) p (X r ω) v w u
            ∂(ν : Measure Paper.Overlap))) ∂nonnegativeLebesgueMeasure) ∂P := by
  let P := vectorDisorderBrownianMeasure n
  let ν := Paper.parisiSchemeMeasure s
  let X := vectorRestartState ν β t ht.le q p x
  let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
  let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
  let Q (r : ℝ≥0) := projIcc (0:ℝ) 1 zero_le_one ((q:ℝ)+(r:ℝ))
  let R := finiteSchemeRestartSpinMean s β t q p i w
  have hTime (r : ℝ≥0) (hr : r ≤ b) : (Q r:ℝ) = (q:ℝ)+(r:ℝ) := by
    have h1 : (q:ℝ)+(r:ℝ) ≤ 1 := (add_le_add (le_refl (q:ℝ)) (show (r:ℝ) ≤ b from hr)).trans
      (hb.le.trans (s.q_le_one (by omega)))
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨add_nonneg q.property.1 r.coe_nonneg,h1⟩)
  have hCell (r : ℝ≥0) (har : a ≤ r) (hrb : r ≤ b) : (Q r:ℝ) ∈ Ico (s.q i) (s.q (i+1)) := by
    rw [hTime r hrb]
    exact ⟨ha.trans (add_le_add (le_refl _) (show (a:ℝ) ≤ r from har)),
      (add_le_add (le_refl _) (show (r:ℝ) ≤ b from hrb)).trans_lt hb⟩
  have hValue (r : ℝ≥0) (har : a ≤ r) (hrb : r ≤ b) (y : Field n) :
      R r y = (∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q r) (p,y)) := by
    have hr := hCell r har hrb
    have hh := scheme_endpointMean_eq_openCellResponse hn s β t hβ ht (Q r) p y w i hi ⟨hr.1,hr.2.le⟩
    rw [hTime r hrb] at hh
    unfold R finiteSchemeRestartSpinMean
    rw [show s.q (i+1)-(q:ℝ)-(r:ℝ) = s.q (i+1)-((q:ℝ)+(r:ℝ)) by ring]
    exact hh.symm
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t w (i+1)
  let data := vectorRecursionJointResponseData s β t (k+1-i) hG
  have hDiff (r : ℝ≥0) : Differentiable ℝ (R r) :=
    (((data.jointBounds (s.m i)).fieldBounds p).responseRegularity _).differentiable (by norm_num)
  have hDerivative (r : ℝ≥0) (har : a ≤ r) (hrb : r ≤ b) (y : Field n) :
      fderiv ℝ (R r) y (EuclideanSpace.single l 1) =
        Paper.parisiCDF ν (Q r) * schemeEndpointSpinCovariance s β t ht.le (Q r) v w (p,y) +
          ∫ u in Ioi (Q r), finiteSchemeRestartFreshCovariance s β t ht.le (Q r) p y v w u
            ∂(ν : Measure Paper.Overlap) := by
    have h₁ := hasDerivAt_affine_line (R r) (hDiff r) y (EuclideanSpace.single l 1) 0
    have h₂ := hasDerivAt_scheme_restart_spin_event_coordinate_integral hn s β t hβ ht
      (Q r) p y i hi (hCell r har hrb) l selected
    have he : (fun h : ℝ => R r (y+h • EuclideanSpace.single l 1)) =
        fun h => ∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q r)
          (p,y+h • EuclideanSpace.single l 1) := funext fun h => hValue r har hrb _
    rw [he] at h₁
    simpa only [zero_smul,add_zero] using h₁.unique h₂
  have hCross := finiteSchemeRestart_cell_spin_coordinate_cross_past hn s β t hβ ht q p x i hi w
    a b hab ha hb Z hZ C hC l
  dsimp only at hCross ⊢
  change (∫ ω, ((∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q b) (p,X b ω)) -
      ∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le (Q a) (p,X a ω)) *
      (Z ω*disorderVectorBrownianIncrement a b ω l) ∂P) = _
  simp_rw [← hValue b hab le_rfl, ← hValue a le_rfl hab]
  refine hCross.trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact congrArg (fun u : ℝ => Z ω*(Real.sqrt ((1-t)*β^2)*u)) (hDerivative r hr.1.le hr.2 (X r ω))

end SKUpper
