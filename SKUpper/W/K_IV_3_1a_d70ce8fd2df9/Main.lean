module
public import SKUpper.Statements.IV.ActualCurvatureParts
public import SKUpper.Statements.IV.ActualCurvatureSupport
public import HexagonPaper.CurrentScalarBasics
public import HexagonPaper.VariancePressureScalarJetTimeBounds
public import QuantitativeFollowup.SupportingPrintedScalarStabilityChains

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal Topology

namespace SKUpper

public theorem W.K_IV_3_1a_d70ce8fd2df9.main :
    ActualCurvatureActualSpeedJetsStatement → ActualCurvatureCurvatureIntervalStatement →
      ActualCurvatureMomentBoundsStatement := by
  intro hspeed hcurvature β hβ
  obtain ⟨K, hKpos, hKbound⟩ :=
    HexagonPaper.currentScalarPositiveSpatialJetBound β (by linarith) 4 (by norm_num)
  let C : ℝ := 2 * K ^ 2 * (β ^ 2 + β ^ 4)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro d hd μ p hp
    have hβpos : 0 < β := by linarith
    have hd0 : 0 ≤ d := (by positivity : 0 ≤ β ^ 2 / 2).trans hd.1
    have hdpos : 0 < d := lt_of_lt_of_le (by positivity : 0 < β ^ 2 / 2) hd.1
    have hγ : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
    rcases hspeed β hβ d hd μ with ⟨_, hjets, hstate, _, _⟩
    rcases hcurvature β hβ d hd μ with ⟨hints, _⟩
    have hDint : Integrable (fun ω => FRSB.D (Real.sqrt d) μ p ω ^ 2)
        Paper.canonicalBrownianMeasure := (hints p hp).1
    have hCint : Integrable (fun ω => FRSB.C (Real.sqrt d) μ p ω ^ 3)
        Paper.canonicalBrownianMeasure := (hints p hp).2

    have hjet4 (x : ℝ) :
        ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 4 p x‖ ≤ K := by
      rw [hjets 4 p hp x]
      exact hKbound d hd μ p x hp

    have hjet3zero : FRSB.parisiSpatialJet (Real.sqrt d) μ 3 p 0 = 0 := by
      rw [hjets 3 p hp 0]
      have hodd := FRSB.parisiPotential_iteratedDeriv_parity
        (Real.sqrt d) μ p hp 3 0
      norm_num at hodd
      linarith

    have hspace (x : ℝ) :
        ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 3 p x‖ ≤ K * ‖x‖ := by
      have hmean :
          ‖FRSB.parisiSpatialJet (Real.sqrt d) μ 3 p x -
              FRSB.parisiSpatialJet (Real.sqrt d) μ 3 p 0‖ ≤ K * ‖x - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun y _ => (FRSB.hasDerivAt_parisiSpatialJet_succ
            (Real.sqrt d) μ 2 p y).differentiableAt)
          (fun y _ => by
            rw [(FRSB.hasDerivAt_parisiSpatialJet_succ
              (Real.sqrt d) μ 2 p y).deriv]
            exact hjet4 y)
          convex_univ (Set.mem_univ 0) (Set.mem_univ x)
      simpa [hjet3zero] using hmean

    have hCspace (x : ℝ) :
        0 ≤ FRSB.parisiSpatialJet (Real.sqrt d) μ 2 p x ∧
          FRSB.parisiSpatialJet (Real.sqrt d) μ 2 p x ≤ 1 := by
      have h2id :
          iteratedDeriv 2 (fun y => Paper.parisiPotential (Real.sqrt d) μ (p, y)) x =
            Paper.parisiHessian (Real.sqrt d) μ (p, x) := by
        simpa only [iteratedDeriv_one, Paper.parisiHessian] using
          Paper.iteratedDeriv_parisiPotential_eq_gradient
            (Real.sqrt d) μ 1 p x hp
      have hprinted := QuantitativeFollowup.supporting_printed_scalar_spatial_bounds
        (Real.sqrt d) hγ μ p x hp
      rw [hjets 2 p hp x, h2id]
      exact ⟨hprinted.2.1, hprinted.2.2.1.trans hprinted.2.2.2⟩

    have hMbound (s : ℝ) (ω : Paper.BrownianSample) :
        ‖FRSB.M (Real.sqrt d) μ s ω‖ ≤ 1 := by
      simpa only [FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one] using
        Paper.norm_parisiGradient_le_one (Real.sqrt d) μ
          (s, FRSB.optimalStateReal (Real.sqrt d) μ ω s)

    let drift : Paper.BrownianSample → ℝ := fun ω =>
      ∫ s in (0 : ℝ)..p, d * Paper.parisiCDF μ s * FRSB.M (Real.sqrt d) μ s ω
    let brown : Paper.BrownianSample → ℝ := fun ω =>
      Real.sqrt d * Paper.canonicalBrownian p.toNNReal ω

    have hforce (s : ℝ) (ω : Paper.BrownianSample) :
        ‖d * Paper.parisiCDF μ s * FRSB.M (Real.sqrt d) μ s ω‖ ≤ d := by
      have hcdf : ‖Paper.parisiCDF μ s‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Paper.parisiCDF_nonneg μ s)]
        exact Paper.parisiCDF_le_one μ s
      have hcprod : d * ‖Paper.parisiCDF μ s‖ ≤ d := by
        calc
          d * ‖Paper.parisiCDF μ s‖ ≤ d * 1 := mul_le_mul_of_nonneg_left hcdf hd0
          _ = d := by ring
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hd0]
      calc
        (d * ‖Paper.parisiCDF μ s‖) * ‖FRSB.M (Real.sqrt d) μ s ω‖ ≤
            d * ‖FRSB.M (Real.sqrt d) μ s ω‖ :=
          mul_le_mul_of_nonneg_right hcprod (norm_nonneg _)
        _ ≤ d * 1 := mul_le_mul_of_nonneg_left (hMbound s ω) hd0
        _ = d := by ring

    have hdrift (ω : Paper.BrownianSample) : ‖drift ω‖ ≤ d * p := by
      calc
        ‖drift ω‖ ≤ d * |p - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => hforce s ω)
        _ = d * p := by rw [sub_zero, abs_of_nonneg hp.1]

    have hbrownMem :
        MemLp brown 2 Paper.canonicalBrownianMeasure := by
      have hgauss :=
        (Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval
          p.toNNReal).memLp_two
      simpa [brown, mul_comm] using hgauss.const_mul (Real.sqrt d)
    have hbrownInt : Integrable (fun ω => brown ω ^ 2) Paper.canonicalBrownianMeasure :=
      hbrownMem.integrable_sq
    have hbrownEq :
        (∫ ω, brown ω ^ 2 ∂Paper.canonicalBrownianMeasure) = d * p := by
      have hinc := FRSB.integral_square_scaledBrownian_increment
        (Real.sqrt d) 0 p.toNNReal (by simp)
      calc
        (∫ ω, brown ω ^ 2 ∂Paper.canonicalBrownianMeasure) =
            ∫ ω, (Real.sqrt d * (Paper.canonicalBrownian p.toNNReal ω -
              Paper.canonicalBrownian 0 ω)) ^ 2 ∂Paper.canonicalBrownianMeasure := by
                congr 1
                funext ω
                simp [brown]
        _ = (Real.sqrt d) ^ 2 * ((p.toNNReal : ℝ) - 0) := hinc
        _ = d * p := by rw [Real.sq_sqrt hd0, sub_zero, Real.coe_toNNReal _ hp.1]

    have hstateEq (ω : Paper.BrownianSample) :
        FRSB.optimalStateReal (Real.sqrt d) μ ω p = brown ω + drift ω := by
      simpa [brown, drift] using hstate ω p hp

    have hstateNorm (ω : Paper.BrownianSample) :
        ‖FRSB.optimalStateReal (Real.sqrt d) μ ω p‖ ≤ ‖brown ω‖ + d * p := by
      rw [hstateEq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (hdrift ω))

    have hpointwise (ω : Paper.BrownianSample) :
        (FRSB.D (Real.sqrt d) μ p ω) ^ 2 ≤
          2 * K ^ 2 * brown ω ^ 2 + 2 * K ^ 2 * (d * p) ^ 2 := by
      have hDnorm :
          ‖FRSB.D (Real.sqrt d) μ p ω‖ ≤
            K * ‖FRSB.optimalStateReal (Real.sqrt d) μ ω p‖ := by
        simpa only [FRSB.D, FRSB.jetProcess] using
          hspace (FRSB.optimalStateReal (Real.sqrt d) μ ω p)
      have hDabs :
          |FRSB.D (Real.sqrt d) μ p ω| ≤ K * (‖brown ω‖ + d * p) := by
        rw [← Real.norm_eq_abs]
        exact hDnorm.trans (mul_le_mul_of_nonneg_left (hstateNorm ω) hKpos.le)
      have hRnonneg : 0 ≤ K * (‖brown ω‖ + d * p) :=
        mul_nonneg hKpos.le (add_nonneg (norm_nonneg _) (mul_nonneg hd0 hp.1))
      have hDsquare :
          (FRSB.D (Real.sqrt d) μ p ω) ^ 2 ≤ (K * (‖brown ω‖ + d * p)) ^ 2 := by
        rw [← sq_abs]
        nlinarith [mul_nonneg (sub_nonneg.mpr hDabs)
          (add_nonneg (abs_nonneg (FRSB.D (Real.sqrt d) μ p ω)) hRnonneg)]
      have htriangle :
          (‖brown ω‖ + d * p) ^ 2 ≤ 2 * brown ω ^ 2 + 2 * (d * p) ^ 2 := by
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|brown ω| - d * p), sq_abs (brown ω)]
      calc
        (FRSB.D (Real.sqrt d) μ p ω) ^ 2 ≤
            (K * (‖brown ω‖ + d * p)) ^ 2 := hDsquare
        _ = K ^ 2 * (‖brown ω‖ + d * p) ^ 2 := by ring
        _ ≤ K ^ 2 * (2 * brown ω ^ 2 + 2 * (d * p) ^ 2) :=
          mul_le_mul_of_nonneg_left htriangle (sq_nonneg K)
        _ = 2 * K ^ 2 * brown ω ^ 2 + 2 * K ^ 2 * (d * p) ^ 2 := by ring

    have hmajorInt :
        Integrable (fun ω => 2 * K ^ 2 * brown ω ^ 2 + 2 * K ^ 2 * (d * p) ^ 2)
          Paper.canonicalBrownianMeasure := by
      exact (hbrownInt.const_mul (2 * K ^ 2)).add (integrable_const _)
    have hmajorIntegral :
        (∫ ω, 2 * K ^ 2 * brown ω ^ 2 + 2 * K ^ 2 * (d * p) ^ 2
          ∂Paper.canonicalBrownianMeasure) =
            2 * K ^ 2 * (d * p) + 2 * K ^ 2 * (d * p) ^ 2 := by
      rw [integral_add (hbrownInt.const_mul (2 * K ^ 2)) (integrable_const _)]
      rw [integral_const_mul, hbrownEq]
      simp
    have hAupperRaw := integral_mono hDint hmajorInt hpointwise
    have hdSq : d ^ 2 ≤ β ^ 4 := by
      have hmul := mul_le_mul hd.2 hd.2 hd0 (sq_nonneg β)
      nlinarith
    have hpSq : p ^ 2 ≤ p := by nlinarith [hp.1, hp.2]
    have hdp : d * p ≤ β ^ 2 * p := mul_le_mul_of_nonneg_right hd.2 hp.1
    have hdpSq : d ^ 2 * p ^ 2 ≤ β ^ 4 * p := by
      calc
        d ^ 2 * p ^ 2 ≤ β ^ 4 * p ^ 2 := mul_le_mul_of_nonneg_right hdSq (sq_nonneg p)
        _ ≤ β ^ 4 * p := mul_le_mul_of_nonneg_left hpSq (by positivity)
    have hAupper : actualScalarCurvatureA d μ p ≤ C * p := by
      unfold actualScalarCurvatureA
      calc
        (∫ ω, FRSB.D (Real.sqrt d) μ p ω ^ 2 ∂Paper.canonicalBrownianMeasure) ≤
            2 * K ^ 2 * (d * p) + 2 * K ^ 2 * (d * p) ^ 2 := by
              rw [← hmajorIntegral]
              exact hAupperRaw
        _ ≤ 2 * K ^ 2 * (β ^ 2 * p) + 2 * K ^ 2 * (β ^ 4 * p) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hdp (by positivity))
                (mul_le_mul_of_nonneg_left (by nlinarith [hdpSq]) (by positivity))
        _ = C * p := by dsimp [C]; ring

    have hA_nonneg : 0 ≤ actualScalarCurvatureA d μ p := by
      unfold actualScalarCurvatureA
      exact integral_nonneg (fun ω => sq_nonneg (FRSB.D (Real.sqrt d) μ p ω))

    have hCcube (ω : Paper.BrownianSample) :
        0 ≤ (FRSB.C (Real.sqrt d) μ p ω) ^ 3 ∧
          (FRSB.C (Real.sqrt d) μ p ω) ^ 3 ≤ 1 := by
      have hc := hCspace (FRSB.optimalStateReal (Real.sqrt d) μ ω p)
      have hcSq : (FRSB.C (Real.sqrt d) μ p ω) ^ 2 ≤
          FRSB.C (Real.sqrt d) μ p ω := by
        have hjetSq :
            (FRSB.parisiSpatialJet (Real.sqrt d) μ 2 p
                (FRSB.optimalStateReal (Real.sqrt d) μ ω p)) ^ 2 ≤
              FRSB.parisiSpatialJet (Real.sqrt d) μ 2 p
                (FRSB.optimalStateReal (Real.sqrt d) μ ω p) := by
          nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
        simpa only [FRSB.C, FRSB.jetProcess] using hjetSq
      constructor
      · positivity [hc.1]
      · calc
          (FRSB.C (Real.sqrt d) μ p ω) ^ 3 ≤
              FRSB.C (Real.sqrt d) μ p ω := by
                calc
                  _ = FRSB.C (Real.sqrt d) μ p ω *
                      (FRSB.C (Real.sqrt d) μ p ω) ^ 2 := by ring
                  _ ≤ FRSB.C (Real.sqrt d) μ p ω * FRSB.C (Real.sqrt d) μ p ω :=
                    mul_le_mul_of_nonneg_left hcSq hc.1
                  _ = (FRSB.C (Real.sqrt d) μ p ω) ^ 2 := by ring
                  _ ≤ FRSB.C (Real.sqrt d) μ p ω := hcSq
          _ ≤ 1 := hc.2

    have hB_nonneg : 0 ≤ actualScalarCurvatureB d μ p := by
      unfold actualScalarCurvatureB
      exact integral_nonneg (fun ω => (hCcube ω).1)
    have hBupper : actualScalarCurvatureB d μ p ≤ 1 := by
      unfold actualScalarCurvatureB
      calc
        (∫ ω, FRSB.C (Real.sqrt d) μ p ω ^ 3 ∂Paper.canonicalBrownianMeasure) ≤
            ∫ ω, (1 : ℝ) ∂Paper.canonicalBrownianMeasure :=
          integral_mono hCint (integrable_const _) (fun ω => (hCcube ω).2)
        _ = 1 := by simp

    exact ⟨hA_nonneg, hAupper, hB_nonneg, hBupper⟩

end SKUpper
end
