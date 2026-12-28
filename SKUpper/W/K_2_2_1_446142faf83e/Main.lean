module
public import SKUpper.Statements.I.ScalarReferenceComparison
public import SKUpper.Native.PhysicalDictionary
public import SKUpper.Statements.I.OrdinaryShell
import QuantitativeFollowup.SmallIntervalVariance

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators

private theorem interpolation_quantile_upper
    (β : ℝ) (C : ℝ) (hC : 0 < C)
    (hCDF : ∀ μ : Paper.ParisiMeasure, ∀ p ∈ Icc (0 : ℝ) 1,
      Paper.parisiCDF μ p ≤ C * (p + SKUpper.rootWidthTerm β μ) ∧
      p ≤ C * (Paper.parisiCDF μ p + SKUpper.rootWidthTerm β μ))
    (μ : Paper.ParisiMeasure) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    QuantitativeFollowup.parisiQuantile μ r ≤ C * (r + SKUpper.rootWidthTerm β μ) := by
  have hE : 0 ≤ SKUpper.scalarExcess β μ := by
    rw [SKUpper.scalarExcess, ← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 μ)
  have hω : 0 ≤ SKUpper.rootWidthTerm β μ := by
    unfold SKUpper.rootWidthTerm
    exact le_min zero_le_one (Real.rpow_nonneg hE _)
  let q := QuantitativeFollowup.parisiQuantile μ r
  have hq : q ∈ Icc (0 : ℝ) 1 := QuantitativeFollowup.parisiQuantile_mem μ r
  have hbound : q ≤ C * (r + SKUpper.rootWidthTerm β μ) := by
    by_contra! hqbound
    let p := (q + C * (r + SKUpper.rootWidthTerm β μ)) / 2
    have hp : p ∈ Icc (0 : ℝ) 1 := by
      constructor <;> dsimp only [p]
      · exact div_nonneg (add_nonneg hq.1 (mul_nonneg hC.le
          (add_nonneg hr.1 hω))) (by norm_num)
      · linarith [hq.2]
    have hpq : p < q := by dsimp only [p]; linarith
    have hpr : Paper.parisiCDF μ p < r := by
      apply lt_of_not_ge
      intro hp'
      have hplevel : QuantitativeFollowup.quantileLevel r ≤ Paper.parisiCDF μ p := by
        simpa only [QuantitativeFollowup.quantileLevel_eq hr] using hp'
      have hle := (QuantitativeFollowup.parisiQuantile_le_iff μ r p hp).mpr hplevel
      exact (not_le_of_gt hpq) hle
    have hsum : Paper.parisiCDF μ p + SKUpper.rootWidthTerm β μ ≤
        r + SKUpper.rootWidthTerm β μ := by
      simpa [add_comm] using add_le_add_right hpr.le (SKUpper.rootWidthTerm β μ)
    have hple := (hCDF μ p hp).2.trans (mul_le_mul_of_nonneg_left hsum hC.le)
    dsimp only [p] at hple
    linarith
  exact hbound

public theorem SKUpper.W.K_2_2_1_446142faf83e.main :
    SKUpper.ScalarReferenceComparisonRootInterpolationStatement →
      SKUpper.OrdinaryRankVarianceStatement →
        SKUpper.OrdinaryShellVarianceSumStatement := by
  intro hInterpolation _hRank β hβ
  obtain ⟨Croot, hCroot, hroot⟩ := hInterpolation β hβ
  refine ⟨QuantitativeFollowup.smallIntervalVarianceConstant Croot,
    QuantitativeFollowup.smallIntervalVarianceConstant_pos Croot hCroot.le, ?_⟩
  intro D hDb hN hρ hOrd M hM
  have hs : D.s ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact D.floorRange.1
    · linarith [D.floorRange.2]
  have ht : SKUpper.oldTime D < 1 := by
    simp [SKUpper.oldTime]
    linarith [hρ]
  have hμ : D.profile.val ∈ QuantitativePaper.scalarFloor D.s := D.profile.property
  have hmin : ∀ ν ∈ QuantitativePaper.scalarFloor D.s,
      QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β
        (SKUpper.oldTime D) D.s ≤
      QuantitativePaper.vectorMeasureFunctional D.N ν D.β
        (SKUpper.oldTime D) D.s := by
    intro ν hν
    have h := hOrd ⟨ν, hν⟩
    simpa [SKUpper.fieldFunctional, SKUpper.oldTime] using h
  have hE : 0 ≤ SKUpper.scalarExcess β D.profile.val := by
    rw [SKUpper.scalarExcess, ← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 D.profile.val)
  have hω : 0 ≤ SKUpper.rootWidthTerm β D.profile.val := by
    unfold SKUpper.rootWidthTerm
    exact le_min zero_le_one (Real.rpow_nonneg hE _)
  have hQ : ∀ v ∈ Ioo (0 : ℝ) (1 - D.s),
      (QuantitativeFollowup.parisiFreeQuantile D.profile.val D.s v : ℝ) ≤
        Croot * (D.s + v + SKUpper.rootWidthTerm β D.profile.val) := by
    intro v hv
    have hr : D.s + v ∈ Icc (0 : ℝ) 1 := by
      constructor
      · linarith [D.floorRange.1, hv.1]
      · linarith [hv.2]
    have hq := interpolation_quantile_upper β Croot hCroot hroot
      D.profile.val (D.s + v) hr
    simpa [QuantitativeFollowup.parisiFreeQuantile,
      QuantitativeFollowup.parisiOverlapQuantile, add_assoc] using hq
  have hvariance := QuantitativeFollowup.smallInterval_localized_self_variance
    D.positiveSize D.profile.val D.s D.β (SKUpper.oldTime D) D.positiveBeta.ne'
    ht hs hμ hmin Croot (SKUpper.rootWidthTerm β D.profile.val) hCroot.le hω hQ
  have hclock : (D.N : ℝ) * ((1 - SKUpper.oldTime D) * D.β ^ 2) = M := by
    have htime : 1 - SKUpper.oldTime D = D.ρ := by
      simp [SKUpper.oldTime]
    calc
      (D.N : ℝ) * ((1 - SKUpper.oldTime D) * D.β ^ 2) =
          (D.N : ℝ) * (D.ρ * β ^ 2) := by rw [htime, hDb]
      _ = SKUpper.clockMass D.N β D.ρ := by
        simp only [SKUpper.clockMass, SKUpper.fieldSpeed]
        ring
      _ = M := rfl
  have hMclock : 1 ≤ SKUpper.clockMass D.N β D.ρ := by
    change 1 ≤ SKUpper.clockMass D.N β D.ρ at hM
    exact hM
  have hlog : QuantitativeFollowup.logPlus (SKUpper.clockMass D.N β D.ρ) =
      Real.log (SKUpper.clockMass D.N β D.ρ) := by
    unfold QuantitativeFollowup.logPlus
    rw [max_eq_left (Real.log_nonneg hMclock)]
  have hmeas := QuantitativeFollowup.measurable_variance_vectorSelfOverlap
    D.positiveSize D.profile.val D.β (SKUpper.oldTime D) D.s
    (SKUpper.oldTimeBound D)
  have hfree :
      (∫ q : SKUpper.Level, variance (SKUpper.selfOverlap D q)
        (SKUpper.physicalLaw D) ∂SKUpper.freeMeasure D) =
      ∫ v in Ioo (0 : ℝ) (1 - D.s),
        variance (QuantitativeFollowup.vectorSelfOverlap (n := D.N) D.profile.val D.β
          (SKUpper.oldTime D) (SKUpper.oldTimeBound D)
          (QuantitativeFollowup.parisiFreeQuantile D.profile.val D.s v))
          (QuantitativePaper.vectorMeasureSpinPathLaw (n := D.N) D.profile.val D.β
            (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)) := by
    change (∫ q : Paper.Overlap,
        variance (QuantitativeFollowup.vectorSelfOverlap (n := D.N) D.profile.val D.β
          (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q)
          (QuantitativePaper.vectorMeasureSpinPathLaw (n := D.N) D.profile.val D.β
            (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D))
          ∂QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s) = _
    rw [QuantitativeFollowup.integral_parisiFreeMeasure D.profile.val D.s _ hmeas,
      integral_Ioc_eq_integral_Ioo]
  rw [hfree]
  have hvariance' := hvariance
  dsimp only at hvariance'
  rw [hclock] at hvariance'
  rw [hDb] at hvariance'
  rw [hlog] at hvariance'
  simpa [SKUpper.selfOverlap, SKUpper.physicalLaw, SKUpper.oldTimeBound,
    SKUpper.clockMass, SKUpper.fieldSpeed, SKUpper.oldTime, hDb, M] using hvariance'

end
