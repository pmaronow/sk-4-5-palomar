module
public import SX.Short.Statements.Mask
public import UEarlyTail
public import UEarlyLongRows
public import URankRetained
public import UCoarseBand
public import UActualClock
public import LowBands
public import UShortClip

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank
open scoped Classical

namespace SKSharp.Short.Proofs

private theorem tail_arith (r A I G T : ℝ) (hA : 1 ≤ A) (hG : 1 ≤ G) (hGT : G ≤ T)
    (hI : I ≤ G * r ^ 2 * A ^ (-(1001/1000:ℝ))) :
    r ^ 2 * A * I ≤ T * (r ^ 4 * A ^ (-(1/2000:ℝ))) := by
  have hApos : 0 < A := by linarith
  have hAa : A * A ^ (-(1001/1000:ℝ)) ≤ A ^ (-(1/2000:ℝ)) := by
    have h := Real.rpow_add hApos 1 (-(1001/1000:ℝ))
    rw [Real.rpow_one, show (1:ℝ) + -(1001/1000:ℝ) = -(1/1000:ℝ) by norm_num] at h
    rw [← h]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hG0 : 0 ≤ G := by linarith
  have hb : 0 ≤ A ^ (-(1/2000:ℝ)) := Real.rpow_nonneg hApos.le _
  calc r ^ 2 * A * I ≤ r ^ 2 * A * (G * r ^ 2 * A ^ (-(1001/1000:ℝ))) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg hr2 hApos.le)
    _ = (G * r ^ 4) * (A * A ^ (-(1001/1000:ℝ))) := by ring
    _ ≤ (G * r ^ 4) * A ^ (-(1/2000:ℝ)) := mul_le_mul_of_nonneg_left hAa (mul_nonneg hG0 hr4)
    _ ≤ (T * r ^ 4) * A ^ (-(1/2000:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGT hr4) hb
    _ = T * (r ^ 4 * A ^ (-(1/2000:ℝ))) := by ring

private theorem hardNear_measurable {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (i : ℕ) (far : ℝ) :
    MeasurableSet (hardNear D i far) := by
  have hMap : Continuous (varianceMap D) := varianceMap_continuous clock
  have hCF : Continuous (fun q : Level => cdf D q) := by
    rw [show (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  have hCDF : Measurable (fun q : Level => cdf D q) := hCF.measurable
  have hBand : MeasurableSet (cdfBand D i) :=
    (MeasurableSet.const (bandValue D.s i ≤ 1)).inter
      ((measurableSet_le measurable_const hCDF).inter
        ((measurableSet_lt hCDF measurable_const).union
          ((MeasurableSet.const (1 < 2 * bandValue D.s i)).inter
            (measurableSet_eq_fun hCDF measurable_const))))
  exact hBand.inter (measurableSet_le (continuous_subtype_val.comp hMap).measurable measurable_const)

public theorem ShortMaskTail : SKSharp.ShortMaskTailStatement := by
  unfold SKSharp.ShortMaskTailStatement
  intro s
  obtain ⟨G, hG, hEv⟩ := actual_early_tail_costs s.beta (le_max_left (1:ℝ) (3*s.K.far)) s.B
  filter_upwards [eventually_ge_atTop G] with T hT
  filter_upwards [hEv] with n hn
  intro x
  have hNO : x.O.N = n := x.time.1
  have hρO : x.O.ρ = x.ρ := x.time.2.2.1
  have hNd : x.D.N = n := hNO
  have hρd : x.D.ρ = x.ρ := hρO
  have hsz : 2 ≤ x.D.N := by rw [hNd]; exact x.size
  have hρle : x.D.ρ ≤ 1/2 := by rw [hρd]; exact x.ht
  have hρO' : hardStart x.O.N ≤ x.O.ρ := by rw [hNO, hρO]; exact x.hρ
  obtain ⟨clock, mass⟩ := trialCenterClock x.O x.D hρO' hsz hρle x.penalty
  have hNear : MeasurableSet (hardNear x.D x.i s.K.far) :=
    hardNear_measurable clock mass x.i s.K.far

  have h1 : x.η₀ ≤ baseBand x.O x.D s.top x.A x.i := by
    have hc := coarseRetainedBand_le (O := x.O) (D := x.D) (top := s.top) (A := x.A)
      (W := SKSharp.UpperFlank.width (SKSharp.radius x.D.N) x.A) (i := x.i) (s := x.U)
    exact (Measure.restrict_le_self.trans hc).trans Measure.restrict_le_self
  have hdomCDF : x.η₀ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    h1.trans (baseBand_le x.O x.D s.top x.A x.i).2
  have hdomF : x.η₀ ≤ freeMeasure x.D := hdomCDF.trans Measure.restrict_le_self
  have hmem : ∀ᵐ q ∂x.η₀, q ∈ hardNear x.D x.i s.K.far := ae_restrict_mem hNear
  have hsup : ∀ᵐ q ∂x.η₀, q ∈ freeSupport x.D :=
    ae_mono hdomF (freeMeasure x.D).support_mem_ae
  have hv : 0 ≤ bandValue x.D.s x.i := (SKUpper.Geometry.bandValue_pos x.D x.i).le
  have hae : ∀ᵐ q ∂x.η₀, expectedSelfOverlap x.D q ≤ max 1 (3*s.K.far) * bandValue x.D.s x.i := by
    filter_upwards [hsup, hmem] with q hs hq
    have hm := SKSharp.mean_le_three_varianceMap x.D hsz hρle hs
    have hq2 : (varianceMap x.D q : ℝ) ≤ s.K.far * bandValue x.D.s x.i := hq.2
    calc expectedSelfOverlap x.D q ≤ 3 * (varianceMap x.D q : ℝ) := hm
      _ ≤ 3 * (s.K.far * bandValue x.D.s x.i) := mul_le_mul_of_nonneg_left hq2 (by norm_num)
      _ = (3 * s.K.far) * bandValue x.D.s x.i := by ring
      _ ≤ max 1 (3*s.K.far) * bandValue x.D.s x.i :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hv

  have hpoly := x.poly
  rw [hρO, hNO] at hpoly
  have hhigh := x.high
  rw [hρO, hNO] at hhigh
  obtain ⟨-, hρA', -, -, -, hI'⟩ :=
    hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty hpoly x.i hhigh x.band x.η₀ hdomCDF hae
  have hρA : x.D.ρ = SKSharp.radius n ^ 2 * (x.ρ / hardStart n) := hρA'
  unfold SKSharp.ShortCase.Tail
  refine ⟨?_, ?_⟩
  · have := x.finiteBase
    exact clipTailAt_integrable x.D x.H x.η₀
  · have eH : x.H = SKSharp.rankWidth (SKSharp.radius n) (x.ρ / hardStart n) := by
      show SKSharp.rankWidth (SKSharp.radius x.D.N) (x.D.ρ / hardStart x.D.N) = _
      rw [hNd, hρd]
    have eA : x.A = x.ρ / hardStart n := by
      show x.D.ρ / hardStart x.D.N = _
      rw [hNd, hρd]
    have hA1 : 1 ≤ x.ρ / hardStart n := by
      have h := x.one
      rw [eA] at h
      exact h
    have hPB : pressureBudget x.D.N = SKSharp.radius n ^ 4 := by
      rw [hNd]
      rfl
    unfold SKSharp.ShortCase.baseLoss
    rw [eH, hPB, hρA, eA]
    exact tail_arith _ _ _ G T hA1 hG hT hI'

end SKSharp.Short.Proofs
