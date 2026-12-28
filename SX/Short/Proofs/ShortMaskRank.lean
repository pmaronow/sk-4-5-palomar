module
public import SX.Short.Statements.Mask
public import UShortTrialVariance
public import UShortMeanLists

@[expose] public section

open MeasureTheory Set Filter Topology SKUpper
open scoped Classical
open SKSharp.UpperFlank SKSharp.BudgetScale SKSharp.Path

namespace SKSharp.Short.Proofs

private theorem maskRankDeltaBound (r A v Q : ℝ) (hr : 0 < r) (hA : 0 < A)
    (hcap : A ≤ r ^ (-(7/20:ℝ))) (hv : A ^ (-(501/500:ℝ)) ≤ v)
    (hQ : Q * r ^ (493/10000:ℝ) ≤ 1) : Q * (r ^ (1/100:ℝ)) ^ 40 ≤ v := by
  have hlow : r ^ (3507/10000:ℝ) ≤ A ^ (-(501/500:ℝ)) := by
    have h1 : A ^ (501/500:ℝ) ≤ (r ^ (-(7/20:ℝ))) ^ (501/500:ℝ) :=
      Real.rpow_le_rpow hA.le hcap (by norm_num)
    rw [← Real.rpow_mul hr.le] at h1
    have hexp : -(7/20:ℝ) * (501/500:ℝ) = -(3507/10000:ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hr.le] at h1
    rw [Real.rpow_neg hA.le]
    calc r ^ (3507/10000:ℝ) = ((r ^ (3507/10000:ℝ))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (A ^ (501/500:ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hA _) h1
  have hv' : r ^ (3507/10000:ℝ) ≤ v := hlow.trans hv
  have hsplit : (r ^ (1/100:ℝ)) ^ 40 =
      r ^ (3507/10000:ℝ) * r ^ (493/10000:ℝ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  rw [hsplit]
  calc Q * (r ^ (3507/10000:ℝ) * r ^ (493/10000:ℝ))
      = (Q * r ^ (493/10000:ℝ)) * r ^ (3507/10000:ℝ) := by ring
    _ ≤ 1 * r ^ (3507/10000:ℝ) :=
        mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hr.le _)
    _ = r ^ (3507/10000:ℝ) := one_mul _
    _ ≤ v := hv'

private theorem maskRankDeltaEventually (Q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Q * (radius n) ^ (493/10000:ℝ) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(493/50000:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ => ((n:ℝ)) ^ (-(493/50000:ℝ))) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Q * (radius n) ^ (493/10000:ℝ)) atTop (𝓝 0) := by
    have h4 : (fun n : ℕ => Q * (radius n) ^ (493/10000:ℝ)) =
        fun n : ℕ => Q * ((n:ℝ)) ^ (-(493/50000:ℝ)) := by
      funext n
      rw [radius, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [h4]
    have h5 := h2.const_mul Q
    rw [mul_zero] at h5
    exact h5
  exact (h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).mono fun _ h => h.le

public theorem ShortMaskRank : SKSharp.ShortMaskRankStatement := by
  unfold SKSharp.ShortMaskRankStatement
  intro s
  let B : ℝ := (momentConstant s.top s.C * (2:ℝ)^7)^2
  let T₀ : ℝ := B * (1+6*s.C)
  have hMom := trial_trimmed_replica_moments s.beta s.c s.q s.interior
  have hQ := maskRankDeltaEventually s.Q
  have hSmall : ∀ᶠ n : ℕ in atTop, (4:ℝ) ≤ (BudgetScale.root n)⁻¹ := by
    simpa only [pow_zero, mul_one] using
      (BudgetScale.polylog_to_root (A := 4) (by norm_num) 0)
  filter_upwards [eventually_ge_atTop T₀] with T hT
  filter_upwards [hMom, hQ, hSmall] with n hMom hQ hSmall
  intro x
  let D := x.D
  let r := x.r
  let A := x.A
  let v := bandValue D.s x.i
  let Δ := s.Cw * pressureWidth D
  have hN : D.N = n := x.time.1
  have hDρ : D.ρ = x.ρ := x.time.2.2.1
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) x.size
  have hr : 0 < r := radius_pos D.positiveSize
  have hA : 1 ≤ A := x.one
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hAeq : A = x.ρ / hardStart n := by
    change D.ρ / hardStart D.N = x.ρ / hardStart n
    rw [hN, hDρ]
  have hBaseA : D.ρ / hardStart D.N = x.ρ / hardStart n := by
    rw [hN, hDρ]
  have hBaseR : radius D.N = radius n := congrArg radius hN
  have hDs : D.s = x.O.s := rfl
  have hON : x.O.N = n := x.time.1
  have hOtime : x.O.ρ = x.ρ := x.time.2.2.1
  have hOStart : hardStart x.O.N = hardStart n := congrArg hardStart hON
  have hORadius : radius x.O.N = radius n := congrArg radius hON
  have hOScale : x.O.ρ / hardStart x.O.N = x.ρ / hardStart n := by
    rw [hOtime, hOStart]
  have hAO : A = x.O.ρ / hardStart x.O.N := by
    calc
      A = x.ρ / hardStart n := hAeq
      _ = x.O.ρ / hardStart x.O.N := by
        rw [← hOtime, ← congrArg hardStart hON]
  have hHigh : A^(-(501/500:ℝ)) ≤ v := by
    have h := x.high
    rw [← hAO, ← hDs] at h
    exact h
  have hv : 0 < v := (Real.rpow_pos_of_pos hApos _).trans_le hHigh
  have hv₁ : v ≤ 1 := by
    have h := x.band
    rw [← hDs] at h
    exact h
  have hcap : A ≤ (radius n)^(-(7/20:ℝ)) := by
    change x.O.ρ / hardStart x.O.N ≤ (radius n)^(-(7/20:ℝ))
    exact x.cap
  have hpoly : A ≤ (ell n)^s.B := by
    change x.O.ρ / hardStart x.O.N ≤ (ell n)^s.B
    exact x.poly
  have hcap' : x.ρ / hardStart n ≤ (radius n)^(-(7/20:ℝ)) := by
    simpa [x.time.1, x.time.2.2.1] using x.cap
  have hHigh' : (x.ρ / hardStart n)^(-(501/500:ℝ)) ≤ v := by
    simpa only [hAeq] using hHigh
  have hΔ : Δ ≤ v := by
    have hδ := maskRankDeltaBound (radius n) A v s.Q (radius_pos hn) hApos
      hcap hHigh hQ
    have hroot : BudgetScale.root n = (radius n)^(1/100:ℝ) := rfl
    calc
      Δ ≤ s.Q*(BudgetScale.root n)^40 := x.delta
      _ = s.Q*((radius n)^(1/100:ℝ))^40 := by rw [hroot]
      _ ≤ v := hδ
  have hOρ : hardStart x.O.N ≤ x.O.ρ := by
    rw [x.time.1, x.time.2.2.1]
    exact x.hρ
  have hDN : 2 ≤ D.N := by rw [hN]; exact x.size
  have hDhalf : D.ρ ≤ 1/2 := by rw [hDρ]; exact x.ht
  obtain ⟨clock, mass⟩ := trialCenterClock x.O D hOρ hDN hDhalf x.penalty
  have hCDF : Continuous (fun q : Level => cdf D q) := by
    rw [show (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  let A₀ := x.ρ / hardStart n
  let ν := baseBand x.O D s.top A₀ x.i
  have hνle := baseBand_le x.O D s.top A₀ x.i
  have hνband : ∀ᵐ q ∂ν, q ∈ closedBand D s.top A₀ v := by
    simpa only [ν, A₀, v] using baseBand_ae x.O D s.top A₀ x.i hCDF
  have hGeo := x.geometry
  dsimp [ShortBandGeometry] at hGeo
  rcases hGeo with ⟨_, _, _, hTrim, hFine, _, hGeomAE, hGeomSched⟩
  have hTrim' : x.η₀ ≤ trimmedMeasure ν
      (UpperFlank.width (radius n) A₀)
      (UpperFlank.width (radius n) A₀ / flankFactor A₀ v) := by
    simpa only [D, ShortCase.D, atProfile, ShortCase.η₀, ν, A₀, hOScale, hORadius, hDs, v] using hTrim
  have hρ : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hK : 0 ≤ fineDensity A v := by
    unfold fineDensity
    positivity
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D)
    (hνle.2.trans Measure.restrict_le_self)
  let _ : IsFiniteMeasure ν := hνfin
  let _ : IsFiniteMeasure x.η₀ := x.finiteBase
  have hνfine : ν ≤ fineMeasure x.O D v := by simpa only [v] using hνle.1
  have hνband' : ∀ᵐ q ∂ν, q ∈ closedBand (atProfile x.O x.μ) s.top A₀ v := by
    simpa only [D, ShortCase.D] using hνband
  have hRep := hMom x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty Δ x.controls
    x.delta hcap' v hHigh' hv₁ (ν := ν) (ζ := x.η₀) hνfine hνband' hTrim'
  have hSmall' : ((2*2:ℕ):ℝ) ≤ (BudgetScale.root n)⁻¹ := by
    simpa only [Nat.reduceMul, Nat.cast_ofNat] using hSmall
  have hW : 0 < UpperFlank.width r A := by
    unfold UpperFlank.width
    positivity
  have hWidthEq : UpperFlank.width (radius n) A₀ = UpperFlank.width r A := by
    change UpperFlank.width (radius n) (x.ρ / hardStart n) =
      UpperFlank.width (radius D.N) (D.ρ / hardStart D.N)
    rw [← hBaseR, ← hBaseA]
  have hVar₀ : ∀ᵐ q ∂x.η₀,
      (∫ z, centeredSelf D q z^2 ∂physicalLaw D) ≤ B*(UpperFlank.width r A)^2 := by
    filter_upwards [hRep] with q hq
    have hrep2 : replicaMoment D q (UpperFlank.width r A) 2 ≤
        (momentConstant s.top s.C * (2:ℝ)^7)^2 := by
      have h := hq 2 (by norm_num) hSmall'
      simpa only [D, ShortCase.D, A₀, hWidthEq, Nat.reduceMul, Nat.cast_ofNat] using h
    simpa only [B] using physical_variance_second_le_replica D x.penalty.1 q hW hrep2
  intro ζ hζ j hj
  let _ : IsFiniteMeasure ζ := isFiniteMeasure_of_le x.η₀ hζ
  have hFineζ : ζ ≤ ENNReal.ofReal (fineDensity A v) • levelLength := hζ.trans hFine
  have hGeomBand : ∀ᵐ q ∂x.η₀, q ∈ closedBand D s.top A v :=
    hGeomAE.mono fun _ hq => hq.1
  have hBandζ : ∀ᵐ q ∂ζ, q ∈ closedBand D s.top A v :=
    hGeomBand.filter_mono (ae_mono hζ)
  have hVar : ∀ᵐ q ∂ζ,
      (∫ z, centeredSelf D q z^2 ∂physicalLaw D) ≤ B*(UpperFlank.width r A)^2 :=
    hVar₀.filter_mono (ae_mono hζ)
  have hEndj : 2*upperRankShift r A x.d ≤ v/upperGrowth A j := by
    exact (hGeomSched j hj).1
  have hRank := short_mean_rank_loss D x.controls hr hA hv hv₁ hK hFineζ hΔ hBandζ
    hEndj hρ (sq_nonneg _ ) hVar
  have hpb : pressureBudget D.N = r^4 := by
    change pressureBudget D.N = (radius D.N)^4
    simp [pressureBudget, radius, endpointWidth]
  have hcoef : B*(1+6*s.C) ≤ T := hT
  have hscale : 0 ≤ r^4 * A^(-(1/2000:ℝ)) := by positivity
  have hnum : B*(1+6*s.C)*r^4*A^(-(1/2000:ℝ)) ≤
      T*pressureBudget D.N*A^(-(1/2000:ℝ)) := by
    calc
      _ = (B*(1+6*s.C))*(r^4*A^(-(1/2000:ℝ))) := by ring
      _ ≤ T*(r^4*A^(-(1/2000:ℝ))) := mul_le_mul_of_nonneg_right hcoef hscale
      _ = T*pressureBudget D.N*A^(-(1/2000:ℝ)) := by rw [hpb]; ring
  change D.ρ*integratedVariance D (ζ-x.θ ζ j) ≤
    T*x.baseLoss/((j:ℝ)+1)^2
  unfold ShortCase.baseLoss
  change D.ρ*integratedVariance D (ζ-x.θ ζ j) ≤
    T*(pressureBudget D.N*A^(-(1/2000:ℝ)))/((j:ℝ)+1)^2
  calc
    D.ρ*integratedVariance D (ζ-x.θ ζ j) ≤
        B*(1+6*s.C)*r^4*A^(-(1/2000:ℝ))/((j:ℝ)+1)^2 := hRank
    _ ≤ T*pressureBudget D.N*A^(-(1/2000:ℝ))/((j:ℝ)+1)^2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg ((j:ℝ)+1))
    _ = T*(pressureBudget D.N*A^(-(1/2000:ℝ)))/((j:ℝ)+1)^2 := by ring

end SKSharp.Short.Proofs
