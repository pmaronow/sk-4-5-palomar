module
public import SX.Short.Statements.ShiftPaths
public import UShortLinearPin
public import MovingTrace
public import MovingSecond
public import UActualClock
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativeFollowup

private theorem moment_of_penalized {D : Trial} {C : ℝ → ℝ} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hp : Penalized D C) : MomentTrial D :=
  ⟨hN, hβ, hp.1, (Marked.trialPenalizedSlopeV4.1 D C hp).2⟩

private theorem ae_interior {O D : Trial} (hρ : hardStart O.N ≤ O.ρ)
    (hp : Penalized D (trialCenter O)) : ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior := by
  have h0 : freeMeasure D {QuantitativePaper.zeroOverlap} = 0 :=
    trialCenterAtomless O D hρ hp _
  have h1 : freeMeasure D {(1 : Level)} = 0 := trialCenterAtomless O D hρ hp _
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null h0 h1)
  intro q hq
  have hq' : ¬ (0 < (q : ℝ) ∧ (q : ℝ) < 1) := hq
  have hb : (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 := q.property
  by_cases hz : (q : ℝ) = 0
  · left
    exact Subtype.ext (hz.trans (by simp [QuantitativePaper.zeroOverlap]))
  · right
    have hone : (q : ℝ) = 1 := by
      have hpos : 0 < (q : ℝ) := lt_of_le_of_ne hb.1 (Ne.symm hz)
      by_contra hne
      exact hq' ⟨hpos, lt_of_le_of_ne hb.2 hne⟩
    exact Subtype.ext (hone.trans (by simp))

private theorem scoreRate_le {D : Trial} (hD : MomentTrial D) {v : ℝ} (hv : 0 < v) {q : Level}
    (hq : q ∈ freeSupport D) (hqi : q ∈ physicalInterior) (hcdf : v ≤ cdf D q) :
    Moving.scoreRate D q ≤ 8 * (4 / (clockMass D.N D.β D.ρ * v)) := by
  have hρ : 0 < D.ρ := hD.2.2.1
  have hM : 0 < clockMass D.N D.β D.ρ := Energy.clockMass_pos D hρ
  have hS := Moving.energy_le_score D hD.1 hρ q
  unfold Thermal.scoreEnergy at hS
  have hA := UpperFlank.band_slope_bound D hD hq hqi
  have hc : 0 < cdf D q := hv.trans_le hcdf
  have hE : Moving.meanEnergy D q ≤ (4 / clockMass D.N D.β D.ρ) / cdf D q :=
    hS.trans (div_le_div_of_nonneg_right hA hc.le)
  have hF : (4 / clockMass D.N D.β D.ρ) / cdf D q ≤ 4 / (clockMass D.N D.β D.ρ * v) := by
    calc (4 / clockMass D.N D.β D.ρ) / cdf D q
        ≤ (4 / clockMass D.N D.β D.ρ) / v :=
          div_le_div_of_nonneg_left (by positivity) hv hcdf
      _ = 4 / (clockMass D.N D.β D.ρ * v) := div_div _ _ _
  unfold Moving.scoreRate
  exact mul_le_mul_of_nonneg_left (hE.trans hF) (by norm_num)

private theorem rankCost_of_case {s : ShortScope} {n : ℕ} (x : ShortCase s n) (k : ℕ)
    (hk : (32 : ℝ) ≤ k) : x.rankCost k := by
  obtain ⟨hNO, hβO, hρO, -⟩ := x.time
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [hNO]
    exact x.size
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [hβO]
    exact s.beta
  have hρ0 : 0 < x.D.ρ := x.penalty.1
  have hD : MomentTrial x.D := moment_of_penalized hN hβ x.penalty
  have hρC : hardStart x.O.N ≤ x.O.ρ := by
    rw [hNO, hρO]
    exact x.hρ
  have hint0 : ∀ᵐ q ∂freeMeasure x.D, q ∈ physicalInterior :=
    ae_interior (O := x.O) (D := x.D) hρC x.penalty
  have hsupp : ∀ᵐ q ∂freeMeasure x.D, q ∈ freeSupport x.D :=
    ae_iff.2 Measure.measure_compl_support
  have hApos : 0 < x.A := by linarith [x.one]
  have hv : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hApos _) x.high
  have hlow : (1 : ℝ) ≤ x.A ^ 3 * x.v := by
    have h1 : (1 : ℝ) ≤ x.A ^ 3 * x.A ^ (-(501 / 500 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hApos]
      exact Real.one_le_rpow x.one (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left x.high (by positivity))
  have hM : 0 < x.M := Energy.clockMass_pos x.D hρ0
  have : IsFiniteMeasure (freeMeasure x.D) := parisiFreeMeasure_finite x.D.profile.val x.D.s
  have hint : Integrable (Moving.scoreRate x.D) x.future :=
    (Moving.energy_integrable x.D x.future).const_mul 8
  have hcdfM : Measurable (fun q : Level => cdf x.D q) :=
    (Paper.parisiCDF_measurable x.D.profile.val).comp measurable_subtype_coe
  have hS : MeasurableSet {q : Level | x.v ≤ cdf x.D q} :=
    measurableSet_le measurable_const hcdfM
  have hae : ∀ᵐ q ∂x.future, Moving.scoreRate x.D q ≤ 8 * (4 / (x.M * x.v)) := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [hint0, hsupp] with q hq1 hq2 hcdf
    exact scoreRate_le hD hv hq2 hq1 hcdf
  have hmono : ∫ q, Moving.scoreRate x.D q ∂x.future ≤ ∫ _q, 8 * (4 / (x.M * x.v)) ∂x.future :=
    integral_mono_ae hint (integrable_const _) hae
  have hbd : ∫ _q, 8 * (4 / (x.M * x.v)) ∂x.future ≤ 8 * (4 / (x.M * x.v)) := by
    rw [integral_const, smul_eq_mul]
    refine mul_le_of_le_one_left ?_ ?_
    · exact mul_nonneg (by norm_num) (div_nonneg (by norm_num) (mul_pos hM hv).le)
    · exact Moving.subprob (ν := x.future) (D := x.D) Measure.restrict_le_self
  have key : (32 : ℝ) ≤ (k : ℝ) * x.A ^ 3 * x.v := by
    calc (32 : ℝ) ≤ k := hk
      _ = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (x.A ^ 3 * x.v) := mul_le_mul_of_nonneg_left hlow (by linarith)
      _ = (k : ℝ) * x.A ^ 3 * x.v := by ring
  have hfinal : 8 * (4 / (x.M * x.v)) ≤ (k : ℝ) * x.A ^ 3 / x.M := by
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hM hv) hM]
    calc 8 * 4 * x.M = x.M * 32 := by ring
      _ ≤ x.M * ((k : ℝ) * x.A ^ 3 * x.v) := mul_le_mul_of_nonneg_left key hM.le
      _ = (k : ℝ) * x.A ^ 3 * (x.M * x.v) := by ring
  unfold ShortCase.rankCost
  exact ⟨hint, hmono.trans (hbd.trans hfinal)⟩

public theorem ShortShiftRank : SKSharp.ShortShiftRankStatement := by
  unfold SKSharp.ShortShiftRankStatement SKSharp.ShortFrequently
  intro s
  refine Filter.eventually_atTop.2 ⟨32, fun k hk => Filter.Eventually.of_forall fun n x _ f => ?_⟩
  exact rankCost_of_case x k (by exact_mod_cast hk)

end SKSharp.Short.Proofs
