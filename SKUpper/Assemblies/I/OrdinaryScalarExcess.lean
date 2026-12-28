module
public import SKUpper.Statements.I.OrdinaryScalarExcess
public import SKUpper.Statements.I.FixedTrialEndpoints
public import SKUpper.Statements.I.FixedTrialDerivative
public import SKUpper.Statements.I.FixedTrialSecant
public import SKUpper.Statements.I.OrdinaryAttainment
public import SKUpper.Statements.I.TwoTiltComparison
import SKUpper.Assemblies.I.OrdinaryAttainment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace SKUpper

theorem ordinaryScalarExcess_of_deps :
    FixedTrialEndpointsStatement → FixedTrialDerivativeStatement → FixedTrialSecantStatement →
      OrdinaryAttainmentStatement → TwoTiltComparisonStatement → OrdinaryScalarExcessStatement := by
  intro hEndpoint hDerivative hSecant hAttain hTilt β hβ
  obtain ⟨tilt₀, Cs, hclip, _⟩ := hTilt β hβ
  obtain ⟨hCs, htilt₀, _, hclipBound⟩ := hclip
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have htilt : Tendsto scheduledTilt atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 25 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (htilt.eventually (eventually_lt_nhds htilt₀))
  let C := β ^ 6 * Cs + β ^ 2 / 4
  have hC₁ : β ^ 6 * Cs ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂ : β ^ 2 / 4 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, hC₂.trans_lt' (by positivity), max 2 N₀, le_max_left _ _, ?_⟩
  intro D hDβ hN hs hρ hOrd
  have hN₂ : 2 ≤ D.N := (le_max_left _ _).trans hN
  have hβD : 1 < D.β := by rw [hDβ]; exact hβ
  have htiltN : scheduledTilt D.N ∈ Icc (0 : ℝ) (2 * tilt₀) := by
    refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
    linarith [hN₀ D.N ((le_max_right _ _).trans hN)]
  have htilts : scheduledTilt D.N = β * D.s := by
    rw [hs, scheduledFloor, mul_div_cancel₀ _ hβ₀.ne']
  have hfloor := (hclipBound (scheduledTilt D.N) htiltN).2
  have hfloorZero : floorValue β 0 = Paper.parisiPDEValue β 0 :=
    QuantitativePaper.constrainedParisiValue_zero β
  rw [htilts, mul_div_cancel_left₀ _ hβ₀.ne', hfloorZero] at hfloor
  have hfloorExcess : floorValue β D.s - Paper.parisiPDEValue β 0 ≤ β ^ 6 * Cs * D.s ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hfloor hβ₀.le
    rw [div_mul_cancel₀ _ hβ₀.ne', add_mul, div_mul_cancel₀ _ hβ₀.ne'] at h
    calc
      _ ≤ Cs * (β * D.s) ^ 5 * β := by linarith
      _ = _ := by ring
  obtain ⟨O, hON, hOβ, hOρ, hOs, hOrdO⟩ :=
    hAttain D.N β 1 D.s hN₂ hβ ⟨zero_le_one, le_rfl⟩ D.floorRange
  have hO : fieldFunctional O.N O.β O.ρ O.s O.profile.val = floorValue β D.s := by
    rw [← ordinary_fieldMinimum_eq O hOrdO, hON, hOβ, hOρ, hOs]
    simpa only [fieldMinimum, sub_self] using
      QuantitativePaper.vectorInterpolationMinimum_zero D.N D.positiveSize β D.s hβ₀.ne'
  have hTrialLe : fieldFunctional D.N β D.ρ D.s D.profile.val ≤ floorValue β D.s := by
    let a : Paper.ParisiMeasure := O.profile.val
    let μ : Profile D.s := ⟨a, hOs ▸ O.profile.property⟩
    rw [← hDβ]
    refine (hOrd μ).trans ?_
    have hMon := (hDerivative O).2.1 D.timeRange ⟨zero_le_one, le_rfl⟩ D.timeRange.2
    rw [← hOρ] at hMon
    change fieldFunctional O.N O.β D.ρ O.s a ≤ fieldFunctional O.N O.β O.ρ O.s a at hMon
    have h := hMon.trans_eq hO
    change fieldFunctional O.N O.β D.ρ O.s a ≤ floorValue β D.s at h
    rw [hON, hOβ, hOs, ← hDβ] at h
    exact h
  have hD : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hPad : defect D ≤ paddedDefect D := le_add_of_nonneg_right (sq_nonneg _)
  have hSec := (hSecant D).2 hρ 1 ⟨D.timeRange.2, le_rfl⟩
  rw [(hEndpoint D hN₂ hβD).2, hDβ] at hSec
  have hSec' : (1 - D.ρ) * (β ^ 2 / 4 * defect D) ≤ β ^ 2 / 4 * paddedDefect D :=
    (mul_le_of_le_one_left (mul_nonneg (by positivity) hD) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hPad (by positivity))
  have hfloorC := mul_le_mul_of_nonneg_right hC₁ (pow_nonneg D.floorRange.1.le 5)
  have hdefectC := mul_le_mul_of_nonneg_right hC₂ (hD.trans hPad)
  constructor
  · unfold scalarExcess
    rw [mul_add]
    linarith
  · intro hOne
    have he := ordinary_fieldMinimum_eq D hOrd
    rw [hOne, (hEndpoint D hN₂ hβD).2, hDβ] at he
    refine ⟨he.symm, ?_⟩
    rw [scalarExcess, ← hDβ, ← (hEndpoint D hN₂ hβD).2, hDβ]
    rw [hOne] at hTrialLe
    linarith

end SKUpper
