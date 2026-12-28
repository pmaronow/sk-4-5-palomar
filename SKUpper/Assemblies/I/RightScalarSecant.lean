module
public import SKUpper.Statements.I.TwoSecantBudget
public import SKUpper.Statements.I.FixedTrialSecant
public import SKUpper.Statements.I.FixedTrialDerivative
public import SKUpper.Assemblies.I.FixedTrialEndpoints
public import SKUpper.Assemblies.I.OrdinaryAttainment
public import SKUpper.Assemblies.I.TwoTiltComparison
import QuantitativePaper.ScalarFloorContinuity

@[expose] public section
noncomputable section
open Set QuantitativePaper
namespace SKUpper

theorem scalarFloor_sub_le_fifth :
    ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
      ∀ s ∈ Ioc (0 : ℝ) (1/2), floorValue β s - floorValue β 0 ≤ C * s^5 := by
  intro β hβ
  have hβpos : 0 < β := zero_lt_one.trans hβ
  obtain ⟨tilt₀, C, hclip, _⟩ := twoTiltComparison_of_deps β hβ
  let s₀ := tilt₀ / β
  have hs₀ : 0 < s₀ := div_pos hclip.2.1 hβpos
  let Csmall := β * C * β^5
  let Clarge := 2 * β^2 / s₀^4
  have hC : 0 < C := hclip.1
  have hCsmall : 0 < Csmall := by dsimp [Csmall]; positivity
  refine ⟨max Csmall Clarge, hCsmall.trans_le (le_max_left _ _), ?_⟩
  intro s hs
  by_cases h : s ≤ s₀
  · have htilt₀ : 0 < tilt₀ := hclip.2.1
    have hspos : 0 < s := hs.1
    have htilt : β * s ∈ Icc (0 : ℝ) (2 * tilt₀) := by
      refine ⟨by positivity, ?_⟩
      have hb := (le_div_iff₀ hβpos).1 h
      linarith
    have hEnergy := (hclip.2.2.2 (β * s) htilt).2
    rw [show β * s / β = s by field_simp] at hEnergy
    have hPressure := mul_le_mul_of_nonneg_left hEnergy hβpos.le
    have hmul (x : ℝ) : β * (x / β) = x := by field_simp
    rw [mul_add, hmul, hmul] at hPressure
    calc
      _ ≤ β * (C * (β * s)^5) := sub_le_iff_le_add'.2 hPressure
      _ = Csmall * s^5 := by dsimp [Csmall]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left Csmall Clarge) (pow_nonneg hs.1.le _)
  · have hfloor := constrainedParisiValue_sub_le β (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      ⟨hs.1.le, by linarith [hs.2]⟩ hs.1.le
    rw [sub_zero] at hfloor
    have hpow := pow_le_pow_left₀ hs₀.le (le_of_not_ge h) 4
    have hClarge : 0 ≤ Clarge := by dsimp [Clarge]; positivity
    calc
      _ ≤ 2 * β^2 * s := hfloor
      _ = Clarge * s₀^4 * s := by
        dsimp [Clarge]
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hs₀.ne')]
      _ ≤ Clarge * s^4 * s := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hClarge) hs.1.le
      _ = Clarge * s^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right Csmall Clarge) (pow_nonneg hs.1.le _)

theorem rightScalarSecant_of_deps :
    FixedTrialEndpointsStatement → FixedTrialDerivativeStatement → FixedTrialSecantStatement →
      RightScalarSecantStatement := by
  intro hends hderiv hsec β hβ
  obtain ⟨C, hC, hclip⟩ := scalarFloor_sub_le_fifth β hβ
  refine ⟨C, hC, ?_⟩
  intro D K b hDβ hstanding _ hρ hallow
  subst β
  have hs : D.s ≤ 1 := by linarith [D.floorRange.2]
  let μ : Profile D.s := ⟨constrainedParisiMinimizer D.β D.s hs,
    constrainedParisiMinimizer_mem D.β D.s hs⟩
  let O := atProfile D μ
  have hle := (fieldMinimum_le_trial O).trans
    ((hderiv O).2.1 D.timeRange (by norm_num) D.timeRange.2)
  change fieldMinimum O.N O.β O.ρ O.s ≤ fieldFunctional O.N O.β 1 O.s O.profile.val at hle
  rw [(hends O hstanding.1 hβ).2] at hle
  have hfloor : fieldMinimum D.N D.β D.ρ D.s ≤ constrainedParisiValue D.β D.s := by
    rw [constrainedParisiValue_eq_minimum D.β D.s hs]
    exact hle
  have hfloorExcess := hclip D.s D.floorRange
  change constrainedParisiValue D.β D.s - constrainedParisiValue D.β 0 ≤ C * D.s^5
    at hfloorExcess
  rw [constrainedParisiValue_zero] at hfloorExcess
  have htangent := (hsec D).2 hρ 1 ⟨D.timeRange.2, le_rfl⟩
  rw [(hends D hstanding.1 hβ).2] at htangent
  have htrial := hallow.2
  unfold trialObjectiveExcess trialValue fieldSpeed at htrial
  unfold scalarExcess
  nlinarith only [hfloor, hfloorExcess, htangent, htrial]

end SKUpper
