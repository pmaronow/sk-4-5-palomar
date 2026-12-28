module
public import UQScalarArm
public import PlacementWeight
public import ShortThermalScalarNative
public import SitesPrices
public import HeatCubicWindowMotion

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper Paper FRSB QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

theorem gamma_small_level (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : Level) :
    0 ≤ Gamma β μ q ∧ Gamma β μ q ≤ β^2*(q:ℝ) := by
  have he : Gamma β μ q = ∫ z in (0:ℝ)..(q:ℝ), GammaPrime β μ z := by
    rw [Gamma_integral β hβ μ q.property,Gamma_initial_zero β hβ μ,zero_add]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le q.property.1] at hz
    exact (GammaPrime_eq_source β hβ μ ⟨hz.1,hz.2.trans q.property.2⟩).symm
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  rw [he,← show (∫ _ in (0:ℝ)..(q:ℝ), β^2) = β^2*(q:ℝ) by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]]
  refine intervalIntegral.integral_mono_on q.property.1 ?_ intervalIntegrable_const ?_
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le q.property.1]
    exact (continuousOn_GammaPrime β hβ μ).mono (Icc_subset_Icc_right q.property.2)
  · exact fun z _ => (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using Thermal.gammaPrime_bound β μ z)

theorem two_exterior_odd_price (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : Level)
    {F : Paper.BrownianSample → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ᵐ z ∂Paper.canonicalBrownianMeasure, |F z| ≤ C) :
    |∫ z, F z*(M β μ q z)^2 ∂Paper.canonicalBrownianMeasure| ≤ C*(β^2*(q:ℝ)) := by
  let G (z : Paper.BrownianSample) := (M β μ q z)^2
  have hGi : Integrable G Paper.canonicalBrownianMeasure := by
    apply Integrable.of_bound ((measurable_M β μ q q.property).pow_const 2).aestronglyMeasurable 1
    refine .of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := Paper.norm_parisiGradient_le_one β μ (q,optimalStateReal β μ ω q)
    have h' : |M β μ q ω| ≤ 1 := by
      simpa only [M,jetProcess,parisiSpatialJet_one,Real.norm_eq_abs] using h
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h'
  have h := integral_mono_of_nonneg
    (f := fun z => |F z*G z|) (.of_forall fun _ => abs_nonneg _) (hGi.const_mul C) ?_
  swap
  · filter_upwards [hF] with z hz
    rw [abs_mul,abs_of_nonneg (show 0 ≤ G z from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  rw [integral_const_mul] at h
  exact abs_integral_le_integral_abs.trans (h.trans
    (mul_le_mul_of_nonneg_left (gamma_small_level β hβ μ q).2 hC))

theorem prescribed_join_coeff (D : Trial)
    (hν : ∀ q, freeMeasure D {q} = 0)
    (σ : Placement.Times) (p : ClockLevel) (k : ℕ) :
    |(Placement.Draw.join p k).coeff (.ofFree D.s (freeMeasure D)) σ| ≤
      ((k:ℝ)+1)*cdf D (σ p) := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hR : w.right (σ p) = cdf D (σ p) :=
    (nativeScalarWeights_right_eq_ofFree D.profile.val D.s hs D.profile.property (σ p)).symm
  have hL : w.left (σ p) = cdf D (σ p) :=
    (congrFun (CompactWeights.ofFree_cdf_eq D.s (freeMeasure D) hν) (σ p)).trans hR
  change |w.left (σ p)-(k:ℝ)*w.right (σ p)| ≤ _
  rw [hL,hR]
  have hCDF : 0 ≤ cdf D (σ p) := parisiCDF_nonneg _ _
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg hCDF,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hCDF)]
  ring

end
end SKSharp.UpperFlank
