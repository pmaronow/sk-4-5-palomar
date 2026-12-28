module
public import UActualClock
public import SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
import all SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped BigOperators ENNReal

namespace SKSharp
noncomputable section

open private shellIntervalDiameter shellIntervalHolder from SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
open private lowRestrictedVariance from LowBands

theorem trialIntervalFamily {β : ℝ} (hβ : 0 < β) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ D : Trial, D.β = β → MomentTrial D → VarianceClockGeometry D →
        ∀ i, IntervalFamilyPriceOn D i C k := by
  classical
  obtain ⟨C₀,hC₀,variance⟩ := lowRestrictedVariance β hβ
  let R := (4:ℝ)^(2/3:ℝ)
  let C := C₀*(C₀+R)
  have hR : 0 ≤ R := Real.rpow_nonneg (by norm_num) _
  have hC : 0 < C := mul_pos hC₀ (add_pos_of_pos_of_nonneg hC₀ hR)
  refine ⟨C,C₀,hC,hC₀.le,?_⟩
  intro D hTemp hMoment hClock i
  subst β
  have hPhysical := hMoment.2.2.2
  obtain ⟨hZero,hSingle⟩ := variance D rfl hMoment
  obtain ⟨_,_,_,⟨clock,hclock⟩,_,_,_,_,_,hScalar,_,hRatio⟩ := hClock
  have hMap : Continuous (varianceMap D) := (funext hclock) ▸ clock.continuous
  intro axis n η lo hi family
  let coord := axis.coordinate D
  have hCoord : Continuous coord := by
    cases axis
    · exact continuous_subtype_val
    · exact continuous_subtype_val.comp hMap
  have hSlope (q : Level) (hq : q ∈ freeSupport D) (r : Level) (hr : r ∈ freeSupport D) :
      |expectedSelfOverlap D q - expectedSelfOverlap D r| ≤ 4 * |coord q - coord r| := by
    cases axis
    · exact hPhysical r hr q
    · exact (hScalar r hr q hq).trans (mul_le_mul_of_nonneg_right hRatio (abs_nonneg _))
  have hDom (j : Fin n) : η j ≤ freeMeasure D :=
    (family j).2.1.trans Measure.restrict_le_self
  let length := fun j => hi j - lo j
  let mass := fun j => (η j).real univ
  have hLength (j : Fin n) : 0 ≤ length j := sub_nonneg.mpr (family j).1
  have hMass (j : Fin n) : 0 ≤ mass j := ENNReal.toReal_nonneg
  have hDiam (j : Fin n) (hne : η j ≠ 0) :
      0 ≤ restrictedMeanDiameter D (η j) ∧ restrictedMeanDiameter D (η j) ≤ 4 * length j :=
    shellIntervalDiameter D (η j) coord (lo j) (hi j) hne (hDom j) (family j).2.2 hCoord hSlope
  refine ⟨?_, ?_⟩
  · intro j x hx y hy
    by_cases hη : η j = 0
    · simp [occupiedHull, hη] at hx
    · simp [occupiedHull, hη] at hx hy
      have h := (hDiam j hη).2
      unfold restrictedMeanDiameter at h
      rw [abs_le]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  let Mv := clockMass D.N D.β D.ρ * bandValue D.s i
  let L := logSize D.N
  let priceFactor := C * L ^ C₀
  let noise := fun j : Fin n => if η j ≠ 0 then Mv⁻¹ else 0
  let shape := fun j => length j ^ (2 / 3 : ℝ) * mass j ^ (1 / 3 : ℝ)
  let pref := Mv ^ (-(2 / 3) : ℝ)
  have hMv : 0 < Mv := by
    have hSize := D.positiveSize
    have hβ₀ := D.positiveBeta
    have hρ := hMoment.2.2.1
    have hs := D.floorRange.1
    dsimp [Mv, clockMass, fieldSpeed, bandValue]
    positivity
  have hL : 1 ≤ L := by
    have hn : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
    have h := Real.log_nonneg (show (1 : ℝ) ≤ 2 + ↑D.N by linarith)
    change 1 ≤ 1 + Real.log (2 + D.N)
    linarith
  have hLog : 1 ≤ L ^ C₀ := Real.one_le_rpow hL hC₀.le
  have hFactor : 0 ≤ priceFactor :=
    mul_nonneg hC.le (zero_le_one.trans hLog)
  have hPref : 0 ≤ pref := Real.rpow_nonneg hMv.le _
  have hShape (j : Fin n) : 0 ≤ shape j :=
    mul_nonneg (Real.rpow_nonneg (hLength j) _) (Real.rpow_nonneg (hMass j) _)
  have hNoiseFactor : C₀ * (C₀ * L ^ C₀) ≤ priceFactor := by
    dsimp only [priceFactor, C]
    calc
      _ = (C₀ * C₀) * L ^ C₀ := by ring
      _ ≤ _ := by gcongr; linarith
  have hShapeFactor : C₀ * R ≤ priceFactor := by
    have hCR : C₀ * R ≤ C :=
      mul_le_mul_of_nonneg_left (show R ≤ C₀ + R by linarith) hC₀.le
    exact hCR.trans (le_mul_of_one_le_right hC.le hLog)
  let : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hPrice (j : Fin n) : integratedVariance D (η j) ≤ priceFactor * (noise j + pref * shape j) := by
    by_cases hη : η j = 0
    · simp only [hη, hZero, noise, ne_eq, not_true_eq_false, ite_false, zero_add]
      exact mul_nonneg hFactor (mul_nonneg hPref (hShape j))
    · let : IsFiniteMeasure (η j) := isFiniteMeasure_of_le (freeMeasure D) (hDom j)
      have hPos : 0 < mass j :=
        ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hη) (measure_ne_top _ _)
      obtain ⟨hNoise, hVar⟩ := hSingle i (η j) (family j).2.1 hPos
      have hd := hDiam j hη
      have hScaled :
          (restrictedMeanDiameter D (η j) / Mv) ^ (2 / 3 : ℝ) * mass j ^ (1 / 3 : ℝ) ≤
            R * (pref * shape j) := by
        calc
          _ ≤ (4 * length j / Mv) ^ (2 / 3 : ℝ) * mass j ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (div_nonneg hd.1 hMv.le)
                (div_le_div_of_nonneg_right hd.2 hMv.le) (by norm_num))
              (Real.rpow_nonneg (hMass j) _)
          _ = _ := by
            dsimp only [R, pref, shape]
            rw [Real.div_rpow (mul_nonneg (by norm_num) (hLength j)) hMv.le,
              Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (hLength j), Real.rpow_neg hMv.le]
            ring
      calc
        _ ≤ _ := hVar
        _ ≤ C₀ * (C₀ * L ^ C₀ / Mv + R * (pref * shape j)) :=
          mul_le_mul_of_nonneg_left (add_le_add hNoise hScaled) hC₀.le
        _ = (C₀ * (C₀ * L ^ C₀)) * Mv⁻¹ + (C₀ * R) * (pref * shape j) := by ring
        _ ≤ priceFactor * (noise j + pref * shape j) := by
          rw [show noise j = Mv⁻¹ by simp [noise, hη], mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hNoiseFactor (inv_nonneg.mpr hMv.le))
            (mul_le_mul_of_nonneg_right hShapeFactor (mul_nonneg hPref (hShape j)))
  have hNoiseSum :
      (∑ j, noise j) = ((Finset.univ.filter fun j => η j ≠ 0).card : ℝ) / Mv := by
    dsimp only [noise]
    rw [← Finset.sum_filter]
    simp [div_eq_mul_inv, nsmul_eq_mul]
  change (∑ j, integratedVariance D (η j)) ≤
    priceFactor * (((Finset.univ.filter fun j => η j ≠ 0).card : ℝ) / Mv +
      pref * (∑ j, length j) ^ (2 / 3 : ℝ) * (∑ j, mass j) ^ (1 / 3 : ℝ))
  calc
    _ ≤ ∑ j, priceFactor * (noise j + pref * shape j) := Finset.sum_le_sum fun j _ => hPrice j
    _ = priceFactor * ((∑ j, noise j) + pref * (∑ j, shape j)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      rw [hNoiseSum, mul_assoc pref]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left (shellIntervalHolder length mass hLength hMass) hPref)) hFactor

theorem trialCenterIntervalFamily {β : ℝ} (hβ : 1 < β) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ (O D : Trial), D.β = β → hardStart O.N ≤ O.ρ → 2 ≤ D.N → D.ρ ≤ 1/2 →
        Penalized D (trialCenter O) → ∀ i, IntervalFamilyPriceOn D i C k := by
  obtain ⟨C,k,hC,hk,hFamily⟩ := trialIntervalFamily (zero_lt_one.trans hβ)
  refine ⟨C,k,hC,hk,?_⟩
  intro O D hDβ hρ hN ht hp
  have hMoment : MomentTrial D :=
    ⟨hN,hDβ.symm ▸ hβ,hp.1,(native.slope.1 D (trialCenter O) hp).2⟩
  exact hFamily D hDβ hMoment (trialCenterClock O D hρ hN ht hp).1

end
end SKSharp
