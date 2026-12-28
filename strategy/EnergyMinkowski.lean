module
public import Targets.ParisiStepInterchange
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 625000
set_option backward.isDefEq.respectTransparency false

theorem integral_lpNorm_le_envelope {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {ν : Measure T} [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (F : Ω × T → ℝ) (hF : Measurable F) (C : ℝ) (hB : ∀ z, F z ∈ Icc (0:ℝ) C)
    (k : ℕ) (hk : 1 < k) (A : T → ℝ) (hA : Integrable A ν) (hAn : ∀ᵐ y ∂ν, 0 ≤ A y)
    (hM : ∀ᵐ y ∂ν, (∫ x,F (x,y)^k ∂P) ≤ (A y)^k) :
    lpNorm (fun x => ∫ y,F (x,y) ∂ν) (k:ENNReal) P ≤ ∫ y,A y ∂ν := by
  let G := fun z => ENNReal.ofReal (F z)
  let L := fun x => ∫ y,F (x,y) ∂ν
  let p := (k:ℝ)
  have hp : 1 < p := by change 1 < (k:ℝ); exact_mod_cast hk
  have pk : 0 < p := zero_lt_one.trans hp
  have hi₁ (x : Ω) : Integrable (fun y => F (x,y)) ν :=
    Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable C
      (.of_forall fun y => by rw [Real.norm_of_nonneg (hB (x,y)).1]; exact (hB (x,y)).2)
  have hi₂ (y : T) : Integrable (fun x => F (x,y)^k) P :=
    Integrable.of_bound ((hF.comp measurable_prodMk_right).pow_const k).aestronglyMeasurable (C^k)
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (pow_nonneg (hB (x,y)).1 _)]
        exact pow_le_pow_left₀ (hB (x,y)).1 (hB (x,y)).2 _)
  have hLn (x : Ω) : 0 ≤ L x := integral_nonneg fun y => (hB (x,y)).1
  have hLm : Measurable L := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hLB (x : Ω) : ‖L x‖ ≤ C * ν.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hB (x,y)).1]; exact (hB (x,y)).2)
  have hiL : Integrable (fun x => L x^k) P :=
    Integrable.of_bound (hLm.pow_const k).aestronglyMeasurable ((C*ν.real univ)^k)
      (.of_forall fun x => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLB x) _)
  have eL (x : Ω) : (∫⁻ y,G (x,y) ∂ν) = ENNReal.ofReal (L x) :=
    (ofReal_integral_eq_lintegral_ofReal (hi₁ x) (.of_forall fun y => (hB (x,y)).1)).symm
  have eI : (∫⁻ x, (∫⁻ y,G (x,y) ∂ν)^p ∂P) = ENNReal.ofReal (∫ x,L x^k ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiL (.of_forall fun x => pow_nonneg (hLn x) _)]
    apply lintegral_congr
    intro x
    rw [eL,ENNReal.ofReal_rpow_of_nonneg (hLn x) pk.le]
    exact congrArg ENNReal.ofReal (Real.rpow_natCast (L x) k)
  have eJ (y : T) : (∫⁻ x,G (x,y)^p ∂P) = ENNReal.ofReal (∫ x,F (x,y)^k ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi₂ y) (.of_forall fun x => pow_nonneg (hB (x,y)).1 _)]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (F (x,y))^p = ENNReal.ofReal (F (x,y)^k)
    rw [ENNReal.ofReal_rpow_of_nonneg (hB (x,y)).1 pk.le]
    exact congrArg ENNReal.ofReal (Real.rpow_natCast (F (x,y)) k)
  have hJ : ∀ᵐ y ∂ν, (∫⁻ x,G (x,y)^p ∂P)^(1/p) ≤ ENNReal.ofReal (A y) := by
    filter_upwards [hAn,hM] with y hy hm
    rw [eJ]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hm) (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hy _) (by positivity),← Real.rpow_natCast_mul hy]
    rw [show (k:ℝ)*(1/p)=1 by unfold p; field_simp,Real.rpow_one]
  have hI0 : (∫⁻ x, (∫⁻ y,G (x,y) ∂ν)^p ∂P) ≠ ∞ := eI.trans_ne ENNReal.ofReal_ne_top
  have hMain := (SpinGlass.Targets.lintegral_minkowski_of_finite hF.ennreal_ofReal hp hI0).trans (lintegral_mono_ae hJ)
  rw [eI,← ofReal_integral_eq_lintegral_ofReal hA hAn] at hMain
  have hN := integral_nonneg (fun x => pow_nonneg (hLn x) k) (μ := P)
  rw [ENNReal.ofReal_rpow_of_nonneg hN (by positivity)] at hMain
  have hr : 0 ≤ ∫ y,A y ∂ν := integral_nonneg_of_ae hAn
  have hk0 : (k:ENNReal) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hk).ne'
  change lpNorm L (k:ENNReal) P ≤ _
  rw [lpNorm_eq_integral_norm_rpow_toReal hk0 (by simp) hLm.aestronglyMeasurable]
  simp_rw [ENNReal.toReal_natCast,Real.norm_of_nonneg (hLn _),Real.rpow_natCast]
  simpa only [p,one_div] using (ENNReal.ofReal_le_ofReal_iff hr).mp hMain

end
end SKSharp.Energy
