module
public import Mathlib

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

theorem slidingMonotone_integral {a b h U : ℝ} (_hab : a≤b) (hh : 0≤h)
    (F : ℝ → ℝ) (hF : Monotone F) (h₀ : ∀ x, 0≤F x) (h₁ : ∀ x, F x≤U) :
    (∫ x in a..b, (F (x+h)-F x))≤h*U := by
  have hI (c d : ℝ) : IntervalIntegrable F volume c d := hF.intervalIntegrable
  have hShift : IntervalIntegrable (fun x => F (x+h)) volume a b :=
    (hF.comp (monotone_id.add_const h)).intervalIntegrable
  have hTop₀ : (∫ x in a..a+h, F x)≥0 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => h₀ x)
  have hTop₁ : (∫ x in b..b+h, F x)≤h*U := by
    refine (intervalIntegral.integral_mono_on (by linarith : b≤b+h) (hI b (b+h)) intervalIntegrable_const
      (fun x _ => h₁ x)).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hLeft := intervalIntegral.integral_add_adjacent_intervals (hI a (a+h)) (hI (a+h) (b+h))
  have hRight := intervalIntegral.integral_add_adjacent_intervals (hI a b) (hI b (b+h))
  rw [intervalIntegral.integral_sub hShift (hI a b),intervalIntegral.integral_comp_add_right]
  linarith only [hTop₀,hTop₁,hLeft,hRight]

theorem slidingMonotone_measure {a b s h U : ℝ} (hab : a≤b) (hh : 0≤h)
    {χ : Measure ℝ} (hχ : χ≤volume.restrict (Ioc a b))
    (F : ℝ → ℝ) (hF : Monotone F) (h₀ : ∀ x, 0≤F x) (h₁ : ∀ x, F x≤U) :
    (∫ x, (F (x+s+h)-F (x+s)) ∂χ)≤h*U := by
  let G (x : ℝ) := F (x+s)
  have hG : Monotone G := hF.comp (monotone_id.add_const s)
  have hI : IntervalIntegrable (fun x => G (x+h)-G x) volume a b :=
    ((hG.comp (monotone_id.add_const h)).intervalIntegrable (a := a) (b := b)).sub hG.intervalIntegrable
  have hf : Integrable (fun x => G (x+h)-G x) (volume.restrict (Ioc a b)) := hI.1
  have hG₀ : 0≤ᵐ[volume.restrict (Ioc a b)] fun x => G (x+h)-G x :=
    .of_forall fun x => sub_nonneg.mpr (hG (le_add_of_nonneg_right hh))
  have hE (x : ℝ) : F (x+s+h)-F (x+s)=G (x+h)-G x := by rw [show x+s+h=x+h+s by ring]
  simp_rw [hE]
  refine (integral_mono_measure hχ hG₀ hf).trans ?_
  rw [←intervalIntegral.integral_of_le hab]
  exact slidingMonotone_integral hab hh G hG (fun x => h₀ (x+s)) (fun x => h₁ (x+s))

theorem intervalEnergy_average {a b : ℝ} (hab : a≤b) {F : ℝ → ℝ} (hF : Monotone F) :
    (∫ x in Ioc a b, ∫ y in Ioc a b, (F (max x y)-F (min x y))) ≤
      (b-a)^2*(F b-F a) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let C := F b-F a
  have hν : ν.real univ=b-a := by
    rw [measureReal_restrict_apply_univ,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hFpos : ∀ x y, 0≤F (max x y)-F (min x y) := fun x y => sub_nonneg.mpr (hF (min_le_max))
  have hFbound (x : ℝ) (hx : x∈Ioc a b) (y : ℝ) (hy : y∈Ioc a b) :
      F (max x y)-F (min x y)≤C :=
    sub_le_sub (hF (max_le hx.2 hy.2)) (hF (le_min hx.1.le hy.1.le))
  have hX (x : ℝ) (hx : x∈Ioc a b) : (∫ y, F (max x y)-F (min x y) ∂ν) ≤ (b-a)*C := by
    have h := integral_mono_of_nonneg (μ := ν) (.of_forall (hFpos x)) (integrable_const C)
      (ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioc (hFbound x hx))
    rwa [integral_const,smul_eq_mul,hν] at h
  have h := integral_mono_of_nonneg (μ := ν) (.of_forall fun x => integral_nonneg (hFpos x))
    (integrable_const ((b-a)*C)) (ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioc hX)
  rw [integral_const,smul_eq_mul,hν] at h
  exact h.trans_eq (by unfold C; ring)

end
end SKSharp.Heat.Cubic
