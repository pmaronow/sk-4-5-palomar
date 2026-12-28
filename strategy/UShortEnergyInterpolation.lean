module
public import PathLp

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem weighted_power_interpolation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (J : ℕ) (hJ : 1 < J) {e x : Ω → ℝ} (he : Measurable e) (hx : Measurable x)
    {E X : ℝ} (he₀ : ∀ z, 0 ≤ e z) (heB : ∀ z, e z ≤ E) (hxB : ∀ z, |x z| ≤ X) :
    (∫ z,e z*x z^2 ∂P) ≤
      (∫ z,e z ∂P)^(1-1/(J:ℝ))*(∫ z,e z*x z^(2*J) ∂P)^(1/(J:ℝ)) := by
  let p : ℝ := J
  let q := p/(p-1)
  let f (z : Ω) := (e z)^(1/q)
  let g (z : Ω) := (e z*x z^(2*J))^(1/p)
  have hp : 1 < p := by change (1:ℝ) < (J:ℝ); exact_mod_cast hJ
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := div_pos hp₀ (sub_pos.mpr hp)
  have hRecip : 1/q+1/p = 1 := by
    unfold q
    field_simp [hp₀.ne',ne_of_gt (sub_pos.mpr hp)]
    ring
  have hX2 (z : Ω) : 0 ≤ x z^(2*J) := by rw [pow_mul]; positivity
  have hf₀ (z : Ω) : 0 ≤ f z := Real.rpow_nonneg (he₀ z) _
  have hg₀ (z : Ω) : 0 ≤ g z := Real.rpow_nonneg (mul_nonneg (he₀ z) (hX2 z)) _
  have hfM : Measurable f := (Real.continuous_rpow_const (show 0 ≤ 1/q by positivity)).measurable.comp he
  have hgM : Measurable g := (Real.continuous_rpow_const (show 0 ≤ 1/p by positivity)).measurable.comp (he.mul (hx.pow_const _))
  have hf : MemLp f (ENNReal.ofReal q) P := (MemLp.of_bound hfM.aestronglyMeasurable (E^(1/q))
    (.of_forall fun z => by
      rw [Real.norm_of_nonneg (hf₀ z)]
      exact Real.rpow_le_rpow (he₀ z) (heB z) (by positivity))).mono_exponent le_top
  have hg : MemLp g (ENNReal.ofReal p) P := (MemLp.of_bound hgM.aestronglyMeasurable ((E*X^(2*J))^(1/p))
    (.of_forall fun z => by
      rw [Real.norm_of_nonneg (hg₀ z)]
      have hX := pow_le_pow_left₀ (abs_nonneg _) (hxB z) (2*J)
      rw [pow_mul,pow_mul,sq_abs] at hX
      have hMul := mul_le_mul (heB z) (by simpa only [pow_mul] using hX : x z^(2*J) ≤ X^(2*J))
        (hX2 z) ((he₀ z).trans (heB z))
      exact Real.rpow_le_rpow (mul_nonneg (he₀ z) (hX2 z)) hMul (by positivity))).mono_exponent le_top
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=P) hpq.symm (.of_forall hf₀) (.of_forall hg₀) hf hg
  have hfg (z : Ω) : f z*g z = e z*x z^2 := by
    unfold f g
    rw [Real.mul_rpow (he₀ z) (hX2 z),← mul_assoc,← Real.rpow_add_of_nonneg (he₀ z) (by positivity) (by positivity),
      hRecip,Real.rpow_one,pow_mul,← Real.rpow_natCast (x z^2) J,← Real.rpow_mul (sq_nonneg _)]
    have h : (J:ℝ)*(1/p) = 1 := by unfold p; field_simp
    rw [h,Real.rpow_one]
  have hF (z : Ω) : f z^q = e z := by
    unfold f
    rw [← Real.rpow_mul (he₀ z),one_div_mul_cancel hq₀.ne',Real.rpow_one]
  have hG (z : Ω) : g z^p = e z*x z^(2*J) := by
    unfold g
    rw [← Real.rpow_mul (mul_nonneg (he₀ z) (hX2 z)),one_div_mul_cancel hp₀.ne',Real.rpow_one]
  simp_rw [hfg,hF,hG] at hb
  have hExp : 1/q = 1-1/p := by linarith only [hRecip]
  simpa only [hExp,p] using hb

theorem weighted_power_scale {J : ℕ} (hJ : 1 < J) {M A C₀ C₁ s e L : ℝ}
    (hM : 0 < M) (hA : 1 ≤ A) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hs : 0 ≤ s) (he : 0 ≤ e)
    (hZ : s ≤ C₀/M) (hHigh : e ≤ C₁*A^L/M) :
    s^(1-1/(J:ℝ))*e^(1/(J:ℝ)) ≤ C₀^(1-1/(J:ℝ))*C₁^(1/(J:ℝ))*A^(L/(J:ℝ))/M := by
  have hJ₀ : 0 < (J:ℝ) := Nat.cast_pos.mpr (by omega)
  have hJs : 0 ≤ 1-1/(J:ℝ) := sub_nonneg.mpr ((div_le_one hJ₀).mpr (by exact_mod_cast hJ.le))
  calc
    _ ≤ (C₀/M)^(1-1/(J:ℝ))*(C₁*A^L/M)^(1/(J:ℝ)) := mul_le_mul
      (Real.rpow_le_rpow hs hZ hJs) (Real.rpow_le_rpow he hHigh (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hC₀ hM.le,Real.div_rpow (mul_nonneg hC₁ (Real.rpow_nonneg (zero_le_one.trans hA) _)) hM.le,
        Real.mul_rpow hC₁ (Real.rpow_nonneg (zero_le_one.trans hA) _),← Real.rpow_mul (zero_le_one.trans hA),
        div_mul_div_comm,← Real.rpow_add hM,sub_add_cancel,Real.rpow_one]
      simp only [div_eq_mul_inv, one_mul, mul_assoc]

end
end SKSharp.UpperFlank
