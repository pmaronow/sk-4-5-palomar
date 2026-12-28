module

public import SKUpper.Definitions.Local.VI.ScalarMixture
import Paper.ParisiCDFIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Interval

namespace SKUpper

theorem continuous_scalarPrimitive (μ ν : Paper.ParisiMeasure) :
    Continuous (scalarCDFPrimitive μ ν) := by
  have h := (intervalIntegral.continuous_primitive
    (fun a b => (Paper.parisiCDF_intervalIntegrable μ a b).sub
      (Paper.parisiCDF_intervalIntegrable ν a b)) 1).neg
  convert h using 1
  funext q
  exact intervalIntegral.integral_symm
    (f := fun t : ℝ => Paper.parisiCDF μ t - Paper.parisiCDF ν t) (μ := volume) 1 q

private theorem scalarPrimitive_secondDifference
    (μ ν : Paper.ParisiMeasure) (C top x h : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (htop : x + 2*h < top)
    (increment : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < top →
      Paper.parisiCDF ν b - Paper.parisiCDF ν a ≤ C * (b - a)) :
    scalarCDFPrimitive μ ν x - 2 * scalarCDFPrimitive μ ν (x+h) +
      scalarCDFPrimitive μ ν (x+2*h) ≤ C * h^2 := by
  let f := fun y : ℝ => Paper.parisiCDF μ y - Paper.parisiCDF ν y
  have hf (a b : ℝ) : IntervalIntegrable f volume a b :=
    (Paper.parisiCDF_intervalIntegrable μ a b).sub (Paper.parisiCDF_intervalIntegrable ν a b)
  have hxy : x ≤ x+h := by linarith
  have hShift : (∫ y in x..(x+h), f (y+h)) = ∫ y in (x+h)..(x+2*h), f y := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1
    ring
  have hShiftInt : IntervalIntegrable (fun y => f (y+h)) volume x (x+h) := by
    simpa only [add_sub_cancel_right] using (hf (x+h) (x+h+h)).comp_add_right h
  have hi :
      (∫ y in x..(x+h), f y - f (y+h)) ≤ C * h^2 := by
    calc
      _ ≤ ∫ _y in x..(x+h), C*h := by
        apply intervalIntegral.integral_mono_on hxy ((hf x (x+h)).sub hShiftInt) intervalIntegrable_const
        intro y hy
        have hu := increment y (y+h) (hx.trans hy.1) (by linarith) (by linarith [hy.2])
        have hm := Paper.parisiCDF_monotone μ (show y ≤ y+h by linarith)
        dsimp only [f]
        linarith
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [intervalIntegral.integral_sub (hf x (x+h)) hShiftInt, hShift] at hi
  have ha := intervalIntegral.integral_add_adjacent_intervals (hf x (x+h)) (hf (x+h) 1)
  have hb := intervalIntegral.integral_add_adjacent_intervals (hf (x+h) (x+2*h)) (hf (x+2*h) 1)
  unfold scalarCDFPrimitive
  change (∫ y in x..1, f y) - 2 * (∫ y in (x+h)..1, f y) +
    (∫ y in (x+2*h)..1, f y) ≤ _
  linarith only [ha, hb, hi]

private theorem squareIntegral_affine_le
    (P : ℝ → ℝ) (hP : Continuous P) (x r c : ℝ)
    (hc : c ≠ 0) (hx : x ∈ Icc (0 : ℝ) 1) (he : x+c*r ∈ Icc (0 : ℝ) 1) :
    (∫ t in 0..r, P (x+c*t)^2) ≤ |c|⁻¹ * (∫ t in (0 : ℝ)..1, P t^2) := by
  let f := fun t : ℝ => P t^2
  have hfI : IntervalIntegrable f volume 0 1 := (hP.pow 2).intervalIntegrable _ _
  have hI : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  have hsub : Ι x (x+c*r) ⊆ Ι (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    exact ⟨(le_min hx.1 he.1).trans_lt ht.1, ht.2.trans (max_le hx.2 he.2)⟩
  change (∫ t in 0..r, f (x+c*t)) ≤ _
  rw [intervalIntegral.integral_comp_add_mul f hc, mul_zero, add_zero, smul_eq_mul]
  calc
    _ ≤ |c⁻¹ * (∫ t in x..(x+c*r), f t)| := le_abs_self _
    _ = |c|⁻¹ * |∫ t in x..(x+c*r), f t| := by rw [abs_mul, abs_inv]
    _ ≤ _ := by
      have hm := intervalIntegral.abs_integral_mono_interval (f := f) hsub
        (Filter.Eventually.of_forall (fun t => sq_nonneg (P t))) hfI
      rw [abs_of_nonneg hI] at hm
      exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (abs_nonneg _))

theorem scalarPrimitive_oneSided_square
    (μ ν : Paper.ParisiMeasure) (C top x r : ℝ)
    (hC : 0 ≤ C) (htop : top ≤ 1) (hx : 0 ≤ x) (hxTop : x < top)
    (hr : 0 < r) (hrTop : 4*r ≤ top)
    (increment : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < top →
      Paper.parisiCDF ν b - Paper.parisiCDF ν a ≤ C * (b - a)) :
    r * (max 0 (scalarCDFPrimitive μ ν x - C*r^2))^2 ≤
      8 * (∫ t in (0 : ℝ)..1, scalarCDFPrimitive μ ν t ^ 2) := by
  let P := scalarCDFPrimitive μ ν
  let I := ∫ t in (0 : ℝ)..1, P t^2
  let X := max 0 (P x - C*r^2)
  have hP := continuous_scalarPrimitive μ ν
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxTop.le.trans htop⟩
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  have hdir : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ x + (2*d)*r ∈ Icc (0 : ℝ) top := by
    by_cases hh : x ≤ top/2
    · exact ⟨1, Or.inl rfl, by constructor <;> nlinarith⟩
    · exact ⟨-1, Or.inr rfl, by constructor <;> nlinarith⟩
  obtain ⟨d, hd, hend⟩ := hdir
  have hmiddle : x+d*r ∈ Icc (0 : ℝ) 1 := by
    exact ⟨by linarith [hend.1], by linarith [hend.2, hxTop]⟩
  have hend1 : x+(2*d)*r ∈ Icc (0 : ℝ) 1 := ⟨hend.1, hend.2.trans htop⟩
  have hAbs1 : |d|⁻¹ = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hAbs2 : |2*d|⁻¹ = 1/2 := by rcases hd with rfl | rfl <;> norm_num
  have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hOne := squareIntegral_affine_le P hP x r d hd0 hx1 hmiddle
  have hTwo := squareIntegral_affine_le P hP x r (2*d) (mul_ne_zero (by norm_num) hd0) hx1 hend1
  rw [hAbs1, one_mul] at hOne
  rw [hAbs2] at hTwo
  have hPoint (t : ℝ) (ht : t ∈ Ioo 0 r) :
      X^2 ≤ 5 * (P (x+d*t)^2 + P (x+(2*d)*t)^2) := by
    have hDelta :
        P x - 2*P (x+d*t) + P (x+(2*d)*t) ≤ C*t^2 := by
      rcases hd with rfl | rfl
      · have ht' : x + 2*t < top := by norm_num at hend; linarith [hend.2, ht.2]
        simpa using scalarPrimitive_secondDifference μ ν C top x t hx ht.1.le ht' increment
      · have ht' : 0 ≤ x-2*t := by
          have h0 := hend.1
          norm_num at h0
          linarith [ht.2]
        have he : x-2*t+2*t = x := by ring
        have hmid : x-2*t+t = x+(-1)*t := by ring
        have h2 : x + (2*(-1))*t = x-2*t := by ring
        have hh := scalarPrimitive_secondDifference μ ν C top (x-2*t) t ht' ht.1.le
          (he.symm ▸ hxTop) increment
        rw [he, hmid] at hh
        rw [h2]
        dsimp only [P]
        linarith only [hh]
    have hcr : C*t^2 ≤ C*r^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) hC
    let A := |P (x+d*t)|
    let B := |P (x+(2*d)*t)|
    have hAB : 0 ≤ 2*A+B := by dsimp only [A, B]; positivity
    have hX : X ≤ 2*A+B := max_le hAB (by
      dsimp only [A, B]
      linarith only [hDelta, hcr, le_abs_self (P (x+d*t)), neg_le_abs (P (x+(2*d)*t))])
    calc
      _ ≤ (2*A+B)^2 := pow_le_pow_left₀ (le_max_left _ _) hX 2
      _ ≤ 5*(A^2+B^2) := by nlinarith only [sq_nonneg (A-2*B)]
      _ = _ := by simp only [A, B, sq_abs]
  have hA : IntervalIntegrable (fun t => P (x+d*t)^2) volume 0 r :=
    ((hP.comp (continuous_const.add (continuous_const.mul continuous_id))).pow 2).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t => P (x+(2*d)*t)^2) volume 0 r :=
    ((hP.comp (continuous_const.add (continuous_const.mul continuous_id))).pow 2).intervalIntegrable _ _
  have hInt := intervalIntegral.integral_mono_on_of_le_Ioo hr.le (f := fun _ => X^2)
    (g := fun t => 5 * (P (x+d*t)^2 + P (x+(2*d)*t)^2))
    intervalIntegrable_const ((hA.add hB).const_mul 5) hPoint
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hA hB] at hInt
  change r * X^2 ≤ 8*I
  linarith only [hInt, hOne, hTwo, hI]

end SKUpper
