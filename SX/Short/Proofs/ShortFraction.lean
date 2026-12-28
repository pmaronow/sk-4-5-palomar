module
public import SX.Short.Statements.Weights

namespace SKSharp.Short.Proofs

open MeasureTheory

private lemma rz_scaled_identity (e s d E L : ℝ) (he : 0 < e) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    s * ((E + d * L) / (e + d * s)) =
      (s / (e + d * s)) * E + (1 - e / (e + d * s)) * L := by
  have hApos : 0 < e + d * s := by have := mul_nonneg hd hs; linarith
  have hA : e + d * s ≠ 0 := hApos.ne'
  field_simp
  ring

private lemma rz_unscaled_identity (e s d E L : ℝ) (hApos : 0 < e + d * s) :
    e * ((E + d * L) / (e + d * s)) =
      (e / (e + d * s)) * E + (e * d / (e + d * s)) * L := by
  have hA : e + d * s ≠ 0 := hApos.ne'
  field_simp

private lemma rz_scaled_bound (e s d E L : ℝ) (he : 0 < e) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    |s * ((E + d * L) / (e + d * s))| ≤ (s / e) * |E| + 1 * |L| := by
  have hApos : 0 < e + d * s := by have := mul_nonneg hd hs; linarith
  rw [rz_scaled_identity e s d E L he hs hd]
  have h1 : |s / (e + d * s)| ≤ s / e := by
    rw [abs_of_nonneg (div_nonneg hs hApos.le)]
    apply div_le_div_of_nonneg_left hs he
    have := mul_nonneg hd hs
    linarith
  have h2 : |1 - e / (e + d * s)| ≤ 1 := by
    have h0 : 0 ≤ e / (e + d * s) := div_nonneg he.le hApos.le
    have h3 : e / (e + d * s) ≤ 1 := by
      rw [div_le_one hApos]
      have := mul_nonneg hd hs
      linarith
    rw [abs_le]
    constructor <;> linarith
  calc |s / (e + d * s) * E + (1 - e / (e + d * s)) * L|
      ≤ |s / (e + d * s) * E| + |(1 - e / (e + d * s)) * L| := abs_add_le _ _
    _ = |s / (e + d * s)| * |E| + |1 - e / (e + d * s)| * |L| := by
        rw [abs_mul, abs_mul]
    _ ≤ (s / e) * |E| + 1 * |L| :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

private lemma rz_unscaled_bound (e s d E L : ℝ) (he : 0 < e) (hs : 0 < s) (hd : 0 ≤ d) :
    |e * ((E + d * L) / (e + d * s))| ≤ |E| + (e / s) * |L| := by
  have hApos : 0 < e + d * s := by have := mul_nonneg hd hs.le; linarith
  have hsne : s ≠ 0 := hs.ne'
  have hAne : e + d * s ≠ 0 := hApos.ne'
  rw [rz_unscaled_identity e s d E L hApos]
  have h1 : |e / (e + d * s)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg he.le hApos.le), div_le_one hApos]
    have := mul_nonneg hd hs.le
    linarith
  have h2 : |e * d / (e + d * s)| ≤ e / s := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg he.le hd) hApos.le)]
    have key : e / s - e * d / (e + d * s) = e ^ 2 / (s * (e + d * s)) := by
      field_simp
      ring
    have hnn : 0 ≤ e ^ 2 / (s * (e + d * s)) :=
      div_nonneg (sq_nonneg e) (mul_pos hs hApos).le
    linarith
  calc |e / (e + d * s) * E + e * d / (e + d * s) * L|
      ≤ |e / (e + d * s) * E| + |e * d / (e + d * s) * L| := abs_add_le _ _
    _ = |e / (e + d * s)| * |E| + |e * d / (e + d * s)| * |L| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * |E| + (e / s) * |L| :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = |E| + (e / s) * |L| := by ring

private lemma listAbs_cost_bound {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (g E L : Z → ℝ) (a b c1 c2 c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE : Integrable E χ) (hL : Integrable L χ)
    (hEc : SKSharp.UpperFlank.listAbs χ E ≤ c1) (hLc : SKSharp.UpperFlank.listAbs χ L ≤ c2)
    (hsum : a * c1 + b * c2 ≤ c) (hg : AEStronglyMeasurable g χ)
    (hbd : ∀ᵐ z ∂χ, |g z| ≤ a * |E z| + b * |L z|) :
    Integrable g χ ∧ SKSharp.UpperFlank.listAbs χ g ≤ c := by
  have hEa : Integrable (fun z => a * |E z|) χ := hE.abs.const_mul a
  have hLb : Integrable (fun z => b * |L z|) χ := hL.abs.const_mul b
  have hH : Integrable (fun z => a * |E z| + b * |L z|) χ := hEa.add hLb
  have hgI : Integrable g χ := by
    refine hH.mono' hg ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact hz
  refine ⟨hgI, ?_⟩
  have hmono : ∫ z, |g z| ∂χ ≤ ∫ z, (a * |E z| + b * |L z|) ∂χ :=
    integral_mono_ae hgI.abs hH (by filter_upwards [hbd] with z hz; exact hz)
  have hsplit : ∫ z, (a * |E z| + b * |L z|) ∂χ
      = a * SKSharp.UpperFlank.listAbs χ E + b * SKSharp.UpperFlank.listAbs χ L := by
    rw [integral_add hEa hLb, integral_const_mul, integral_const_mul]
    rfl
  have hE' : a * SKSharp.UpperFlank.listAbs χ E ≤ a * c1 := mul_le_mul_of_nonneg_left hEc ha
  have hL' : b * SKSharp.UpperFlank.listAbs χ L ≤ b * c2 := mul_le_mul_of_nonneg_left hLc hb
  show ∫ z, |g z| ∂χ ≤ c
  linarith

private lemma zero_scaled_part {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (zd A d E L : Z → ℝ) (e s : ℝ) (he : 0 < e) (hs : 0 ≤ s)
    (hAdef : ∀ z, A z = e + d z * s) (hAm : Measurable A)
    (hdpos : ∀ᵐ z ∂χ, 0 < d z)
    (hzd : ∀ᵐ z ∂χ, zd z = E z + d z * L z)
    (hE : Integrable E χ) (hL : Integrable L χ)
    (hEc : SKSharp.UpperFlank.listAbs χ E ≤ e / 2)
    (hLc : SKSharp.UpperFlank.listAbs χ L ≤ s / 2) :
    Integrable (fun z => s * (zd z / A z)) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => s * (zd z / A z)) ≤ s := by
  have he' : e ≠ 0 := he.ne'
  have hid : ∀ᵐ z ∂χ, s * (zd z / A z) = (s / A z) * E z + (1 - e / A z) * L z := by
    filter_upwards [hdpos, hzd] with z hz hzz
    rw [hAdef z, hzz]
    exact rz_scaled_identity e s (d z) (E z) (L z) he hs hz.le
  have hm1 : Measurable (fun z => s / A z) := measurable_const.div hAm
  have hm2 : Measurable (fun z => 1 - e / A z) :=
    measurable_const.sub (measurable_const.div hAm)
  have hgm : AEStronglyMeasurable (fun z => (s / A z) * E z + (1 - e / A z) * L z) χ :=
    (hm1.aestronglyMeasurable.mul hE.aestronglyMeasurable).add
      (hm2.aestronglyMeasurable.mul hL.aestronglyMeasurable)
  have hSm : AEStronglyMeasurable (fun z => s * (zd z / A z)) χ :=
    hgm.congr (by filter_upwards [hid] with z hz; exact hz.symm)
  have hbd : ∀ᵐ z ∂χ, |s * (zd z / A z)| ≤ (s / e) * |E z| + 1 * |L z| := by
    filter_upwards [hdpos, hzd] with z hz hzz
    rw [hAdef z, hzz]
    exact rz_scaled_bound e s (d z) (E z) (L z) he hs hz.le
  have hsum : s / e * (e / 2) + 1 * (s / 2) ≤ s := by
    have h : s / e * (e / 2) = s / 2 := by field_simp
    linarith
  exact listAbs_cost_bound χ (fun z => s * (zd z / A z)) E L (s / e) 1 (e / 2) (s / 2) s
    (div_nonneg hs he.le) zero_le_one hE hL hEc hLc hsum hSm hbd

private lemma zero_unscaled_part {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (zd A d E L : Z → ℝ) (e s : ℝ) (he : 0 < e) (hs : 0 ≤ s)
    (hAdef : ∀ z, A z = e + d z * s) (hAm : Measurable A)
    (hdpos : ∀ᵐ z ∂χ, 0 < d z)
    (hzd : ∀ᵐ z ∂χ, zd z = E z + d z * L z)
    (hE : Integrable E χ) (hL : Integrable L χ)
    (hEc : SKSharp.UpperFlank.listAbs χ E ≤ e / 2)
    (hLc : SKSharp.UpperFlank.listAbs χ L ≤ s / 2) :
    Integrable (fun z => e * (zd z / A z)) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => e * (zd z / A z)) ≤ e := by
  have he' : e ≠ 0 := he.ne'
  rcases hs.eq_or_lt with hs0 | hspos
  ·
    subst hs0
    have hLc0 : SKSharp.UpperFlank.listAbs χ L ≤ 0 := by simpa using hLc
    have hzero : ∫ z, |L z| ∂χ = 0 :=
      le_antisymm hLc0 (integral_nonneg fun z => abs_nonneg _)
    have hLae : (fun z => |L z|) =ᵐ[χ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg (L z)) hL.abs).mp hzero
    have hL0 : ∀ᵐ z ∂χ, L z = 0 := by
      filter_upwards [hLae] with z hz
      simpa using hz
    have hUE : (fun z => e * (zd z / A z)) =ᵐ[χ] E := by
      filter_upwards [hL0, hzd] with z hz0 hzz
      rw [hAdef z, hzz, hz0]
      simp only [mul_zero, add_zero]
      field_simp
    have hUi : Integrable (fun z => e * (zd z / A z)) χ := hE.congr hUE.symm
    refine ⟨hUi, ?_⟩
    have hEqAbs : (fun z => |e * (zd z / A z)|) =ᵐ[χ] (fun z => |E z|) := by
      filter_upwards [hUE] with z hz
      simp only [hz]
    have hint : ∫ z, |e * (zd z / A z)| ∂χ = SKSharp.UpperFlank.listAbs χ E :=
      integral_congr_ae hEqAbs
    show ∫ z, |e * (zd z / A z)| ∂χ ≤ e
    linarith
  ·
    have hsne : s ≠ 0 := hspos.ne'
    have hdfun : ∀ z, d z = (A z - e) / s := fun z => by
      rw [hAdef z, add_sub_cancel_left, mul_div_assoc, div_self hsne, mul_one]
    have hdm : Measurable d := by
      have hfun : d = fun z => (A z - e) / s := funext hdfun
      rw [hfun]
      exact (hAm.sub_const e).div_const s
    have hm1 : Measurable (fun z => e / A z) := measurable_const.div hAm
    have hm2 : Measurable (fun z => e * d z / A z) := (measurable_const.mul hdm).div hAm
    have hid : ∀ᵐ z ∂χ, e * (zd z / A z) = (e / A z) * E z + (e * d z / A z) * L z := by
      filter_upwards [hdpos, hzd] with z hz hzz
      have hApos : 0 < e + d z * s := add_pos_of_pos_of_nonneg he (mul_nonneg hz.le hs)
      rw [hAdef z, hzz]
      exact rz_unscaled_identity e s (d z) (E z) (L z) hApos
    have hgm : AEStronglyMeasurable (fun z => (e / A z) * E z + (e * d z / A z) * L z) χ :=
      (hm1.aestronglyMeasurable.mul hE.aestronglyMeasurable).add
        (hm2.aestronglyMeasurable.mul hL.aestronglyMeasurable)
    have hUm : AEStronglyMeasurable (fun z => e * (zd z / A z)) χ :=
      hgm.congr (by filter_upwards [hid] with z hz; exact hz.symm)
    have hbd : ∀ᵐ z ∂χ, |e * (zd z / A z)| ≤ 1 * |E z| + (e / s) * |L z| := by
      filter_upwards [hdpos, hzd] with z hz hzz
      rw [hAdef z, hzz, one_mul]
      exact rz_unscaled_bound e s (d z) (E z) (L z) he hspos hz.le
    have hsum : 1 * (e / 2) + (e / s) * (s / 2) ≤ e := by
      have h : e / s * (s / 2) = e / 2 := by field_simp
      linarith
    exact listAbs_cost_bound χ (fun z => e * (zd z / A z)) E L 1 (e / s) (e / 2) (s / 2) e
      zero_le_one (div_nonneg he.le hspos.le) hE hL hEc hLc hsum hUm hbd

public theorem ShortFraction : SKSharp.ShortFractionStatement := by
  unfold SKSharp.ShortFractionStatement
  intro s n x Z _ u _hu f w k hAdm hSplit
  obtain ⟨hMeas, hs0, he0, hpos⟩ := hAdm
  obtain ⟨E, L, hEq, hE, hL⟩ := hSplit
  unfold SKSharp.ShortRun.Cost at hE hL
  have hdpos : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z := hpos.mono fun z hz => hz.1
  unfold SKSharp.ShortRun.ZeroPrice SKSharp.ShortRun.Cost
  exact ⟨zero_scaled_part u.χ (u.zeroDiff f w) (u.allowance k w) (fun z => u.δ w.length z) E L
      (u.unscaled k w.length) (u.scaled k w.length) he0 hs0 (fun z => rfl) hMeas hdpos hEq
      hE.1 hL.1 hE.2 hL.2,
    zero_unscaled_part u.χ (u.zeroDiff f w) (u.allowance k w) (fun z => u.δ w.length z) E L
      (u.unscaled k w.length) (u.scaled k w.length) he0 hs0 (fun z => rfl) hMeas hdpos hEq
      hE.1 hL.1 hE.2 hL.2⟩

end SKSharp.Short.Proofs
