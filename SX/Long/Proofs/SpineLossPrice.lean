module
public import SX.Long.Statements.SpineThermal

namespace SKSharp.Long.Proofs

open MeasureTheory Set
open SKSharp.Long.Spine (tau loss)

private lemma aesm_of_sq_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (h : Integrable (fun x => f x ^ 2) μ) :
    AEStronglyMeasurable f μ :=
  (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable).congr
    (ae_of_all _ fun x => Real.sqrt_sq (hnn x))

private lemma integrable_of_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : Integrable (fun x => |f x|) μ) :
    Integrable f μ :=
  h.mono' hf (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

private lemma amgm_abs (x y l : ℝ) (hl : 0 < l) : |x * y| ≤ (l * x ^ 2 + y ^ 2 / l) / 2 := by
  have hy : y ^ 2 / l * l = y ^ 2 := div_mul_cancel₀ _ hl.ne'
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have e : (l * |x| - |y|) ^ 2 = l ^ 2 * x ^ 2 - 2 * l * (|x| * |y|) + y ^ 2 := by
    rw [← hx2, ← hy2]
    ring
  have h1 : 0 ≤ (l * |x| - |y|) ^ 2 := sq_nonneg _
  have key : l * (|x| * |y| * 2) ≤ l * (l * x ^ 2 + y ^ 2 / l) := by
    nlinarith [e, h1, hy]
  have key2 : |x| * |y| * 2 ≤ l * x ^ 2 + y ^ 2 / l := le_of_mul_le_mul_left key hl
  rw [abs_mul]
  linarith

private lemma integ_amgm {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) (hb2 : Integrable (fun x => b x ^ 2) μ)
    {l : ℝ} (hl : 0 < l) :
    Integrable (fun x => |a x * b x|) μ ∧
      ∫ x, |a x * b x| ∂μ ≤ (l * ∫ x, a x ^ 2 ∂μ + (∫ x, b x ^ 2 ∂μ) / l) / 2 := by
  have hint : Integrable (fun x => (l * a x ^ 2 + b x ^ 2 / l) / 2) μ :=
    ((ha2.const_mul l).add (hb2.div_const l)).div_const 2
  have hmeas : AEStronglyMeasurable (fun x => |a x * b x|) μ :=
    continuous_abs.comp_aestronglyMeasurable (ha.mul hb)
  have hpt : ∀ x, |a x * b x| ≤ (l * a x ^ 2 + b x ^ 2 / l) / 2 :=
    fun x => amgm_abs _ _ _ hl
  have hI : Integrable (fun x => |a x * b x|) μ :=
    hint.mono' hmeas (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hpt x)
  refine ⟨hI, ?_⟩
  calc ∫ x, |a x * b x| ∂μ ≤ ∫ x, (l * a x ^ 2 + b x ^ 2 / l) / 2 ∂μ :=
        integral_mono hI hint (fun x => hpt x)
    _ = (l * ∫ x, a x ^ 2 ∂μ + (∫ x, b x ^ 2 ∂μ) / l) / 2 := by
        rw [integral_div, integral_add (ha2.const_mul l) (hb2.div_const l),
          integral_const_mul, integral_div]

private lemma cs_core (I r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ l : ℝ, 0 < l → I ≤ (l * (r * r) + (s * s) / l) / 2) : I ≤ r * s := by
  have hr' : r ≠ 0 := hr.ne'
  have hs' : s ≠ 0 := hs.ne'
  have hl := h (s / r) (div_pos hs hr)
  have e : (s / r * (r * r) + s * s / (s / r)) / 2 = r * s := by
    field_simp
    ring
  linarith

private lemma sqrt_cs_bound (I X0 J : ℝ) (hX : 0 < X0) (hJ : 0 ≤ J)
    (h : ∀ l : ℝ, 0 < l → I ≤ (l * X0 + J / l) / 2) :
    I ≤ Real.sqrt (X0 * J) := by
  rcases hJ.eq_or_lt with hJ0 | hJpos
  · have hI : I ≤ 0 := by
      by_contra hc
      have hc' : 0 < I := not_le.mp hc
      have hl := h (I / X0) (div_pos hc' hX)
      rw [← hJ0, zero_div, add_zero, div_mul_cancel₀ _ hX.ne'] at hl
      linarith
    rw [← hJ0, mul_zero, Real.sqrt_zero]
    exact hI
  · have := cs_core I (Real.sqrt X0) (Real.sqrt J) (Real.sqrt_pos.mpr hX)
      (Real.sqrt_pos.mpr hJpos) (fun l hl => by
        rw [Real.mul_self_sqrt hX.le, Real.mul_self_sqrt hJ]
        exact h l hl)
    rw [Real.sqrt_mul hX.le]
    exact this

private lemma a_sq_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {τ : α → ℝ} (hnn : ∀ x, 0 ≤ τ x) (hτ : Integrable (fun x => τ x ^ 2) μ)
    {v M t : ℝ} (hv : 0 < v) (hM : 0 < M) (hmass : μ.real Set.univ ≤ 2 * v)
    (hτb : ∫ x, τ x ^ 2 ∂μ ≤ t ^ 2 / (M * v)) :
    AEStronglyMeasurable (fun x => v * τ x + 1 / Real.sqrt M) μ ∧
    Integrable (fun x => (v * τ x + 1 / Real.sqrt M) ^ 2) μ ∧
    ∫ x, (v * τ x + 1 / Real.sqrt M) ^ 2 ∂μ ≤ 2 * v * (t ^ 2 + 2) / M := by
  have hc2 : (1 / Real.sqrt M) ^ 2 = 1 / M := by
    rw [div_pow, one_pow, Real.sq_sqrt hM.le]
  have hτm : AEStronglyMeasurable τ μ := aesm_of_sq_int hnn hτ
  have hA : AEStronglyMeasurable (fun x => v * τ x + 1 / Real.sqrt M) μ :=
    (hτm.const_mul v).add aestronglyMeasurable_const
  have hRHS : Integrable (fun x => 2 * v ^ 2 * τ x ^ 2 + 2 * (1 / M)) μ :=
    (hτ.const_mul (2 * v ^ 2)).add (integrable_const _)
  have hpt : ∀ x, (v * τ x + 1 / Real.sqrt M) ^ 2 ≤ 2 * v ^ 2 * τ x ^ 2 + 2 * (1 / M) := by
    intro x
    rw [← hc2]
    nlinarith [sq_nonneg (v * τ x - 1 / Real.sqrt M)]
  have hLint : Integrable (fun x => (v * τ x + 1 / Real.sqrt M) ^ 2) μ :=
    hRHS.mono' (hA.pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨hA, hLint, ?_⟩
  have hsplit : ∫ x, (2 * v ^ 2 * τ x ^ 2 + 2 * (1 / M)) ∂μ
      = 2 * v ^ 2 * ∫ x, τ x ^ 2 ∂μ + μ.real Set.univ * (2 * (1 / M)) := by
    rw [integral_add (hτ.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul]
  have hb : 2 * v ^ 2 * ∫ x, τ x ^ 2 ∂μ + μ.real Set.univ * (2 * (1 / M))
      ≤ 2 * v ^ 2 * (t ^ 2 / (M * v)) + 2 * v * (2 * (1 / M)) :=
    add_le_add (mul_le_mul_of_nonneg_left hτb (by positivity))
      (mul_le_mul_of_nonneg_right hmass (mul_nonneg (by norm_num) (one_div_nonneg.mpr hM.le)))
  have he : 2 * v ^ 2 * (t ^ 2 / (M * v)) + 2 * v * (2 * (1 / M)) = 2 * v * (t ^ 2 + 2) / M := by
    have hv' : v ≠ 0 := hv.ne'
    have hM' : M ≠ 0 := hM.ne'
    field_simp
  calc ∫ x, (v * τ x + 1 / Real.sqrt M) ^ 2 ∂μ
      ≤ ∫ x, (2 * v ^ 2 * τ x ^ 2 + 2 * (1 / M)) ∂μ :=
        integral_mono hLint hRHS (fun x => hpt x)
    _ = 2 * v ^ 2 * ∫ x, τ x ^ 2 ∂μ + μ.real Set.univ * (2 * (1 / M)) := hsplit
    _ ≤ 2 * v ^ 2 * (t ^ 2 / (M * v)) + 2 * v * (2 * (1 / M)) := hb
    _ = 2 * v * (t ^ 2 + 2) / M := he

private lemma prod_term_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {a b : α → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ) (hb2 : Integrable (fun x => b x ^ 2) μ)
    {v M t : ℝ} (hv : 0 < v) (hM : 0 < M)
    (hA : ∫ x, a x ^ 2 ∂μ ≤ 2 * v * (t ^ 2 + 2) / M)
    (hB : ∫ x, b x ^ 2 ∂μ ≤ t ^ 2 / (M * v)) :
    Integrable (fun x => |a x * b x|) μ ∧ ∫ x, |a x * b x| ∂μ ≤ (3 * t ^ 2 + 4) / (2 * M) := by
  obtain ⟨hI, hbd⟩ := integ_amgm (l := 1 / v) ha hb ha2 hb2 (one_div_pos.mpr hv)
  refine ⟨hI, hbd.trans ?_⟩
  have h1 : 1 / v * ∫ x, a x ^ 2 ∂μ ≤ 1 / v * (2 * v * (t ^ 2 + 2) / M) :=
    mul_le_mul_of_nonneg_left hA (one_div_nonneg.mpr hv.le)
  have h2 : (∫ x, b x ^ 2 ∂μ) / (1 / v) ≤ (t ^ 2 / (M * v)) / (1 / v) :=
    div_le_div_of_nonneg_right hB (one_div_nonneg.mpr hv.le)
  have e1 : 1 / v * (2 * v * (t ^ 2 + 2) / M) = 2 * (t ^ 2 + 2) / M := by
    have hv' : v ≠ 0 := hv.ne'
    field_simp
  have e2 : (t ^ 2 / (M * v)) / (1 / v) = t ^ 2 / M := by
    have hv' : v ≠ 0 := hv.ne'
    have hM' : M ≠ 0 := hM.ne'
    field_simp
  have e3 : (3 * t ^ 2 + 4) / (2 * M) = (2 * (t ^ 2 + 2) / M + t ^ 2 / M) / 2 := by
    have hM' : M ≠ 0 := hM.ne'
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  linarith

private lemma cone_term_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a c : α → ℝ} {X0 J : ℝ} (ha : AEStronglyMeasurable a μ)
    (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hA : ∫ x, a x ^ 2 ∂μ ≤ X0) (hX0 : 0 < X0) (hJ0 : 0 ≤ J)
    (hc : Integrable (fun x => Real.sqrt (c x) ^ 2) μ)
    (hcm : AEStronglyMeasurable (fun x => Real.sqrt (c x)) μ)
    (hcJ : ∫ x, Real.sqrt (c x) ^ 2 ∂μ ≤ J) :
    Integrable (fun x => |a x * Real.sqrt (c x)|) μ ∧
    ∫ x, |a x * Real.sqrt (c x)| ∂μ ≤ Real.sqrt (X0 * J) := by
  refine ⟨(integ_amgm (l := 1) ha hcm ha2 hc one_pos).1, ?_⟩
  apply sqrt_cs_bound _ X0 J hX0 hJ0
  intro l hl
  refine (integ_amgm ha hcm ha2 hc hl).2.trans ?_
  gcongr

private lemma abs_mix (A B H x y w : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    |A * (32 * (B * x + H * (y + w)))| = 32 * (B * |A * x| + H * |A * y| + H * |A * w|) := by
  have hS : 0 ≤ 32 * (B * x + H * (y + w)) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hB hx) (mul_nonneg hH (add_nonneg hy hw)))
  rw [abs_mul, abs_of_nonneg hS, abs_mul A x, abs_mul A y, abs_mul A w,
    abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hw]
  ring

private lemma integrable_combo3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X1 X2 X3 : α → ℝ} (B H c : ℝ) (i1 : Integrable X1 μ) (i2 : Integrable X2 μ)
    (i3 : Integrable X3 μ) :
    Integrable (fun z => c * (B * X1 z + H * X2 z + H * X3 z)) μ := by
  have h1 : Integrable (fun z => B * X1 z + H * X2 z) μ :=
    (i1.const_mul B).add (i2.const_mul H)
  have h2 : Integrable (fun z => B * X1 z + H * X2 z + H * X3 z) μ :=
    h1.add (i3.const_mul H)
  exact h2.const_mul c

private lemma integral_combo {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f X1 X2 X3 : α → ℝ} (B H : ℝ)
    (key : ∀ z, |f z| = 32 * (B * X1 z + H * X2 z + H * X3 z))
    (i1 : Integrable X1 μ) (i2 : Integrable X2 μ) (i3 : Integrable X3 μ) :
    ∫ z, |f z| ∂μ = 32 * (B * ∫ z, X1 z ∂μ + H * ∫ z, X2 z ∂μ + H * ∫ z, X3 z ∂μ) := by
  have iB : Integrable (fun z => B * X1 z) μ := i1.const_mul B
  have iH2 : Integrable (fun z => H * X2 z) μ := i2.const_mul H
  have iH3 : Integrable (fun z => H * X3 z) μ := i3.const_mul H
  have i12 : Integrable (fun z => B * X1 z + H * X2 z) μ := iB.add iH2
  have hsum : ∫ z, (B * X1 z + H * X2 z + H * X3 z) ∂μ
      = ∫ z, (B * X1 z + H * X2 z) ∂μ + ∫ z, H * X3 z ∂μ := integral_add i12 iH3
  have hsum2 : ∫ z, (B * X1 z + H * X2 z) ∂μ = ∫ z, B * X1 z ∂μ + ∫ z, H * X2 z ∂μ :=
    integral_add iB iH2
  rw [integral_congr_ae (ae_of_all _ key), integral_const_mul, hsum, hsum2, integral_const_mul,
    integral_const_mul, integral_const_mul]

private lemma cone_price (B M H RL P rs t v J : ℝ) (hB : 0 < B) (hM : 0 < M) (hH : 0 ≤ H)
    (hRL0 : 0 ≤ RL) (hRLt : RL ≤ t) (hg : B / M + H * Real.sqrt (v * J / M) ≤ RL * P)
    (hPr : P ≤ rs) (ht : 0 ≤ t) :
    B / M ≤ t * rs ∧ H * Real.sqrt (v * J / M) ≤ t * rs := by
  have hQpos : 0 < B / M := div_pos hB hM
  have hsq : 0 ≤ H * Real.sqrt (v * J / M) := mul_nonneg hH (Real.sqrt_nonneg _)
  have hPnn : 0 ≤ P := by
    by_contra hneg
    have hneg' : P < 0 := not_le.mp hneg
    have h1 : RL * P ≤ 0 := by nlinarith
    linarith
  have hRP : RL * P ≤ t * P := mul_le_mul_of_nonneg_right hRLt hPnn
  have htP : t * P ≤ t * rs := mul_le_mul_of_nonneg_left hPr ht
  constructor <;> linarith

private lemma mixed_final (t B H M rs K I1 I2 I3 S : ℝ) (ht : 16 ≤ t) (hB : 0 < B)
    (hH : 0 < H) (hHB : H ≤ B) (hM : 0 < M) (hK : K = (3 * t ^ 2 + 4) / (2 * M))
    (hK1 : B / M ≤ t * rs) (hI1 : I1 ≤ K) (hI2 : I2 ≤ K) (hI2nn : 0 ≤ I2)
    (hI3 : I3 ≤ S) (hS : H * S ≤ t ^ 2 * (t * rs)) :
    32 * (B * I1 + H * I2 + H * I3) ≤ t ^ 5 * rs := by
  have hTq : 0 ≤ t * rs := le_trans (div_nonneg hB.le hM.le) hK1
  have hW : 0 ≤ (3 * t ^ 2 + 4) / 2 := by positivity
  have hBK : B * K = B / M * ((3 * t ^ 2 + 4) / 2) := by
    rw [hK]
    ring
  have hBKW : B * K ≤ t * rs * ((3 * t ^ 2 + 4) / 2) := by
    rw [hBK]
    exact mul_le_mul_of_nonneg_right hK1 hW
  have e1 : B * I1 ≤ B * K := mul_le_mul_of_nonneg_left hI1 hB.le
  have e3 : H * I2 ≤ B * K :=
    le_trans (mul_le_mul_of_nonneg_right hHB hI2nn) (mul_le_mul_of_nonneg_left hI2 hB.le)
  have e4 : H * I3 ≤ H * S := mul_le_mul_of_nonneg_left hI3 hH.le
  have ht2 : 256 ≤ t ^ 2 := by nlinarith
  have hpow : 32 * (4 * t ^ 2 + 4) ≤ t ^ 4 := by
    have h4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)]
  have hsum : B * I1 + H * I2 + H * I3
      ≤ 2 * (t * rs * ((3 * t ^ 2 + 4) / 2)) + t ^ 2 * (t * rs) := by
    linarith
  have h5 : t * rs * (32 * (4 * t ^ 2 + 4)) ≤ t * rs * t ^ 4 :=
    mul_le_mul_of_nonneg_left hpow hTq
  have h7 : 32 * (2 * (t * rs * ((3 * t ^ 2 + 4) / 2)) + t ^ 2 * (t * rs))
      = t * rs * (32 * (4 * t ^ 2 + 4)) := by ring
  have h6 : t * rs * t ^ 4 = t ^ 5 * rs := by ring
  have h8 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 32)
  linarith

public theorem SpineLossPrice : SKSharp.Long.Spine.LossPriceStatement := by
  intro d t hD hB
  unfold SKSharp.Long.Spine.Band at hB
  obtain ⟨-, ht16, hRL, hBand⟩ := hB
  unfold SKSharp.Long.Spine.LossPrice
  have hH : 0 < d.H := hD.pos.1
  have hHB : d.H ≤ d.B := hD.pos.2.1
  have hM : 0 < d.M := hD.pos.2.2.2.1
  have hv : 0 < d.v := hD.pos.2.2.2.2.1
  have hB0 : 0 < d.B := lt_of_lt_of_le hH hHB
  have ht0 : 0 ≤ t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ht2 : 256 ≤ t ^ 2 := by nlinarith
  have hL0 : 0 ≤ d.L := by
    have h2 : (0 : ℝ) ≤ (d.D.N : ℝ) := Nat.cast_nonneg _
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (d.D.N : ℝ) by linarith)
    unfold SKSharp.Long.Row.L SKUpper.logSize
    linarith
  have hRL0 : 0 ≤ d.R * d.L ^ d.R := mul_nonneg (by linarith [d.hR]) (Real.rpow_nonneg hL0 _)
  have hIV : 0 ≤ SKUpper.integratedVariance d.D d.η :=
    integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
  have hrs : SKUpper.pressureBudget d.D.N * d.A ^ (-(1 / 100 : ℝ)) ≤ d.restScale := by
    have h1 : 0 ≤ d.B * d.H * SKUpper.integratedVariance d.D d.η :=
      mul_nonneg (mul_nonneg hB0.le hH.le) hIV
    have h2 : 0 ≤ d.H / d.M := div_nonneg hH.le hM.le
    unfold SKSharp.Long.Row.restScale
    linarith
  have hgeo : d.B / d.M + d.H * Real.sqrt (d.v * SKSharp.UpperFlank.actualCone d.D d.B d.π / d.M)
      ≤ d.R * d.L ^ d.R * (SKUpper.pressureBudget d.D.N * d.A ^ (-(1 / 100 : ℝ))) :=
    d.geo.cone
  obtain ⟨hK1, hK2⟩ := cone_price d.B d.M d.H (d.R * d.L ^ d.R)
    (SKUpper.pressureBudget d.D.N * d.A ^ (-(1 / 100 : ℝ))) d.restScale t d.v
    (SKSharp.UpperFlank.actualCone d.D d.B d.π) hB0 hM hH.le hRL0 hRL hgeo hrs ht0
  have hJ0 : 0 ≤ SKSharp.UpperFlank.actualCone d.D d.B d.π := by
    unfold SKSharp.UpperFlank.actualCone
    exact integral_nonneg fun z => SKSharp.UpperFlank.actualConeAt_nonneg _ _ _
  have hX0 : 0 < 2 * d.v * (t ^ 2 + 2) / d.M :=
    div_pos (mul_pos (mul_pos two_pos hv) (by positivity)) hM
  have hS : d.H * Real.sqrt (2 * d.v * (t ^ 2 + 2) / d.M * SKSharp.UpperFlank.actualCone d.D d.B d.π)
      ≤ t ^ 2 * (t * d.restScale) := by
    have hsq2 : Real.sqrt (2 * (t ^ 2 + 2)) ≤ t ^ 2 := by
      calc Real.sqrt (2 * (t ^ 2 + 2)) ≤ Real.sqrt ((t ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = t ^ 2 := Real.sqrt_sq (by positivity)
    have hXJ : 2 * d.v * (t ^ 2 + 2) / d.M * SKSharp.UpperFlank.actualCone d.D d.B d.π
        = 2 * (t ^ 2 + 2) * (d.v * SKSharp.UpperFlank.actualCone d.D d.B d.π / d.M) := by
      ring
    rw [hXJ, Real.sqrt_mul (show (0 : ℝ) ≤ 2 * (t ^ 2 + 2) by positivity)]
    calc d.H * (Real.sqrt (2 * (t ^ 2 + 2)) * Real.sqrt (d.v * SKSharp.UpperFlank.actualCone d.D d.B d.π / d.M))
        = Real.sqrt (2 * (t ^ 2 + 2)) * (d.H * Real.sqrt (d.v * SKSharp.UpperFlank.actualCone d.D d.B d.π / d.M)) := by
          ring
      _ ≤ t ^ 2 * (d.H * Real.sqrt (d.v * SKSharp.UpperFlank.actualCone d.D d.B d.π / d.M)) :=
          mul_le_mul_of_nonneg_right hsq2 (mul_nonneg hH.le (Real.sqrt_nonneg _))
      _ ≤ t ^ 2 * (t * d.restScale) :=
          mul_le_mul_of_nonneg_left hK2 (by positivity)
  intro s b
  obtain ⟨hfin, -, hmass, -, -, -⟩ := hD.bounds s
  obtain ⟨hcI, hcJ, hg⟩ := hBand s
  obtain ⟨hτ2i, hτ2b⟩ := hg Prod.snd (by simp)
  obtain ⟨hτ1i, hτ1b⟩ := hg Prod.fst (by simp)
  set μ := SKSharp.Long.Spine.law d s with hμ
  have : IsFiniteMeasure μ := hfin
  have hτ2nn : ∀ z : SKSharp.LongList, 0 ≤ tau d z.2 := fun z => Real.sqrt_nonneg _
  have hτ1nn : ∀ z : SKSharp.LongList, 0 ≤ tau d z.1 := fun z => Real.sqrt_nonneg _
  have hcnn : ∀ z : SKSharp.LongList, 0 ≤ SKSharp.UpperFlank.actualConeAt d.D d.B z :=
    fun z => SKSharp.UpperFlank.actualConeAt_nonneg _ _ _
  have hτ2m : AEStronglyMeasurable (fun z : SKSharp.LongList => tau d z.2) μ :=
    aesm_of_sq_int hτ2nn hτ2i
  have hτ1m : AEStronglyMeasurable (fun z : SKSharp.LongList => tau d z.1) μ :=
    aesm_of_sq_int hτ1nn hτ1i
  have hcm : AEStronglyMeasurable
      (fun z : SKSharp.LongList => Real.sqrt (SKSharp.UpperFlank.actualConeAt d.D d.B z)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hcI.aestronglyMeasurable
  have hcsq : Integrable
      (fun z : SKSharp.LongList => Real.sqrt (SKSharp.UpperFlank.actualConeAt d.D d.B z) ^ 2) μ :=
    hcI.congr (ae_of_all _ fun z => (Real.sq_sqrt (hcnn z)).symm)
  have hcJ' : ∫ z, Real.sqrt (SKSharp.UpperFlank.actualConeAt d.D d.B z) ^ 2 ∂μ
      ≤ SKSharp.UpperFlank.actualCone d.D d.B d.π :=
    (integral_congr_ae (ae_of_all _ fun z => Real.sq_sqrt (hcnn z))).le.trans hcJ
  obtain ⟨hA, hA2, hAb⟩ := a_sq_bound (μ := μ)
    (τ := fun z : SKSharp.LongList => tau d z.2) hτ2nn hτ2i hv hM hmass hτ2b
  obtain ⟨hI1, hI1b⟩ := prod_term_bound (μ := μ)
    (a := fun z : SKSharp.LongList => d.v * tau d z.2 + 1 / Real.sqrt d.M)
    (b := fun z : SKSharp.LongList => tau d z.2)
    hA hτ2m hA2 hτ2i hv hM hAb hτ2b
  obtain ⟨hI2, hI2b⟩ := prod_term_bound (μ := μ)
    (a := fun z : SKSharp.LongList => d.v * tau d z.2 + 1 / Real.sqrt d.M)
    (b := fun z : SKSharp.LongList => tau d z.1)
    hA hτ1m hA2 hτ1i hv hM hAb hτ1b
  have hl0 : ∀ z : SKSharp.LongList, loss d false z = 32 * tau d z.2 :=
    fun z => by simp [SKSharp.Long.Spine.loss]
  have hl1 : ∀ z : SKSharp.LongList, loss d true z
      = 32 * (d.B * tau d z.2 + d.H * (tau d z.1 + Real.sqrt (SKSharp.UpperFlank.actualConeAt d.D d.B z))) :=
    fun z => by simp [SKSharp.Long.Spine.loss]
  cases b
  ·
    show (Integrable (fun z => (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z) μ ∧
        ∫ z, |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z| ∂μ ≤ t ^ 5 * (1 / d.M)) ∧
        ((1 : ℝ) / d.M ≤ t * (1 / d.M))
    have key0 : ∀ z : SKSharp.LongList,
        |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z|
          = 32 * |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * tau d z.2| := by
      intro z
      rw [hl0 z, show ∀ x y : ℝ, x * (32 * y) = 32 * (x * y) from fun x y => by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    have hlin : AEStronglyMeasurable
        (fun z : SKSharp.LongList => 32 * ((d.v * tau d z.2 + 1 / Real.sqrt d.M) * tau d z.2)) μ :=
      (hA.mul hτ2m).const_mul 32
    have hfm : AEStronglyMeasurable
        (fun z : SKSharp.LongList => (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z) μ :=
      hlin.congr (ae_of_all _ fun z =>
        show 32 * ((d.v * tau d z.2 + 1 / Real.sqrt d.M) * tau d z.2)
          = (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z by
          rw [hl0 z]
          ring)
    have hIF : Integrable
        (fun z : SKSharp.LongList => (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z) μ :=
      integrable_of_abs hfm ((hI1.const_mul 32).congr (ae_of_all _ fun z => (key0 z).symm))
    have hint : ∫ z, |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d false z| ∂μ
        = 32 * ∫ z, |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * tau d z.2| ∂μ := by
      rw [integral_congr_ae (ae_of_all _ key0), integral_const_mul]
    have hK : 32 * ((3 * t ^ 2 + 4) / (2 * d.M)) ≤ t ^ 5 * (1 / d.M) := by
      have e : 32 * ((3 * t ^ 2 + 4) / (2 * d.M)) = (16 * (3 * t ^ 2 + 4)) * (1 / d.M) := by
        have hM' : d.M ≠ 0 := hM.ne'
        field_simp
        ring
      have h16 : 16 * (3 * t ^ 2 + 4) ≤ t ^ 5 := by
        have ht4 : 256 * t ^ 2 ≤ t ^ 4 := by
          have h4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
          nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)]
        have ht5 : 16 * t ^ 4 ≤ t ^ 5 := by
          have h5 : t ^ 5 = t * t ^ 4 := by ring
          rw [h5]
          exact mul_le_mul_of_nonneg_right ht16 (by positivity)
        nlinarith [sq_nonneg t]
      rw [e]
      exact mul_le_mul_of_nonneg_right h16 (one_div_nonneg.mpr hM.le)
    refine ⟨⟨hIF, ?_⟩, ?_⟩
    · rw [hint]
      linarith [hI1b, hK]
    · exact le_mul_of_one_le_left (one_div_nonneg.mpr hM.le) ht1
  ·
    show (Integrable (fun z => (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d true z) μ ∧
        ∫ z, |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d true z| ∂μ ≤ t ^ 5 * d.restScale) ∧
        (d.B / d.M ≤ t * d.restScale)
    obtain ⟨hI3i, hI3b⟩ := cone_term_bound (μ := μ)
      (a := fun z : SKSharp.LongList => d.v * tau d z.2 + 1 / Real.sqrt d.M)
      (c := fun z => SKSharp.UpperFlank.actualConeAt d.D d.B z)
      (X0 := 2 * d.v * (t ^ 2 + 2) / d.M)
      (J := SKSharp.UpperFlank.actualCone d.D d.B d.π) hA hA2 hAb hX0 hJ0 hcsq hcm hcJ'
    have key : ∀ z : SKSharp.LongList,
        |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d true z|
          = 32 * (d.B * |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * tau d z.2|
            + d.H * |(d.v * tau d z.2 + 1 / Real.sqrt d.M) * tau d z.1|
            + d.H * |(d.v * tau d z.2 + 1 / Real.sqrt d.M)
                * Real.sqrt (SKSharp.UpperFlank.actualConeAt d.D d.B z)|) := by
      intro z
      rw [hl1 z]
      exact abs_mix _ _ _ _ _ _ hB0.le hH.le (hτ2nn z) (hτ1nn z) (Real.sqrt_nonneg _)
    have hF := integral_combo (μ := μ) d.B d.H key hI1 hI2 hI3i
    have hmix := mixed_final t d.B d.H d.M d.restScale ((3 * t ^ 2 + 4) / (2 * d.M)) _ _ _ _
      ht16 hB0 hH hHB hM rfl hK1 hI1b hI2b (integral_nonneg fun z => abs_nonneg _) hI3b hS
    have hlossm : AEStronglyMeasurable (fun z : SKSharp.LongList => loss d true z) μ := by
      have h1 : AEStronglyMeasurable
          (fun z : SKSharp.LongList => d.B * tau d z.2
            + d.H * (tau d z.1 + Real.sqrt (SKSharp.UpperFlank.actualConeAt d.D d.B z))) μ :=
        (hτ2m.const_mul d.B).add ((hτ1m.add hcm).const_mul d.H)
      exact (h1.const_mul 32).congr (ae_of_all _ fun z => (hl1 z).symm)
    have hfm : AEStronglyMeasurable
        (fun z : SKSharp.LongList => (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d true z) μ :=
      hA.mul hlossm
    have hIF : Integrable
        (fun z : SKSharp.LongList => (d.v * tau d z.2 + 1 / Real.sqrt d.M) * loss d true z) μ :=
      integrable_of_abs hfm ((integrable_combo3 d.B d.H 32 hI1 hI2 hI3i).congr
        (ae_of_all _ fun z => (key z).symm))
    refine ⟨⟨hIF, ?_⟩, hK1⟩
    rw [hF]
    exact hmix

end SKSharp.Long.Proofs
