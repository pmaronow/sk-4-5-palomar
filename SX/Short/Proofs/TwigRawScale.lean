module
public import SX.Short.Statements.TwigShift
public import EnergyArmIntegral
public import EnergyMixedEarlier

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace
open SKSharp.Twig
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

private theorem amgm2_prod {u v x y : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : u ^ 3 ≤ x) (h2 : v ^ 3 ≤ y ^ 2) : u * v ≤ (x + 2 * y) / 3 := by
  have hp : (u * v) ^ 3 ≤ ((x + 2 * y) / 3) ^ 3 := by
    have h3 : u ^ 3 * v ^ 3 ≤ x * y ^ 2 := mul_le_mul h1 h2 (pow_nonneg hv 3) hx
    have h4 : x * y ^ 2 ≤ ((x + 2 * y) / 3) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : (0:ℝ) ≤ x + 8 * y)]
    calc (u * v) ^ 3 = u ^ 3 * v ^ 3 := by ring
      _ ≤ x * y ^ 2 := h3
      _ ≤ _ := h4
  have hM : 0 ≤ (x + 2 * y) / 3 := by positivity
  exact le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) hM hp

private theorem amgm3_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc, sq_nonneg (a - b),
    sq_nonneg (b - c), sq_nonneg (a - c), mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (a - c)))]

private theorem int_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

private theorem lyapunov {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    (∫ x, |g x| ∂μ) ^ 3 ≤ ∫ x, |g x| ^ 3 ∂μ ∧
      (∫ x, g x ^ 2 ∂μ) ^ 3 ≤ (∫ x, |g x| ^ 3 ∂μ) ^ 2 := by
  have hm : Measurable (fun x => |g x|) := continuous_abs.measurable.comp hg
  have hm3 : Measurable (fun x => |g x| ^ 3) := hm.pow_const 3
  have hm2 : Measurable (fun x => g x ^ 2) := hg.pow_const 2
  have hI1 : Integrable (fun x => |g x|) μ :=
    int_bdd hm fun x => by rw [abs_abs]; exact hC x
  have hI3 : Integrable (fun x => |g x| ^ 3) μ := int_bdd hm3 (C := C ^ 3) fun x => by
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 3
  have hI2 : Integrable (fun x => g x ^ 2) μ := int_bdd hm2 (C := C ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  obtain ⟨m, hm_eq⟩ : ∃ m, ∫ x, |g x| ∂μ = m := ⟨_, rfl⟩
  obtain ⟨y, hy_eq⟩ : ∃ y, ∫ x, |g x| ^ 3 ∂μ = y := ⟨_, rfl⟩
  obtain ⟨Q, hQ_eq⟩ : ∃ Q, ∫ x, g x ^ 2 ∂μ = Q := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [← hm_eq]; exact integral_nonneg fun x => abs_nonneg _
  have hQ0 : 0 ≤ Q := by
    rw [← hQ_eq]; exact integral_nonneg fun x => sq_nonneg _

  have hpt1 : ∀ x, 3 * m ^ 2 * |g x| - 2 * m ^ 3 ≤ |g x| ^ 3 := fun x => by
    have ht : 0 ≤ |g x| := abs_nonneg _
    nlinarith [mul_nonneg (sq_nonneg (|g x| - m)) (by linarith : (0:ℝ) ≤ |g x| + 2 * m)]
  have hL1 : ∫ x, (3 * m ^ 2 * |g x| - 2 * m ^ 3) ∂μ ≤ ∫ x, |g x| ^ 3 ∂μ :=
    integral_mono ((hI1.const_mul _).sub (integrable_const _)) hI3 hpt1
  have hcomp1 : ∫ x, (3 * m ^ 2 * |g x| - 2 * m ^ 3) ∂μ = m ^ 3 := by
    rw [integral_sub (hI1.const_mul _) (integrable_const _), integral_const_mul, hm_eq]
    simp
    ring
  have hmy : m ^ 3 ≤ y := by
    rw [hcomp1, hy_eq] at hL1
    exact hL1

  have hs2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ0
  have hpt2 : ∀ x, Real.sqrt Q * g x ^ 2 ≤ 2 / 3 * |g x| ^ 3 + Real.sqrt Q ^ 3 / 3 := fun x => by
    have ht : 0 ≤ |g x| := abs_nonneg _
    have hs : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
    rw [← sq_abs (g x)]
    nlinarith [mul_nonneg (sq_nonneg (|g x| - Real.sqrt Q))
      (by linarith : (0:ℝ) ≤ 2 * |g x| + Real.sqrt Q)]
  have hL2 : ∫ x, Real.sqrt Q * g x ^ 2 ∂μ ≤
      ∫ x, (2 / 3 * |g x| ^ 3 + Real.sqrt Q ^ 3 / 3) ∂μ :=
    integral_mono (hI2.const_mul _) ((hI3.const_mul _).add (integrable_const _)) hpt2
  have hR2 : ∫ x, (2 / 3 * |g x| ^ 3 + Real.sqrt Q ^ 3 / 3) ∂μ =
      2 / 3 * y + Real.sqrt Q ^ 3 / 3 := by
    rw [integral_add (hI3.const_mul _) (integrable_const _), integral_const_mul, hy_eq]
    simp
  have hcub : Real.sqrt Q ^ 3 ≤ y := by
    rw [integral_const_mul, hQ_eq, hR2] at hL2
    have h3 : Real.sqrt Q * Q = Real.sqrt Q ^ 3 := by
      nth_rewrite 2 [← hs2]
      ring
    linarith [hL2, h3]
  have hQy : Q ^ 3 ≤ y ^ 2 := by
    rw [← hs2]
    have h0 : 0 ≤ Real.sqrt Q ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
    calc (Real.sqrt Q ^ 2) ^ 3 = (Real.sqrt Q ^ 3) ^ 2 := by ring
      _ ≤ y ^ 2 := pow_le_pow_left₀ h0 hcub 2
  refine ⟨?_, ?_⟩
  · rw [hm_eq, hy_eq]; exact hmy
  · rw [hQ_eq, hy_eq]; exact hQy

private def BM {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] (h : Ω × T → ℝ) : Prop :=
  Measurable h ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, |h q| ≤ C

private theorem bm_add {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {f g : Ω × T → ℝ} (hf : BM f) (hg : BM g) : BM (fun q => f q + g q) := by
  obtain ⟨hfm, Cf, hCf0, hCf⟩ := hf
  obtain ⟨hgm, Cg, hCg0, hCg⟩ := hg
  exact ⟨hfm.add hgm, Cf + Cg, add_nonneg hCf0 hCg0, fun q =>
    (abs_add_le _ _).trans (add_le_add (hCf q) (hCg q))⟩

private theorem bm_mul {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {f g : Ω × T → ℝ} (hf : BM f) (hg : BM g) : BM (fun q => f q * g q) := by
  obtain ⟨hfm, Cf, hCf0, hCf⟩ := hf
  obtain ⟨hgm, Cg, hCg0, hCg⟩ := hg
  exact ⟨hfm.mul hgm, Cf * Cg, mul_nonneg hCf0 hCg0, fun q => by
    rw [abs_mul]; exact mul_le_mul (hCf q) (hCg q) (abs_nonneg _) hCf0⟩

private theorem bm_const {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] (c : ℝ) :
    BM (fun _ : Ω × T => c) :=
  ⟨measurable_const, |c|, abs_nonneg _, fun _ => le_rfl⟩

private theorem bm_pow {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {f : Ω × T → ℝ} (hf : BM f) (n : ℕ) : BM (fun q => f q ^ n) := by
  obtain ⟨hfm, C, hC0, hC⟩ := hf
  exact ⟨hfm.pow_const n, C ^ n, pow_nonneg hC0 n, fun q => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC q) n⟩

private theorem bm_snd {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {w : T → ℝ} (hw : Measurable w) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, |w y| ≤ C) :
    BM (fun q : Ω × T => w q.2) :=
  ⟨hw.comp measurable_snd, C, hC0, fun q => hC q.2⟩

private theorem bm_snd_sub {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {w : T → ℝ} (hw : Measurable w) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, |w y| ≤ C)
    (c : ℝ) : BM (fun q : Ω × T => c * w q.2) :=
  bm_mul (bm_const c) (bm_snd hw hC0 hC)

private theorem kint {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {h : Ω × T → ℝ} (hh : BM h) :
    Integrable (fun ω => ∫ y, h (ω, y) ∂(κ ω)) μ := by
  obtain ⟨hm, C, hC0, hC⟩ := hh
  have hsm : StronglyMeasurable (fun ω => ∫ y, h (ω, y) ∂(κ ω)) :=
    StronglyMeasurable.integral_kernel_prod_right' hm.stronglyMeasurable
  refine Integrable.of_bound hsm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h2 := norm_integral_le_of_norm_le_const (μ := κ ω) (C := C)
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC (ω, y))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
  exact h2

private theorem dI_add {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω × T → ℝ} (hf : BM f) (hg : BM g) :
    ∫ ω, ∫ y, (f (ω, y) + g (ω, y)) ∂(κ ω) ∂μ =
      ∫ ω, ∫ y, f (ω, y) ∂(κ ω) ∂μ + ∫ ω, ∫ y, g (ω, y) ∂(κ ω) ∂μ := by
  rw [← integral_add (kint κ μ hf) (kint κ μ hg)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_add Integrable.of_finite Integrable.of_finite

private theorem dI_const_mul {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (κ : Kernel Ω T) (μ : Measure Ω) (c : ℝ) (f : Ω × T → ℝ) :
    ∫ ω, ∫ y, c * f (ω, y) ∂(κ ω) ∂μ = c * ∫ ω, ∫ y, f (ω, y) ∂(κ ω) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact integral_const_mul _ _

private theorem dI_mono {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω × T → ℝ} (hf : BM f) (hg : BM g) (hle : ∀ q, f q ≤ g q) :
    ∫ ω, ∫ y, f (ω, y) ∂(κ ω) ∂μ ≤ ∫ ω, ∫ y, g (ω, y) ∂(κ ω) ∂μ :=
  integral_mono (kint κ μ hf) (kint κ μ hg) fun ω =>
    integral_mono Integrable.of_finite Integrable.of_finite fun y => hle (ω, y)

private theorem dI_nonneg {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω × T → ℝ} (hf : ∀ q, 0 ≤ f q) :
    0 ≤ ∫ ω, ∫ y, f (ω, y) ∂(κ ω) ∂μ :=
  integral_nonneg fun ω => integral_nonneg fun y => hf (ω, y)

private theorem dI_abs {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : Ω × T → ℝ} (hG : BM G) (h : ∀ q, |F q| ≤ G q) :
    |∫ ω, ∫ y, F (ω, y) ∂(κ ω) ∂μ| ≤ ∫ ω, ∫ y, G (ω, y) ∂(κ ω) ∂μ := by
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
    (kint κ μ hG) (Filter.Eventually.of_forall fun ω => ?_)
  refine (abs_integral_le_integral_abs).trans ?_
  exact integral_mono Integrable.of_finite Integrable.of_finite fun y => h (ω, y)

private theorem mixed_cs {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F P1 P2 : Ω × T → ℝ} {W0 : T → ℝ} {c CW : ℝ} (hc : 0 ≤ c)
    (hP1 : BM P1) (hP2 : BM P2) (hW : Measurable W0) (hCW0 : 0 ≤ CW)
    (hWb : ∀ y, |W0 y| ≤ CW) (hW0 : ∀ y, 0 ≤ W0 y)
    (hFb : ∀ ω y, |F (ω, y)| ≤ c * (W0 y * (|P1 (ω, y)| * |P2 (ω, y)|))) :
    |∫ ω, ∫ y, F (ω, y) ∂(κ ω) ∂μ| ≤
      c * Real.sqrt (∫ ω, ∫ y, W0 y ^ 2 ∂(κ ω) ∂μ) *
        Real.sqrt (∫ ω, ∫ y, (P1 (ω, y) * P2 (ω, y)) ^ 2 ∂(κ ω) ∂μ) := by
  have hA : BM (fun q : Ω × T => W0 q.2 ^ 2) :=
    bm_pow (bm_snd hW hCW0 hWb) 2
  have hB : BM (fun q : Ω × T => (P1 q * P2 q) ^ 2) :=
    bm_pow (bm_mul hP1 hP2) 2

  have hin : ∀ ω, |∫ y, F (ω, y) ∂(κ ω)| ≤
      c * (Real.sqrt (∫ y, W0 y ^ 2 ∂(κ ω)) * Real.sqrt (∫ y, (P1 (ω, y) * P2 (ω, y)) ^ 2 ∂(κ ω))) := by
    intro ω
    have h1 : |∫ y, F (ω, y) ∂(κ ω)| ≤ ∫ y, c * (W0 y * (|P1 (ω, y)| * |P2 (ω, y)|)) ∂(κ ω) :=
      (abs_integral_le_integral_abs).trans
        (integral_mono Integrable.of_finite Integrable.of_finite fun y => hFb ω y)
    have h2 : ∫ y, W0 y * (|P1 (ω, y)| * |P2 (ω, y)|) ∂(κ ω) ≤
        Real.sqrt (∫ y, W0 y ^ 2 ∂(κ ω)) * Real.sqrt (∫ y, (P1 (ω, y) * P2 (ω, y)) ^ 2 ∂(κ ω)) := by
      have hcs := SKSharp.Energy.integral_abs_le_sqrt_mul (μ := κ ω)
        (f := fun y => W0 y * (P1 (ω, y) * P2 (ω, y)))
        (A := fun y => W0 y ^ 2) (B := fun y => (P1 (ω, y) * P2 (ω, y)) ^ 2)
        Integrable.of_finite Integrable.of_finite
        (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.sqrt_sq (hW0 y), Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (hW0 y)])
      have hEq : ∫ y, W0 y * (|P1 (ω, y)| * |P2 (ω, y)|) ∂(κ ω) =
          ∫ y, |W0 y * (P1 (ω, y) * P2 (ω, y))| ∂(κ ω) :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by
          dsimp only
          rw [abs_mul, abs_mul, abs_of_nonneg (hW0 y)])
      rw [hEq]
      exact hcs
    calc |∫ y, F (ω, y) ∂(κ ω)|
        ≤ ∫ y, c * (W0 y * (|P1 (ω, y)| * |P2 (ω, y)|)) ∂(κ ω) := h1
      _ = c * ∫ y, W0 y * (|P1 (ω, y)| * |P2 (ω, y)|) ∂(κ ω) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc

  have hAint := kint κ μ hA
  have hBint := kint κ μ hB
  have hCS := SKSharp.Energy.integral_abs_le_sqrt_mul (μ := μ)
    (f := fun ω => ∫ y, F (ω, y) ∂(κ ω))
    (A := fun ω => c ^ 2 * ∫ y, W0 y ^ 2 ∂(κ ω))
    (B := fun ω => ∫ y, (P1 (ω, y) * P2 (ω, y)) ^ 2 ∂(κ ω))
    (hAint.const_mul (c ^ 2)) hBint
    (Filter.Eventually.of_forall fun ω =>
      mul_nonneg (sq_nonneg c) (integral_nonneg fun y => sq_nonneg _))
    (Filter.Eventually.of_forall fun ω => integral_nonneg fun y => sq_nonneg _)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
      calc |∫ y, F (ω, y) ∂(κ ω)|
          ≤ _ := hin ω
        _ = _ := by ring)
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at hCS
  calc |∫ ω, ∫ y, F (ω, y) ∂(κ ω) ∂μ|
      ≤ ∫ ω, |∫ y, F (ω, y) ∂(κ ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hCS
    _ = _ := by ring

open SKSharp.Path

private theorem abs_overlap_sub_le (D : Trial) (q : Level) (σ τ : Configuration D.N) :
    |overlap D.N σ τ - expectedSelfOverlap D q| ≤ 2 := by
  have h1 := abs_vectorOverlap_le_one D.positiveSize σ τ
  have h2 := Path.mean01 D q
  have h3 : |expectedSelfOverlap D q| ≤ 1 := by
    rw [abs_of_nonneg h2.1]; exact h2.2
  have h4 := abs_sub (overlap D.N σ τ) (expectedSelfOverlap D q)
  linarith

private theorem abs_proj_le (D : Trial) (q p : Level) (σ : Configuration D.N)
    (ω : Path.Point D) :
    |⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ - expectedSelfOverlap D q| ≤ 2 := by
  have h : |⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [Path.unitSpin_norm, one_mul]; exact Path.meanNorm D p ω)
  have h2 := Path.mean01 D q
  have h3 : |expectedSelfOverlap D q| ≤ 1 := by
    rw [abs_of_nonneg h2.1]; exact h2.2
  have h4 := abs_sub (⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ) (expectedSelfOverlap D q)
  linarith

private theorem proj_BM (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (l : ℕ) (q p : Level)
    (j : Bool) :
    BM (fun w : Path.Point D × Record D l => proj D q p j w.1 w.2) := by
  refine ⟨?_, 2, by norm_num, fun w => abs_proj_le D q p (w.2.2 j) w.1⟩
  have h1 : Measurable (fun w : Path.Point D × Record D l => Path.unitSpin D (w.2.2 j)) :=
    (measurable_of_finite (fun y : Record D l => Path.unitSpin D (y.2 j))).comp measurable_snd
  have h2 : Measurable (fun w : Path.Point D × Record D l => Path.x D p w.1) :=
    ((Path.x_past D hN hρ (le_refl p)).mono (Path.pastLe hN hρ p) le_rfl).comp measurable_fst
  exact (h1.inner h2).sub_const _

private noncomputable def wordF (D : Trial) (W : ℝ) {l : ℕ} (τ : Fin l → Level) (y : Record D l) : ℝ :=
  ∏ i, (1 + |Y D τ i y| / W)

private theorem wordF_nonneg (D : Trial) {W : ℝ} (hW : 0 < W) {l : ℕ} (τ : Fin l → Level)
    (y : Record D l) : 0 ≤ wordF D W τ y := by
  unfold wordF
  exact Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW.le)

private theorem wordF_le (D : Trial) {W : ℝ} (hW : 0 < W) {l : ℕ} (τ : Fin l → Level)
    (y : Record D l) : |wordF D W τ y| ≤ (1 + 2 / W) ^ l := by
  rw [abs_of_nonneg (wordF_nonneg D hW τ y)]
  unfold wordF
  calc ∏ i, (1 + |Y D τ i y| / W) ≤ ∏ _i : Fin l, (1 + 2 / W) := by
        gcongr with i _
        exact abs_overlap_sub_le D (τ i) (y.1 (i, false)) (y.1 (i, true))
    _ = (1 + 2 / W) ^ l := by simp

private theorem wordF_BM (D : Trial) {W : ℝ} (hW : 0 < W) (l : ℕ) (τ : Fin l → Level) :
    BM (fun w : Path.Point D × Record D l => wordF D W τ w.2) :=
  ⟨(measurable_of_finite (wordF D W τ)).comp measurable_snd,
    (1 + 2 / W) ^ l, pow_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_two hW.le)) l,
    fun w => wordF_le D hW τ w.2⟩

private theorem replica_lyap (D : Trial) (a : Level) :
    (replicaMoment D a 1 1) ^ 3 ≤ replicaMoment D a 1 3 ∧
      (replicaMoment D a 1 2) ^ 3 ≤ (replicaMoment D a 1 3) ^ 2 := by
  have : IsProbabilityMeasure (replicaLaw D a) := by unfold replicaLaw; infer_instance
  have H := lyapunov (μ := replicaLaw D a)
    (g := fun z => overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a)
    (Measurable.sub_const ((measurable_of_finite
      (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)).comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))) _)
    (C := 2) (fun z => abs_overlap_sub_le D a z.2.1 z.2.2)
  have e1 : replicaMoment D a 1 1 =
      ∫ z, |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a| ∂replicaLaw D a := by
    unfold replicaMoment; simp only [div_one, pow_one]
  have e2 : replicaMoment D a 1 2 =
      ∫ z, (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a) ^ 2 ∂replicaLaw D a := by
    unfold replicaMoment; simp only [div_one, sq_abs]
  have e3 : replicaMoment D a 1 3 =
      ∫ z, |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D a| ^ 3 ∂replicaLaw D a := by
    unfold replicaMoment; simp only [div_one]
  rw [e1, e2, e3]
  exact H

private theorem replica_scale (D : Trial) (a : Level) {W : ℝ} (hW : 0 < W) :
    replicaMoment D a 1 4 = W ^ 4 * replicaMoment D a W 4 := by
  unfold replicaMoment
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [div_one, abs_div, abs_of_pos hW, div_pow]
  field_simp

private theorem ae_of_map_le {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (η : Measure Level) {g : Z → Level} (hg : Measurable g) (hle : χ.map g ≤ η)
    {Q : Level → Prop} (hQ : ∀ᵐ q ∂η, Q q) : ∀ᵐ z ∂χ, Q (g z) :=
  ae_of_ae_map hg.aemeasurable (Filter.Eventually.filter_mono (ae_mono hle) hQ)

private theorem sqrt_le_of_sq {V Y : ℝ} (hY : 0 ≤ Y) (h : V ≤ Y ^ 2) : Real.sqrt V ≤ Y :=
  (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hY))

private theorem bm_abs' {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {f : Ω × T → ℝ} (hf : BM f) : BM (fun q => |f q|) := by
  obtain ⟨hm, C, hC0, hC⟩ := hf
  exact ⟨continuous_abs.measurable.comp hm, C, hC0, fun q => by rw [abs_abs]; exact hC q⟩

private theorem dI_lin2 {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ] (a b : ℝ)
    {f g : Ω × T → ℝ} (hf : BM f) (hg : BM g) :
    ∫ ω, ∫ y, (a * f (ω, y) + b * g (ω, y)) ∂(κ ω) ∂μ =
      a * (∫ ω, ∫ y, f (ω, y) ∂(κ ω) ∂μ) + b * ∫ ω, ∫ y, g (ω, y) ∂(κ ω) ∂μ := by
  have hinner : ∀ ω, ∫ y, (a * f (ω, y) + b * g (ω, y)) ∂(κ ω) =
      a * (∫ y, f (ω, y) ∂(κ ω)) + b * ∫ y, g (ω, y) ∂(κ ω) := fun ω => by
    have i1 : Integrable (fun y => f (ω, y)) (κ ω) := Integrable.of_finite
    have i2 : Integrable (fun y => g (ω, y)) (κ ω) := Integrable.of_finite
    rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]
  simp_rw [hinner]
  rw [integral_add ((kint κ μ hf).const_mul a) ((kint κ μ hg).const_mul b),
    integral_const_mul, integral_const_mul]

private theorem dI_lin3 {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ] (a b c : ℝ)
    {f g h : Ω × T → ℝ} (hf : BM f) (hg : BM g) (hh : BM h) :
    ∫ ω, ∫ y, (a * f (ω, y) + b * g (ω, y) + c * h (ω, y)) ∂(κ ω) ∂μ =
      a * (∫ ω, ∫ y, f (ω, y) ∂(κ ω) ∂μ) + b * (∫ ω, ∫ y, g (ω, y) ∂(κ ω) ∂μ) +
        c * ∫ ω, ∫ y, h (ω, y) ∂(κ ω) ∂μ := by
  have hinner : ∀ ω, ∫ y, (a * f (ω, y) + b * g (ω, y) + c * h (ω, y)) ∂(κ ω) =
      a * (∫ y, f (ω, y) ∂(κ ω)) + b * (∫ y, g (ω, y) ∂(κ ω)) + c * ∫ y, h (ω, y) ∂(κ ω) := fun ω => by
    have i1 : Integrable (fun y => f (ω, y)) (κ ω) := Integrable.of_finite
    have i2 : Integrable (fun y => g (ω, y)) (κ ω) := Integrable.of_finite
    have i3 : Integrable (fun y => h (ω, y)) (κ ω) := Integrable.of_finite
    have j1 : Integrable (fun y => a * f (ω, y)) (κ ω) := i1.const_mul a
    have j2 : Integrable (fun y => b * g (ω, y)) (κ ω) := i2.const_mul b
    have j3 : Integrable (fun y => c * h (ω, y)) (κ ω) := i3.const_mul c
    have j12 : Integrable (fun y => a * f (ω, y) + b * g (ω, y)) (κ ω) := j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  simp_rw [hinner]
  have k1 : Integrable (fun ω => a * ∫ y, f (ω, y) ∂(κ ω)) μ := (kint κ μ hf).const_mul a
  have k2 : Integrable (fun ω => b * ∫ y, g (ω, y) ∂(κ ω)) μ := (kint κ μ hg).const_mul b
  have k3 : Integrable (fun ω => c * ∫ y, h (ω, y) ∂(κ ω)) μ := (kint κ μ hh).const_mul c
  have k12 : Integrable (fun ω => a * ∫ y, f (ω, y) ∂(κ ω) + b * ∫ y, g (ω, y) ∂(κ ω)) μ :=
    k1.add k2
  rw [integral_add k12 k3, integral_add k1 k2, integral_const_mul, integral_const_mul,
    integral_const_mul]

private theorem prod_sq_le {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Finite T] [MeasurableSingletonClass T]
    (κ : Kernel Ω T) [IsMarkovKernel κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P1 P2 : Ω × T → ℝ} (hP1 : BM P1) (hP2 : BM P2) {R : ℝ}
    (h1 : ∫ ω, ∫ y, |P1 (ω, y)| ^ 4 ∂(κ ω) ∂μ ≤ R)
    (h2 : ∫ ω, ∫ y, |P2 (ω, y)| ^ 4 ∂(κ ω) ∂μ ≤ R) :
    ∫ ω, ∫ y, (P1 (ω, y) * P2 (ω, y)) ^ 2 ∂(κ ω) ∂μ ≤ R := by
  have hpt : ∀ q, (P1 q * P2 q) ^ 2 ≤ (1 / 2) * |P1 q| ^ 4 + (1 / 2) * |P2 q| ^ 4 := fun q => by
    have e : (P1 q * P2 q) ^ 2 = |P1 q| ^ 2 * |P2 q| ^ 2 := by
      rw [← sq_abs (P1 q * P2 q), abs_mul, mul_pow]
    rw [e]
    nlinarith [sq_nonneg (|P1 q| ^ 2 - |P2 q| ^ 2)]
  have hA : BM (fun q => |P1 q| ^ 4) := bm_pow (bm_abs' hP1) 4
  have hB : BM (fun q => |P2 q| ^ 4) := bm_pow (bm_abs' hP2) 4
  have hC : BM (fun q : Ω × T => (1 / 2) * |P1 q| ^ 4 + (1 / 2) * |P2 q| ^ 4) :=
    bm_add (bm_mul (bm_const _) hA) (bm_mul (bm_const _) hB)
  have hmono := dI_mono κ μ (bm_pow (bm_mul hP1 hP2) 2) hC hpt
  have hlin := dI_lin2 κ μ (1 / 2) (1 / 2) hA hB
  beta_reduce at hmono hlin
  linarith [hmono, hlin, h1, h2]

private theorem core_upper (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {l : ℕ}
    (K : Weight D l) [IsMarkovKernel K] (τ : Fin l → Level) (slot : Fin l) (p : Level)
    (G : JointTest l D.N) {W : ℝ} (hW : 0 < W) {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ y, |G (lifted y)| ≤ c * wordF D W τ y) :
    |integrated K (fun ω y => G (lifted y) * proj D (τ slot) p false ω y *
        proj D (τ slot) p true ω y)| ≤
      c * Real.sqrt (∫ ω, ∫ y, wordF D W τ y ^ 2 ∂(K ω) ∂Path.law D) *
        Real.sqrt (∫ ω, ∫ y, (proj D (τ slot) p false ω y * proj D (τ slot) p true ω y) ^ 2
          ∂(K ω) ∂Path.law D) := by
  have hFb : ∀ ω y, |G (lifted y) * proj D (τ slot) p false ω y * proj D (τ slot) p true ω y| ≤
      c * (wordF D W τ y * (|proj D (τ slot) p false ω y| * |proj D (τ slot) p true ω y|)) := by
    intro ω y
    rw [abs_mul, abs_mul]
    calc |G (lifted y)| * |proj D (τ slot) p false ω y| * |proj D (τ slot) p true ω y|
        ≤ (c * wordF D W τ y) * |proj D (τ slot) p false ω y| * |proj D (τ slot) p true ω y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hG y) (abs_nonneg _)) (abs_nonneg _)
      _ = c * (wordF D W τ y * (|proj D (τ slot) p false ω y| * |proj D (τ slot) p true ω y|)) := by
        ring
  exact mixed_cs K (Path.law D)
    (F := fun q => G (lifted q.2) * proj D (τ slot) p false q.1 q.2 * proj D (τ slot) p true q.1 q.2)
    (P1 := fun q => proj D (τ slot) p false q.1 q.2)
    (P2 := fun q => proj D (τ slot) p true q.1 q.2)
    (W0 := wordF D W τ) (c := c) (CW := (1 + 2 / W) ^ l) hc
    (proj_BM D hN hρ l (τ slot) p false) (proj_BM D hN hρ l (τ slot) p true)
    (measurable_of_finite _) (pow_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_two hW.le)) l)
    (fun y => wordF_le D hW τ y) (fun y => wordF_nonneg D hW τ y) hFb

private theorem core_young (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {l : ℕ}
    (K : Weight D l) [IsMarkovKernel K] (τ : Fin l → Level) (slot j : Fin l) (p : Level)
    (G : JointTest l D.N) {S A0 r Rj3 Rs2 Rs3 : ℝ} (hS : 0 ≤ S) (hA0 : 0 ≤ A0) (hr : 0 ≤ r)
    (hG : ∀ y, S * |G (lifted y)| ≤ A0 * (|Y D τ j y| + r))
    (hj3 : ∫ ω, ∫ y, |Y D τ j y| ^ 3 ∂(K ω) ∂Path.law D ≤ Rj3)
    (hs3a : ∫ ω, ∫ y, |proj D (τ slot) p false ω y| ^ 3 ∂(K ω) ∂Path.law D ≤ Rs3)
    (hs3b : ∫ ω, ∫ y, |proj D (τ slot) p true ω y| ^ 3 ∂(K ω) ∂Path.law D ≤ Rs3)
    (hs2a : ∫ ω, ∫ y, |proj D (τ slot) p false ω y| ^ 2 ∂(K ω) ∂Path.law D ≤ Rs2)
    (hs2b : ∫ ω, ∫ y, |proj D (τ slot) p true ω y| ^ 2 ∂(K ω) ∂Path.law D ≤ Rs2)
    (hly : r * Rs2 ≤ (Rj3 + 2 * Rs3) / 3) :
    S * |integrated K (fun ω y => G (lifted y) * proj D (τ slot) p false ω y *
        proj D (τ slot) p true ω y)| ≤ A0 * (2 * ((Rj3 + 2 * Rs3) / 3)) := by
  show S * |∫ ω, ∫ y, G (lifted y) * proj D (τ slot) p false ω y *
    proj D (τ slot) p true ω y ∂(K ω) ∂Path.law D| ≤ _
  have hP1 := proj_BM D hN hρ l (τ slot) p false
  have hP2 := proj_BM D hN hρ l (τ slot) p true
  have hYb : BM (fun q : Path.Point D × Record D l => Y D τ j q.2) :=
    bm_snd (measurable_of_finite _) (by norm_num)
      fun y => abs_overlap_sub_le D (τ j) (y.1 (j, false)) (y.1 (j, true))
  have hYa : BM (fun q : Path.Point D × Record D l => |Y D τ j q.2|) := bm_abs' hYb

  have hPP : BM (fun q : Path.Point D × Record D l =>
      |proj D (τ slot) p false q.1 q.2| * |proj D (τ slot) p true q.1 q.2|) :=
    bm_mul (bm_abs' hP1) (bm_abs' hP2)

  have hscal : ∫ ω, ∫ y, S * (G (lifted y) * proj D (τ slot) p false ω y *
      proj D (τ slot) p true ω y) ∂(K ω) ∂Path.law D =
      S * ∫ ω, ∫ y, G (lifted y) * proj D (τ slot) p false ω y *
        proj D (τ slot) p true ω y ∂(K ω) ∂Path.law D :=
    dI_const_mul K (Path.law D) S (fun q => G (lifted q.2) * proj D (τ slot) p false q.1 q.2 *
      proj D (τ slot) p true q.1 q.2)

  have hG' : BM (fun q : Path.Point D × Record D l =>
      A0 * ((|Y D τ j q.2| + r) * (|proj D (τ slot) p false q.1 q.2| *
        |proj D (τ slot) p true q.1 q.2|))) :=
    bm_mul (bm_const A0) (bm_mul (bm_add hYa (bm_const r)) hPP)
  have hpt : ∀ q : Path.Point D × Record D l,
      |S * (G (lifted q.2) * proj D (τ slot) p false q.1 q.2 * proj D (τ slot) p true q.1 q.2)| ≤
        A0 * ((|Y D τ j q.2| + r) * (|proj D (τ slot) p false q.1 q.2| *
          |proj D (τ slot) p true q.1 q.2|)) := by
    intro q
    have h1 := mul_le_mul_of_nonneg_right (hG q.2)
      (mul_nonneg (abs_nonneg (proj D (τ slot) p false q.1 q.2))
        (abs_nonneg (proj D (τ slot) p true q.1 q.2)))
    calc |S * (G (lifted q.2) * proj D (τ slot) p false q.1 q.2 * proj D (τ slot) p true q.1 q.2)|
        = (S * |G (lifted q.2)|) * (|proj D (τ slot) p false q.1 q.2| *
            |proj D (τ slot) p true q.1 q.2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hS]; ring
      _ ≤ (A0 * (|Y D τ j q.2| + r)) * (|proj D (τ slot) p false q.1 q.2| *
            |proj D (τ slot) p true q.1 q.2|) := h1
      _ = _ := by ring
  have hdom := dI_abs K (Path.law D) hG' hpt
  beta_reduce at hdom

  have hT1 : BM (fun q : Path.Point D × Record D l =>
      |Y D τ j q.2| * (|proj D (τ slot) p false q.1 q.2| * |proj D (τ slot) p true q.1 q.2|)) :=
    bm_mul hYa hPP
  have hT2 := hPP
  have hsplit := dI_lin2 K (Path.law D) A0 (A0 * r) hT1 hT2
  beta_reduce at hsplit
  have hGeq : ∫ ω, ∫ y, A0 * ((|Y D τ j y| + r) * (|proj D (τ slot) p false ω y| *
      |proj D (τ slot) p true ω y|)) ∂(K ω) ∂Path.law D =
      ∫ ω, ∫ y, (A0 * (|Y D τ j y| * (|proj D (τ slot) p false ω y| *
        |proj D (τ slot) p true ω y|)) + (A0 * r) * (|proj D (τ slot) p false ω y| *
        |proj D (τ slot) p true ω y|)) ∂(K ω) ∂Path.law D := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    ring
  rw [hGeq, hsplit] at hdom

  have hcub : ∫ ω, ∫ y, |Y D τ j y| * (|proj D (τ slot) p false ω y| *
      |proj D (τ slot) p true ω y|) ∂(K ω) ∂Path.law D ≤ (Rj3 + 2 * Rs3) / 3 := by
    have hY3 : BM (fun q : Path.Point D × Record D l => |Y D τ j q.2| ^ 3) := bm_pow hYa 3
    have hP13 : BM (fun q : Path.Point D × Record D l => |proj D (τ slot) p false q.1 q.2| ^ 3) :=
      bm_pow (bm_abs' hP1) 3
    have hP23 : BM (fun q : Path.Point D × Record D l => |proj D (τ slot) p true q.1 q.2| ^ 3) :=
      bm_pow (bm_abs' hP2) 3
    have hpt3 : ∀ q : Path.Point D × Record D l,
        |Y D τ j q.2| * (|proj D (τ slot) p false q.1 q.2| * |proj D (τ slot) p true q.1 q.2|) ≤
          (1 / 3) * |Y D τ j q.2| ^ 3 + (1 / 3) * |proj D (τ slot) p false q.1 q.2| ^ 3 +
            (1 / 3) * |proj D (τ slot) p true q.1 q.2| ^ 3 := by
      intro q
      have h := amgm3_cube (abs_nonneg (Y D τ j q.2))
        (abs_nonneg (proj D (τ slot) p false q.1 q.2))
        (abs_nonneg (proj D (τ slot) p true q.1 q.2))
      have e : |Y D τ j q.2| * (|proj D (τ slot) p false q.1 q.2| *
          |proj D (τ slot) p true q.1 q.2|) = |Y D τ j q.2| *
          |proj D (τ slot) p false q.1 q.2| * |proj D (τ slot) p true q.1 q.2| := by ring
      rw [e]
      linarith
    have hH := dI_mono K (Path.law D) (bm_mul hYa hPP)
      (bm_add (bm_add (bm_mul (bm_const _) hY3) (bm_mul (bm_const _) hP13))
        (bm_mul (bm_const _) hP23)) hpt3
    have hlin := dI_lin3 K (Path.law D) (1 / 3) (1 / 3) (1 / 3)
      (f := fun q : Path.Point D × Record D l => |Y D τ j q.2| ^ 3)
      (g := fun q : Path.Point D × Record D l => |proj D (τ slot) p false q.1 q.2| ^ 3)
      (h := fun q : Path.Point D × Record D l => |proj D (τ slot) p true q.1 q.2| ^ 3)
      hY3 hP13 hP23
    beta_reduce at hH hlin
    linarith

  have hquad : ∫ ω, ∫ y, |proj D (τ slot) p false ω y| * |proj D (τ slot) p true ω y|
      ∂(K ω) ∂Path.law D ≤ Rs2 := by
    have hP12 : BM (fun q : Path.Point D × Record D l => |proj D (τ slot) p false q.1 q.2| ^ 2) :=
      bm_pow (bm_abs' hP1) 2
    have hP22 : BM (fun q : Path.Point D × Record D l => |proj D (τ slot) p true q.1 q.2| ^ 2) :=
      bm_pow (bm_abs' hP2) 2
    have hpt2 : ∀ q : Path.Point D × Record D l,
        |proj D (τ slot) p false q.1 q.2| * |proj D (τ slot) p true q.1 q.2| ≤
          (1 / 2) * |proj D (τ slot) p false q.1 q.2| ^ 2 +
            (1 / 2) * |proj D (τ slot) p true q.1 q.2| ^ 2 := by
      intro q
      nlinarith [sq_nonneg (|proj D (τ slot) p false q.1 q.2| -
        |proj D (τ slot) p true q.1 q.2|)]
    have hH := dI_mono K (Path.law D) hPP
      (bm_add (bm_mul (bm_const _) hP12) (bm_mul (bm_const _) hP22)) hpt2
    have hlin := dI_lin2 K (Path.law D) (1 / 2) (1 / 2)
      (f := fun q : Path.Point D × Record D l => |proj D (τ slot) p false q.1 q.2| ^ 2)
      (g := fun q : Path.Point D × Record D l => |proj D (τ slot) p true q.1 q.2| ^ 2)
      hP12 hP22
    beta_reduce at hH hlin
    linarith

  rw [hscal, abs_mul, abs_of_nonneg hS] at hdom
  have e1 := mul_le_mul_of_nonneg_left hcub hA0
  have e2 := mul_le_mul_of_nonneg_left hquad (mul_nonneg hA0 hr)
  have e3 := mul_le_mul_of_nonneg_left hly hA0
  nlinarith [e1, e2, e3, hdom]

private theorem replica_nonneg (D : Trial) (a : Level) (w : ℝ) (k : ℕ) :
    0 ≤ replicaMoment D a w k :=
  integral_nonneg fun z => by positivity

private theorem fin_le_of_val {n : ℕ} (i x : Fin n) (hx : x.val = n - 1) : i ≤ x := by
  rw [Fin.le_iff_val_le_val, hx]
  have := i.isLt
  omega

public theorem TwigRawScale : SKSharp.Twig.RawScaleStatement := by
  intro f a k
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((momentConstant f.top f.C * ((4:ℕ):ℝ) ^ 7) ^ 4) (by norm_num : (1:ℝ) < 2)
  refine ⟨a + k + N + 1, ?_⟩
  intro b Z _ s hT hS hP hR hW
  have hD2 : 2 ≤ b.D.N := by
    have h := b.hN
    have h' := b.hr
    show 2 ≤ (atProfile b.O b.μ).N
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hr0 : 0 < b.r := radius_pos (by omega)
  have hA0 : 0 < b.A := (by norm_num : (0:ℝ) < 16).trans_le b.geometry.1
  have hb0 : 0 < b.W := by
    show 0 < UpperFlank.width b.r b.A
    unfold UpperFlank.width
    exact mul_pos hr0 (Real.rpow_pos_of_pos hA0 _)
  obtain ⟨-, -, -, -, -, hτ, hae⟩ := hR
  have hT' : ∀ᵐ q ∂b.η, ∀ k' : ℕ, 2 ≤ k' → k' ≤ 20 * (b.d + 2) →
      replicaMoment b.D q b.W k' ≤ (momentConstant f.top f.C * (k' : ℝ) ^ 7) ^ k' := hT
  have hTr : ∀ᵐ z ∂s.χ, replicaMoment b.D (s.τ z s.e.slot) b.W 4 ≤
      (momentConstant f.top f.C * ((4:ℕ):ℝ) ^ 7) ^ 4 :=
    ae_of_map_le s.χ b.η (hτ s.e.slot).1 (hτ s.e.slot).2
      (Q := fun q => replicaMoment b.D q b.W 4 ≤ (momentConstant f.top f.C * ((4:ℕ):ℝ) ^ 7) ^ 4)
      (hT'.mono fun q hq => hq 4 (by norm_num) (by omega))
  have hmono : ∀ᵐ z ∂s.χ, Monotone (s.τ z) := by
    filter_upwards [s.span] with z hz
    exact hz.1
  have hpt : ∀ᵐ z ∂s.χ, s.t z < s.p z := by
    filter_upwards [hae] with z hz
    exact hz.2.2.1
  have hWz : ∀ᵐ z ∂s.χ, ∀ K, PastLaw b.D s.e (s.τ z) K →
      integrated K (fun _ y => Word b (s.τ z) y ^ 2) ≤ rate k s.m := hW
  have htest := s.test
  unfold RawScale
  filter_upwards [hmono, hpt, hWz, hTr, htest] with z hmz hpz hWzz hTz htz
  intro U hU
  dsimp only
  have hleast : ∀ i, s.τ z i ≤ s.τ z s.last := fun i => hmz (fin_le_of_val i s.last rfl)
  have hpl : ∀ i, s.τ z i ≤ s.p z := fun i => (hleast i).trans hpz.le
  have hslot : s.τ z s.e.slot ≤ s.p z := hpl _
  obtain ⟨K, -, hKst⟩ := hS s.l s.e (s.τ z) hmz U hU
  have hK : PastLaw b.D s.e (s.τ z) K := hKst.1
  have : IsMarkovKernel K := hK.1
  obtain ⟨hIg, hbd, hm0⟩ := htz
  have hraw := hKst.2 (s.G z) hIg (s.p z) hpl
  rw [hraw]
  have hPr := hP s.l s.e (s.τ z) K hK
  have hPrY : ∀ i, ∀ k' : ℕ, 1 ≤ k' →
      integrated K (fun _ y => |Y b.D (s.τ z) i y| ^ k') = replicaMoment b.D (s.τ z i) 1 k' :=
    fun i k' hk => (hPr k' hk).1 i
  have hPrP : ∀ p, s.τ z s.e.slot ≤ p → ∀ j' : Bool, ∀ k' : ℕ, 1 ≤ k' →
      integrated K (fun ω y => |proj b.D (s.τ z s.e.slot) p j' ω y| ^ k') ≤
        replicaMoment b.D (s.τ z s.e.slot) 1 k' :=
    fun p hp j' k' hk => (hPr k' hk).2 p hp j'
  have hGb : ∀ y : Record b.D s.l,
      |s.G z (lifted y)| ≤ (2:ℝ) ^ (a * (s.m + 1) ^ 2) * wordF b.D b.W (s.τ z) y :=
    fun y => hbd (lifted y)
  constructor
  · intro hm0'
    obtain ⟨j0, hj0⟩ := hm0 hm0'
    have hG0 : ∀ y : Record b.D s.l, s.S * |s.G z (lifted y)| ≤
        (2:ℝ) ^ a * s.Θ * (|Y b.D (s.τ z) j0 y| + replicaMoment b.D (s.τ z j0) 1 1) :=
      fun y => hj0 (lifted y)
    have hly : replicaMoment b.D (s.τ z j0) 1 1 * replicaMoment b.D (s.τ z s.e.slot) 1 2 ≤
        (replicaMoment b.D (s.τ z j0) 1 3 + 2 * replicaMoment b.D (s.τ z s.e.slot) 1 3) / 3 :=
      amgm2_prod (replica_nonneg _ _ _ _) (replica_nonneg _ _ _ _) (replica_nonneg _ _ _ _)
        (replica_lyap b.D (s.τ z j0)).1 (replica_lyap b.D (s.τ z s.e.slot)).2
    have hcy := core_young b.D hD2 hρ K (s.τ z) s.e.slot j0 (s.p z) (s.G z) s.posS.le
      (mul_nonneg (by positivity) s.posΘ.le) (replica_nonneg _ _ _ _) hG0
      (hPrY j0 3 (by norm_num)).le (hPrP (s.p z) hslot false 3 (by norm_num))
      (hPrP (s.p z) hslot true 3 (by norm_num)) (hPrP (s.p z) hslot false 2 (by norm_num))
      (hPrP (s.p z) hslot true 2 (by norm_num)) hly
    have hc1 : replicaMoment b.D (s.τ z j0) 1 3 ≤ cubes s z :=
      Finset.single_le_sum (f := fun i => replicaMoment b.D (s.τ z i) 1 3)
        (fun i _ => replica_nonneg _ _ _ _) (Finset.mem_univ j0)
    have hc2 : replicaMoment b.D (s.τ z s.e.slot) 1 3 ≤ cubes s z :=
      Finset.single_le_sum (f := fun i => replicaMoment b.D (s.τ z i) 1 3)
        (fun i _ => replica_nonneg _ _ _ _) (Finset.mem_univ _)
    have hM3 : (replicaMoment b.D (s.τ z j0) 1 3 + 2 * replicaMoment b.D (s.τ z s.e.slot) 1 3) / 3
        ≤ cubes s z := by linarith
    have hrate : rate (a + k + N + 1) s.m = (2:ℝ) ^ (a + k + N + 1) := by
      rw [hm0']; unfold rate; norm_num
    rw [hrate]
    have hpow : (2:ℝ) ^ a * 2 ≤ (2:ℝ) ^ (a + k + N + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hTh : 0 ≤ s.Θ * cubes s z :=
      mul_nonneg s.posΘ.le (Finset.sum_nonneg fun i _ => replica_nonneg _ _ _ _)
    refine hcy.trans ?_
    have step1 : (2:ℝ) ^ a * s.Θ * (2 * ((replicaMoment b.D (s.τ z j0) 1 3 +
        2 * replicaMoment b.D (s.τ z s.e.slot) 1 3) / 3)) ≤
        (2:ℝ) ^ a * s.Θ * (2 * cubes s z) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) s.posΘ.le)
    calc (2:ℝ) ^ a * s.Θ * (2 * ((replicaMoment b.D (s.τ z j0) 1 3 +
          2 * replicaMoment b.D (s.τ z s.e.slot) 1 3) / 3))
        ≤ (2:ℝ) ^ a * s.Θ * (2 * cubes s z) := step1
      _ = ((2:ℝ) ^ a * 2) * (s.Θ * cubes s z) := by ring
      _ ≤ (2:ℝ) ^ (a + k + N + 1) * (s.Θ * cubes s z) := mul_le_mul_of_nonneg_right hpow hTh
      _ = (2:ℝ) ^ (a + k + N + 1) * s.Θ * cubes s z := by ring
  · have hBnd := core_upper b.D hD2 hρ K (s.τ z) s.e.slot (s.p z) (s.G z) hb0
      (by positivity) hGb
    have hP1 := proj_BM b.D hD2 hρ s.l (s.τ z s.e.slot) (s.p z) false
    have hP2 := proj_BM b.D hD2 hρ s.l (s.τ z s.e.slot) (s.p z) true
    have hA : ∫ ω, ∫ y, wordF b.D b.W (s.τ z) y ^ 2 ∂(K ω) ∂Path.law b.D ≤
        (2:ℝ) ^ (k * (s.m + 1) ^ 2) := hWzz K hK
    have hV : ∫ ω, ∫ y, (proj b.D (s.τ z s.e.slot) (s.p z) false ω y *
        proj b.D (s.τ z s.e.slot) (s.p z) true ω y) ^ 2 ∂(K ω) ∂Path.law b.D ≤
        b.W ^ 4 * (2:ℝ) ^ N := by
      have h4 := prod_sq_le K (Path.law b.D) hP1 hP2
        (R := replicaMoment b.D (s.τ z s.e.slot) 1 4)
        (hPrP (s.p z) hslot false 4 (by norm_num)) (hPrP (s.p z) hslot true 4 (by norm_num))
      rw [replica_scale b.D (s.τ z s.e.slot) hb0] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left (hTz.trans hN.le) (by positivity))
    have hsA : Real.sqrt (∫ ω, ∫ y, wordF b.D b.W (s.τ z) y ^ 2 ∂(K ω) ∂Path.law b.D) ≤
        (2:ℝ) ^ (k * (s.m + 1) ^ 2) := by
      apply sqrt_le_of_sq (by positivity)
      refine hA.trans ?_
      have h1 : (1:ℝ) ≤ (2:ℝ) ^ (k * (s.m + 1) ^ 2) := one_le_pow₀ (by norm_num)
      nlinarith
    have hsB : Real.sqrt (∫ ω, ∫ y, (proj b.D (s.τ z s.e.slot) (s.p z) false ω y *
        proj b.D (s.τ z s.e.slot) (s.p z) true ω y) ^ 2 ∂(K ω) ∂Path.law b.D) ≤
        b.W ^ 2 * (2:ℝ) ^ N := by
      apply sqrt_le_of_sq (by positivity)
      refine hV.trans ?_
      have h2 : (1:ℝ) ≤ (2:ℝ) ^ N := one_le_pow₀ (by norm_num)
      have h3 : (2:ℝ) ^ N ≤ ((2:ℝ) ^ N) ^ 2 := by nlinarith
      calc b.W ^ 4 * (2:ℝ) ^ N ≤ b.W ^ 4 * ((2:ℝ) ^ N) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (b.W ^ 2 * (2:ℝ) ^ N) ^ 2 := by ring
    have hc0 : (0:ℝ) ≤ (2:ℝ) ^ (a * (s.m + 1) ^ 2) := by positivity
    have hchain := mul_le_mul (mul_le_mul_of_nonneg_left hsA hc0) hsB (Real.sqrt_nonneg _)
      (by positivity)
    have hexp : (2:ℝ) ^ (a * (s.m + 1) ^ 2) * (2:ℝ) ^ (k * (s.m + 1) ^ 2) * (2:ℝ) ^ N ≤
        (2:ℝ) ^ ((a + k + N + 1) * (s.m + 1) ^ 2) := by
      have hM1 : 1 ≤ (s.m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith [Nat.mul_le_mul_left N hM1]
    calc _ ≤ _ := hBnd
      _ ≤ _ := hchain
      _ = ((2:ℝ) ^ (a * (s.m + 1) ^ 2) * (2:ℝ) ^ (k * (s.m + 1) ^ 2) * (2:ℝ) ^ N) * b.W ^ 2 := by
        ring
      _ ≤ (2:ℝ) ^ ((a + k + N + 1) * (s.m + 1) ^ 2) * b.W ^ 2 :=
        mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      _ = rate (a + k + N + 1) s.m * b.W ^ 2 := rfl

end SKSharp.Short.Proofs
