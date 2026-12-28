module
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.EMetricSpace.BoundedVariation

public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace SKUpper.Route

private theorem variation_le_of_increment {ι : Type*} [LinearOrder ι]
    (S : Set ι) (value energy : ι → ℝ) (B : ℝ)
    (inc : ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
      |value b - value a| ≤ energy b - energy a)
    (span : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → energy b - energy a ≤ B) :
    eVariationOn value S ≤ ENNReal.ofReal B := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  have hinc (i : ℕ) := inc (u i) (hus i) (u (i + 1)) (hus (i + 1)) (hu (Nat.le_succ i))
  have hnonneg (i : ℕ) : 0 ≤ energy (u (i + 1)) - energy (u i) :=
    (abs_nonneg _).trans (hinc i)
  calc
    (∑ i ∈ Finset.range n, edist (value (u (i + 1))) (value (u i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (energy (u (i + 1)) - energy (u i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hinc i)
    _ = ENNReal.ofReal (energy (u n) - energy (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)]
      rw [Finset.sum_range_sub (fun i => energy (u i))]
    _ ≤ ENNReal.ofReal B :=
      ENNReal.ofReal_le_ofReal (span (u 0) (hus 0) (u n) (hus n) (hu (Nat.zero_le n)))

theorem polarizedEnergy_variation {ι : Type*} [LinearOrder ι]
    (S : Set ι) (plus minus : ι → ℝ) (B : ℝ)
    (plusMono : MonotoneOn plus S) (minusMono : MonotoneOn minus S)
    (plusNonneg : ∀ x ∈ S, 0 ≤ plus x) (minusNonneg : ∀ x ∈ S, 0 ≤ minus x)
    (cap : ∀ x ∈ S, plus x + minus x ≤ 4 * B) :
    let value := fun x => (plus x - minus x) / 4
    (∀ x ∈ S, |value x| ≤ B) ∧ eVariationOn value S ≤ ENNReal.ofReal B := by
  dsimp only
  constructor
  · intro x hx
    rw [abs_le]
    constructor <;> linarith [plusNonneg x hx, minusNonneg x hx, cap x hx]
  · apply variation_le_of_increment S _ (fun x => (plus x + minus x) / 4) B
    · intro a ha b hb hab
      rw [abs_le]
      constructor <;> linarith [plusMono ha hb hab, minusMono ha hb hab]
    · intro a ha b hb _
      linarith [plusNonneg a ha, minusNonneg a ha, cap b hb]

private theorem integrable_of_abs_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)

private theorem abs_le_sqrt_mul_of_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y : ℝ, 0 ≤ x ^ 2 * a + 2 * x * y * c + y ^ 2 * b) :
    |c| ≤ Real.sqrt a * Real.sqrt b := by
  suffices hsq : c ^ 2 ≤ a * b by
    rw [← Real.sqrt_mul ha]
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  by_contra! hgt
  rcases ha.eq_or_lt with hzero | hpos
  · have hneg := mul_pos (show 0 < b + 2 by linarith) (show 0 < c ^ 2 by
      rw [← hzero, zero_mul] at hgt
      exact hgt)
    have he := h (-(b + 1)) c
    rw [← hzero] at he
    nlinarith only [he, hneg]
  · have hneg := mul_pos hpos (sub_pos.mpr hgt)
    nlinarith only [h c (-a), hneg]

theorem geometricEnergy_variation {ι : Type*} [LinearOrder ι]
    (S : Set ι) (value left right : ι → ℝ) (D₁ D₂ : ℝ)
    (nonneg : ∀ q ∈ S, ∀ x y : ℝ,
      0 ≤ x ^ 2 * left q + 2 * x * y * value q + y ^ 2 * right q)
    (increases : ∀ x y : ℝ, MonotoneOn
      (fun q => x ^ 2 * left q + 2 * x * y * value q + y ^ 2 * right q) S)
    (cap₁ : ∀ q ∈ S, left q ≤ D₁) (cap₂ : ∀ q ∈ S, right q ≤ D₂) :
    (∀ q ∈ S, |value q| ≤ Real.sqrt D₁ * Real.sqrt D₂) ∧
      eVariationOn value S ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
  have leftNonneg (q) (hq : q ∈ S) : 0 ≤ left q := by simpa using nonneg q hq 1 0
  have rightNonneg (q) (hq : q ∈ S) : 0 ≤ right q := by simpa using nonneg q hq 0 1
  have leftMono : MonotoneOn left S := by simpa using increases 1 0
  have rightMono : MonotoneOn right S := by simpa using increases 0 1
  have capMul {a b : ℝ} (ha : a ≤ D₁) (hb : b ≤ D₂) :
      Real.sqrt a * Real.sqrt b ≤ Real.sqrt D₁ * Real.sqrt D₂ :=
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨fun q hq => (abs_le_sqrt_mul_of_quadratic (leftNonneg q hq) (rightNonneg q hq)
    (nonneg q hq)).trans (capMul (cap₁ q hq) (cap₂ q hq)), ?_⟩
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  let L := fun i => left (u (i + 1)) - left (u i)
  let R := fun i => right (u (i + 1)) - right (u i)
  have hL (i : ℕ) : 0 ≤ L i := sub_nonneg.mpr (leftMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))
  have hR (i : ℕ) : 0 ≤ R i := sub_nonneg.mpr (rightMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))
  calc
    (∑ i ∈ Finset.range n, edist (value (u (i + 1))) (value (u i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.sqrt (L i) * Real.sqrt (R i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      apply abs_le_sqrt_mul_of_quadratic (hL i) (hR i)
      intro x y
      have hinc := increases x y (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
      dsimp [L, R] at *
      linarith only [hinc]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, Real.sqrt (L i) * Real.sqrt (R i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg (L i)) (Real.sqrt_nonneg (R i)))]
    _ ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
      apply ENNReal.ofReal_le_ofReal
      refine (Real.sum_sqrt_mul_sqrt_le (Finset.range n) hL hR).trans ?_
      apply capMul
      · dsimp only [L]
        rw [Finset.sum_range_sub (fun i => left (u i))]
        linarith only [cap₁ (u n) (hus n), leftNonneg (u 0) (hus 0)]
      · dsimp only [R]
        rw [Finset.sum_range_sub (fun i => right (u i))]
        linarith only [cap₂ (u n) (hus n), rightNonneg (u 0) (hus 0)]

theorem squareEnergy_le_of_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X → ℝ) (g : Y → ℝ) (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (hmean : ∀ᵐ x ∂μ, f x = ∫ y, g y ∂κ x) :
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ y, g y ^ 2 ∂(κ ∘ₘ μ) := by
  have hgSq (ν : Measure Y) [IsFiniteMeasure ν] :
      Integrable (fun y => g y ^ 2) ν :=
    integrable_of_abs_bound (hg.pow_const 2) fun y => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have hComp : Integrable (fun y => g y ^ 2) ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hgSq _
  have hIter : Integrable (fun x => ∫ y, g y ^ 2 ∂κ x) μ := by
    simpa only [Kernel.const_apply] using hComp.integral_comp
  calc
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, ∫ y, g y ^ 2 ∂κ x ∂μ := by
      apply integral_mono_ae hf hIter
      filter_upwards [hmean] with x hx
      rw [hx]
      exact (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even (2 : ℕ))).map_integral_le
        (continuous_id.pow 2).continuousOn isClosed_univ (.of_forall fun _ => mem_univ _)
        (integrable_of_abs_bound hg hB) (hgSq (κ x))
    _ = ∫ y, g y ^ 2 ∂(κ ∘ₘ μ) := by
      rw [Measure.comp_eq_comp_const_apply]
      simpa only [Kernel.const_apply] using (Kernel.integral_comp hComp).symm

end SKUpper.Route
