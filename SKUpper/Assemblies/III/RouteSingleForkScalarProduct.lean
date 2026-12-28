module
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.Marked.SubdivisionObservedRecords
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Analysis.BoundedVariation

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy FiniteCascadeGenealogy

def productFour (z : Fin 4 → ℝ) : ℝ := z 0 * z 1 * z 2 * z 3

private def linearFour (a d : Fin 4 → ℝ) : ℝ :=
  d 0 * (a 1 * a 2 * a 3) + d 1 * (a 0 * a 2 * a 3) +
  d 2 * (a 0 * a 1 * a 3) + d 3 * (a 0 * a 1 * a 2)

private theorem abs_mul_unit {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u * v| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul hu hv (abs_nonneg v) zero_le_one

private theorem abs_pair_mul_le (u v t : ℝ) (ht : |t| ≤ 1) :
    |u * v * t| ≤ (u ^ 2 + v ^ 2) / 2 := by
  calc
    |u * v * t| = |u| * |v| * |t| := by simp only [abs_mul]
    _ ≤ |u| * |v| * 1 := mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (u ^ 2 + v ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]

private theorem productFour_remainder_le (a b : Fin 4 → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hb : ∀ i, |b i| ≤ 1) :
    let d := fun i => b i - a i
    |productFour b - productFour a - linearFour a d| ≤
      (3 / 2 : ℝ) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2) := by
  let d := fun i => b i - a i
  let t₁ := d 1 * d 0 * (a 2 * a 3)
  let t₂ := d 2 * d 0 * (b 1 * a 3)
  let t₃ := d 2 * d 1 * (a 0 * a 3)
  let t₄ := d 3 * d 0 * (b 1 * b 2)
  let t₅ := d 3 * d 1 * (a 0 * b 2)
  let t₆ := d 3 * d 2 * (a 0 * a 1)
  have hd : productFour b - productFour a - linearFour a d = t₁ + t₂ + t₃ + t₄ + t₅ + t₆ := by
    dsimp [productFour, linearFour, t₁, t₂, t₃, t₄, t₅, t₆, d]
    ring
  change |productFour b - productFour a - linearFour a d| ≤
    (3 / 2 : ℝ) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2)
  rw [hd]
  have h₁ : |t₁| ≤ (d 1 ^ 2 + d 0 ^ 2) / 2 := abs_pair_mul_le _ _ _ (abs_mul_unit (ha 2) (ha 3))
  have h₂ : |t₂| ≤ (d 2 ^ 2 + d 0 ^ 2) / 2 := abs_pair_mul_le _ _ _ (abs_mul_unit (hb 1) (ha 3))
  have h₃ : |t₃| ≤ (d 2 ^ 2 + d 1 ^ 2) / 2 := abs_pair_mul_le _ _ _ (abs_mul_unit (ha 0) (ha 3))
  have h₄ : |t₄| ≤ (d 3 ^ 2 + d 0 ^ 2) / 2 := abs_pair_mul_le _ _ _ (abs_mul_unit (hb 1) (hb 2))
  have h₅ : |t₅| ≤ (d 3 ^ 2 + d 1 ^ 2) / 2 := abs_pair_mul_le _ _ _ (abs_mul_unit (ha 0) (hb 2))
  have h₆ : |t₆| ≤ (d 3 ^ 2 + d 2 ^ 2) / 2 := abs_pair_mul_le _ _ _ (abs_mul_unit (ha 0) (ha 1))
  linarith only [abs_add_le t₁ t₂, abs_add_le (t₁ + t₂) t₃, abs_add_le (t₁ + t₂ + t₃) t₄,
    abs_add_le (t₁ + t₂ + t₃ + t₄) t₅, abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅) t₆,
    h₁, h₂, h₃, h₄, h₅, h₆]

private theorem integrable_of_unit_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {f : Y → ℝ} {c : ℝ} (hf : Measurable f) (hc : ∀ y, |f y| ≤ c) :
    Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hc y)

private theorem integral_add_four {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f₀ f₁ f₂ f₃ : Y → ℝ} (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ y, f₀ y + f₁ y + f₂ y + f₃ y ∂μ) =
      (∫ y, f₀ y ∂μ) + (∫ y, f₁ y ∂μ) + (∫ y, f₂ y ∂μ) + (∫ y, f₃ y ∂μ) := by
  have h₀₁₂ := integral_add (h₀.add h₁) h₂
  have h₀₁₂₃ := integral_add ((h₀.add h₁).add h₂) h₃
  simp only [Pi.add_apply] at h₀₁₂ h₀₁₂₃
  rw [h₀₁₂₃, h₀₁₂, integral_add h₀ h₁]

private theorem productFour_kernel_increment {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (g : Fin 4 → Y → ℝ)
    (hg : ∀ i, Measurable (g i)) (hunit : ∀ i y, |g i y| ≤ 1) :
    let a := fun i => ∫ y, g i y ∂μ
    |(∫ y, g 0 y * g 1 y * g 2 y * g 3 y ∂μ) - a 0 * a 1 * a 2 * a 3| ≤
      (3 / 2 : ℝ) * ((∫ y, g 0 y ^ 2 ∂μ) - a 0 ^ 2 + ((∫ y, g 1 y ^ 2 ∂μ) - a 1 ^ 2) +
        ((∫ y, g 2 y ^ 2 ∂μ) - a 2 ^ 2) + ((∫ y, g 3 y ^ 2 ∂μ) - a 3 ^ 2)) := by
  let a := fun i => ∫ y, g i y ∂μ
  let d := fun i y => g i y - a i
  let p := fun y => productFour (fun i => g i y)
  let l := fun y => linearFour a (fun i => d i y)
  let e := fun y => d 0 y ^ 2 + d 1 y ^ 2 + d 2 y ^ 2 + d 3 y ^ 2
  have ig (i : Fin 4) : Integrable (g i) μ := integrable_of_unit_bound (hg i) (hunit i)
  have ha (i : Fin 4) : |a i| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono (ig i).abs (integrable_const (1 : ℝ)) (hunit i)
  have hzero (i : Fin 4) : (∫ y, d i y ∂μ) = 0 := by
    change (∫ y, g i y - a i ∂μ) = 0
    rw [integral_sub (ig i) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have idiff (i : Fin 4) : Integrable (d i) μ := (ig i).sub (integrable_const _)
  have ip : Integrable p μ :=
    integrable_of_unit_bound ((((hg 0).mul (hg 1)).mul (hg 2)).mul (hg 3)) fun y =>
      abs_mul_unit (abs_mul_unit (abs_mul_unit (hunit 0 y) (hunit 1 y)) (hunit 2 y)) (hunit 3 y)
  have il : Integrable l μ := ((((idiff 0).mul_const _).add ((idiff 1).mul_const _)).add
    ((idiff 2).mul_const _)).add ((idiff 3).mul_const _)
  have hlin : (∫ y, l y ∂μ) = 0 := by
    have h (i : Fin 4) (c : ℝ) : Integrable (fun y => d i y * c) μ := (idiff i).mul_const c
    dsimp only [l, linearFour]
    rw [integral_add_four (h 0 (a 1 * a 2 * a 3)) (h 1 (a 0 * a 2 * a 3))
      (h 2 (a 0 * a 1 * a 3)) (h 3 (a 0 * a 1 * a 2))]
    simp only [integral_mul_const, hzero, zero_mul, add_zero]
  have isq (i : Fin 4) : Integrable (fun y => g i y ^ 2) μ :=
    integrable_of_unit_bound ((hg i).pow_const 2) fun y => by
      simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hunit i y) 2
  have jsq (i : Fin 4) : Integrable (fun y => d i y ^ 2) μ :=
    integrable_of_unit_bound (((hg i).sub measurable_const).pow_const 2) fun y => by
      rw [abs_pow]
      calc
        |d i y| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by
          calc
            |d i y| ≤ |g i y| + |a i| := by
              simpa only [d, sub_eq_add_neg, abs_neg] using abs_add_le (g i y) (-a i)
            _ ≤ 2 := by linarith only [hunit i y, ha i]) 2
        _ = 4 := by norm_num
  have hs (i : Fin 4) : (∫ y, d i y ^ 2 ∂μ) = (∫ y, g i y ^ 2 ∂μ) - a i ^ 2 := by
    have hfun : (fun y => d i y ^ 2) = fun y => g i y ^ 2 - (2 * a i) * g i y + a i ^ 2 := by
      funext y
      dsimp [d]
      ring
    have hsum := integral_add ((isq i).sub ((ig i).const_mul (2 * a i))) (integrable_const (a i ^ 2))
    simp only [Pi.sub_apply] at hsum
    rw [hfun, hsum, integral_sub (isq i) ((ig i).const_mul (2 * a i)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change _ - 2 * a i * a i + a i ^ 2 = _ - a i ^ 2
    ring
  have hrem : (∫ y, p y - productFour a - l y ∂μ) = (∫ y, p y ∂μ) - productFour a := by
    have hsub := integral_sub (ip.sub (integrable_const (productFour a))) il
    simp only [Pi.sub_apply] at hsub
    rw [hsub, integral_sub ip (integrable_const _), hlin,
      sub_zero, integral_const, probReal_univ, one_smul]
  have ie : Integrable e μ := (((jsq 0).add (jsq 1)).add (jsq 2)).add (jsq 3)
  have hE : (∫ y, e y ∂μ) =
      (∫ y, g 0 y ^ 2 ∂μ) - a 0 ^ 2 + ((∫ y, g 1 y ^ 2 ∂μ) - a 1 ^ 2) +
      ((∫ y, g 2 y ^ 2 ∂μ) - a 2 ^ 2) + ((∫ y, g 3 y ^ 2 ∂μ) - a 3 ^ 2) := by
    unfold e
    rw [integral_add_four (jsq 0) (jsq 1) (jsq 2) (jsq 3)]
    simp only [hs]
  change |(∫ y, p y ∂μ) - productFour a| ≤ _
  rw [← hrem, ← hE, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (((ip.sub (integrable_const _)).sub il).abs) (ie.const_mul _)
    (fun y => productFour_remainder_le a (fun i => g i y) ha (fun i => hunit i y)))

private theorem measurable_productFour {X : Type*} [MeasurableSpace X]
    {f : Fin 4 → X → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => productFour (fun i => f i x)) :=
  (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)

private theorem abs_productFour_le_one (f : Fin 4 → ℝ) (hb : ∀ i, |f i| ≤ 1) :
    |productFour f| ≤ 1 :=
  abs_mul_unit (abs_mul_unit (abs_mul_unit (hb 0) (hb 1)) (hb 2)) (hb 3)

private theorem abs_integral_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (integrable_of_unit_bound (μ := μ) hf hb).abs (integrable_const (1 : ℝ)) hb

private theorem integral_measureComp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    {f : Y → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    (∫ y, f y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

def scalarProductMoment {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (side : S → ℝ) (f : Fin 4 → X → ℝ) : ℝ :=
  ∫ x, side x.1 * productFour (fun i => f i x.2) ∂μ

private def scalarSquareEnergy {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) (f : Fin 4 → X → ℝ) : ℝ :=
  (3 / 2 : ℝ) * ((∫ x, f 0 x.2 ^ 2 ∂μ) + (∫ x, f 1 x.2 ^ 2 ∂μ) +
    (∫ x, f 2 x.2 ^ 2 ∂μ) + ∫ x, f 3 x.2 ^ 2 ∂μ)

private theorem scalarSquareEnergy_bounds {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (f : Fin 4 → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i x, |f i x| ≤ 1) :
    0 ≤ scalarSquareEnergy μ f ∧ scalarSquareEnergy μ f ≤ 6 := by
  have nonneg (i : Fin 4) : 0 ≤ ∫ x, f i x.2 ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (f i x.2))
  have cap (i : Fin 4) : (∫ x, f i x.2 ^ 2 ∂μ) ≤ 1 := by
    have hsq (x : S × X) : |f i x.2 ^ 2| ≤ 1 := by
      simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bf i x.2) 2
    exact (le_abs_self _).trans (abs_integral_le_one (((hf i).comp measurable_snd).pow_const 2) hsq)
  unfold scalarSquareEnergy
  constructor
  · linarith only [nonneg 0, nonneg 1, nonneg 2, nonneg 3]
  · linarith only [cap 0, cap 1, cap 2, cap 3]

private theorem integral_retainingSide {S X Y : Type*} [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    (x : S × X) {f : S × Y → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂((Kernel.id : Kernel S S) ∥ₖ κ) x) = ∫ y, f (x.1,y) ∂κ x.2 := by
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod]
  exact integral_map ((measurable_const.prodMk measurable_id).aemeasurable) hf.aestronglyMeasurable

private theorem scalarProductMoment_increment {S X Y : Type*} [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure (S × X)) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] (side : S → ℝ) (hs : Measurable side)
    (bs : ∀ s, |side s| ≤ 1) (f : Fin 4 → X → ℝ) (g : Fin 4 → Y → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (bf : ∀ i x, |f i x| ≤ 1) (bg : ∀ i y, |g i y| ≤ 1)
    (hmean : ∀ i x, f i x = ∫ y, g i y ∂κ x) :
    let ν := ((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ μ
    |scalarProductMoment ν side g - scalarProductMoment μ side f| ≤
      scalarSquareEnergy ν g - scalarSquareEnergy μ f := by
  intro ν
  let p := fun x : S × X => side x.1 * productFour (fun i => f i x.2)
  let r := fun y : S × Y => side y.1 * productFour (fun i => g i y.2)
  have mp : Measurable p := (hs.comp measurable_fst).mul
    ((measurable_productFour hf).comp measurable_snd)
  have mr : Measurable r := (hs.comp measurable_fst).mul
    ((measurable_productFour hg).comp measurable_snd)
  have ip : Integrable p μ := integrable_of_unit_bound mp (fun x =>
    abs_mul_unit (bs x.1) (abs_productFour_le_one _ (fun i => bf i x.2)))
  have br (y : S × Y) : |r y| ≤ 1 :=
    abs_mul_unit (bs y.1) (abs_productFour_le_one _ (fun i => bg i y.2))
  have ir : Integrable r ν := integrable_of_unit_bound mr br
  let A := fun i (x : S × X) => ∫ y, g i y.2 ^ 2 ∂((Kernel.id : Kernel S S) ∥ₖ κ) x
  let B := fun i (x : S × X) => f i x.2 ^ 2
  have bgSq (i : Fin 4) (y : S × Y) : |g i y.2 ^ 2| ≤ 1 := by
    simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bg i y.2) 2
  have igSq (i : Fin 4) : Integrable (fun y : S × Y => g i y.2 ^ 2) ν :=
    integrable_of_unit_bound (((hg i).comp measurable_snd).pow_const 2) (bgSq i)
  have iA (i : Fin 4) : Integrable (A i) μ := by
    have h := igSq i
    change Integrable _ (((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ μ) at h
    rw [Measure.comp_eq_comp_const_apply] at h
    simpa only [Kernel.const_apply] using h.integral_comp
  have iB (i : Fin 4) : Integrable (B i) μ :=
    integrable_of_unit_bound (c := 1) (((hf i).comp measurable_snd).pow_const 2) (fun x => by
      simpa only [B, abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bf i x.2) 2)
  have iR : Integrable (fun x => ∫ y, r y ∂((Kernel.id : Kernel S S) ∥ₖ κ) x) μ := by
    change Integrable _ (((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ μ) at ir
    rw [Measure.comp_eq_comp_const_apply] at ir
    simpa only [Kernel.const_apply] using ir.integral_comp
  have hA (i : Fin 4) (x : S × X) : A i x = ∫ y, g i y ^ 2 ∂κ x.2 :=
    integral_retainingSide κ x (((hg i).comp measurable_snd).pow_const 2)
  have hincrement (x : S × X) : |(∫ y, r y ∂((Kernel.id : Kernel S S) ∥ₖ κ) x) - p x| ≤
      (3 / 2 : ℝ) * (A 0 x - B 0 x + (A 1 x - B 1 x) + (A 2 x - B 2 x) + (A 3 x - B 3 x)) := by
    have h := productFour_kernel_increment (κ x.2) g hg bg
    dsimp only at h
    simp_rw [← hmean] at h
    rw [integral_retainingSide κ x mr]
    change |(∫ y, side x.1 * productFour (fun i => g i y) ∂κ x.2) - _| ≤ _
    rw [integral_const_mul, show p x = side x.1 * productFour (fun i => f i x.2) from rfl,
      ← mul_sub, abs_mul]
    simp only [hA, B]
    calc
      _ ≤ 1 * |(∫ y, productFour (fun i => g i y) ∂κ x.2) - productFour (fun i => f i x.2)| :=
        mul_le_mul_of_nonneg_right (bs x.1) (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul, productFour] using h
  change |(∫ y, r y ∂ν) - ∫ x, p x ∂μ| ≤ _
  rw [integral_measureComp μ ((Kernel.id : Kernel S S) ∥ₖ κ) ir, ← integral_sub iR ip]
  have iE := (((((iA 0).sub (iB 0)).add ((iA 1).sub (iB 1))).add
      ((iA 2).sub (iB 2))).add ((iA 3).sub (iB 3))).const_mul (3 / 2)
  refine abs_integral_le_integral_abs.trans ((integral_mono (iR.sub ip).abs iE hincrement).trans ?_)
  rw [integral_const_mul]
  have hsum := integral_add_four ((iA 0).sub (iB 0)) ((iA 1).sub (iB 1))
    ((iA 2).sub (iB 2)) ((iA 3).sub (iB 3))
  simp only [Pi.sub_apply] at hsum
  change (3 / 2 : ℝ) * (∫ x, A 0 x - B 0 x + (A 1 x - B 1 x) + (A 2 x - B 2 x) +
      (A 3 x - B 3 x) ∂μ) ≤ _
  rw [hsum, integral_sub (iA 0) (iB 0), integral_sub (iA 1) (iB 1),
    integral_sub (iA 2) (iB 2), integral_sub (iA 3) (iB 3)]
  unfold scalarSquareEnergy
  have hEnergy (i : Fin 4) : (∫ x, A i x ∂μ) = ∫ y, g i y.2 ^ 2 ∂ν :=
    (integral_measureComp μ ((Kernel.id : Kernel S S) ∥ₖ κ) (igSq i)).symm
  simp only [hEnergy, B]
  ring_nf
  exact le_rfl

theorem scalarProductMoment_variation {I S X : Type*} [LinearOrder I] [MeasurableSpace S]
    [MeasurableSpace X] (cell : Set I) (μ : I → Measure (S × X))
    (prob : ∀ q ∈ cell, IsProbabilityMeasure (μ q)) (side : S → ℝ) (hs : Measurable side)
    (bs : ∀ s, |side s| ≤ 1) (f : I → Fin 4 → X → ℝ)
    (hf : ∀ q ∈ cell, ∀ i, Measurable (f q i)) (bf : ∀ q ∈ cell, ∀ i x, |f q i x| ≤ 1)
    (transport : ∀ a ∈ cell, ∀ b ∈ cell, a ≤ b → ∃ κ : Kernel X X,
      IsMarkovKernel κ ∧ μ b = ((Kernel.id : Kernel S S) ∥ₖ κ) ∘ₘ μ a ∧
        ∀ i x, f a i x = ∫ y, f b i y ∂κ x) :
    (∀ q ∈ cell, |scalarProductMoment (μ q) side (f q)| ≤ 1) ∧
      eVariationOn (fun q => scalarProductMoment (μ q) side (f q)) cell ≤ 6 := by
  constructor
  · intro q hq
    let := prob q hq
    exact abs_integral_le_one ((hs.comp measurable_fst).mul
      ((measurable_productFour (hf q hq)).comp measurable_snd)) (fun x =>
      abs_mul_unit (bs x.1) (abs_productFour_le_one _ (fun i => bf q hq i x.2)))
  · unfold eVariationOn
    apply iSup_le
    rintro ⟨n, ⟨u, hu, hus⟩⟩
    let e := fun i => scalarSquareEnergy (μ (u i)) (f (u i))
    have inc (i) : |scalarProductMoment (μ (u (i+1))) side (f (u (i+1))) -
        scalarProductMoment (μ (u i)) side (f (u i))| ≤ e (i+1) - e i := by
      let := prob (u i) (hus i)
      obtain ⟨κ, hκ, law, mean⟩ := transport (u i) (hus i) (u (i+1)) (hus (i+1)) (hu (Nat.le_succ i))
      let := hκ
      dsimp only [e]
      rw [law]
      exact scalarProductMoment_increment (μ (u i)) κ side hs bs (f (u i)) (f (u (i+1)))
        (hf (u i) (hus i)) (hf (u (i+1)) (hus (i+1))) (bf (u i) (hus i)) (bf (u (i+1)) (hus (i+1))) mean
    have hnonneg (i) : 0 ≤ e (i+1) - e i := (abs_nonneg _).trans (inc i)
    calc
      _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (e (i+1) - e i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (inc i)
      _ = ENNReal.ofReal (e n - e 0) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i), Finset.sum_range_sub]
      _ ≤ 6 := by
        let := prob (u 0) (hus 0)
        let := prob (u n) (hus n)
        have hlo := (scalarSquareEnergy_bounds (μ (u 0)) (f (u 0)) (hf _ (hus 0)) (bf _ (hus 0))).1
        have hhi := (scalarSquareEnergy_bounds (μ (u n)) (f (u n)) (hf _ (hus n)) (bf _ (hus n))).2
        have h : e n - e 0 ≤ 6 := sub_le_iff_le_add.mpr (hhi.trans (le_add_of_nonneg_right hlo))
        simpa using ENNReal.ofReal_le_ofReal h

private theorem rowEndpoint_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b : Level} (hab : a ≤ b) : IsMarkovKernel (Marked.rowFieldEndpointV3 R a b) := by
  refine ⟨fun x => ?_⟩
  rw [Marked.rowFieldEndpointV3_apply R hR a b hab]
  have : IsProbabilityMeasure (freshEdge R x.1 a b x.2) :=
    (Marked.normalizedRowLawsV3.1 _ R hR).2.2.2.2.1 x.1 a b x.2 hab
  unfold edgeEndpoint
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const.prodMk measurable_id).aemeasurable).2
    ((Measure.isProbabilityMeasure_map_iff ((measurable_edgeField_fixed R a b).comp
      (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance)

def scalarAdvance (D : Trial) (a b : Level) : Kernel (RowEntrance 1) (RowEntrance 1) :=
  Marked.rowFieldEndpointV3 (responseScalarRow D) (varianceMap D a) (varianceMap D b)

def scalarSideEntrance {S : Type*} [MeasurableSpace S] (D : Trial) (start q : Level)
    (μ : Measure (S × RowEntrance 1)) : Measure (S × RowEntrance 1) :=
  ((Kernel.id : Kernel S S) ∥ₖ scalarAdvance D start q) ∘ₘ μ

def scalarChildMean {Y : Type*} [MeasurableSpace Y] (D : Trial) (q z : Level)
    (tail : Kernel (RowEntrance 1) Y) (test : Y → ℝ) (x : RowEntrance 1) : ℝ :=
  ∫ y, test y ∂(tail ∘ₖ scalarAdvance D q z) x

theorem scalarSideEntrance_childMean_transport {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (clock : Monotone (varianceMap D))
    {start a b z : Level} (hstart : start ≤ a) (hab : a ≤ b) (hbz : b ≤ z)
    (μ : Measure (S × RowEntrance 1)) (tail : Kernel (RowEntrance 1) Y) [IsMarkovKernel tail]
    (test : Y → ℝ) (ht : Measurable test) (bt : ∀ y, |test y| ≤ 1) :
    let K := scalarAdvance D a b
    IsMarkovKernel K ∧
      scalarSideEntrance D start b μ = ((Kernel.id : Kernel S S) ∥ₖ K) ∘ₘ scalarSideEntrance D start a μ ∧
      ∀ x, scalarChildMean D a z tail test x = ∫ y, scalarChildMean D b z tail test y ∂K x := by
  intro K
  let _ : IsMarkovKernel K := rowEndpoint_markov _ hR (clock hab)
  let _ : IsMarkovKernel (scalarAdvance D start a) := rowEndpoint_markov _ hR (clock hstart)
  let _ : IsMarkovKernel (scalarAdvance D b z) := rowEndpoint_markov _ hR (clock hbz)
  let _ : IsMarkovKernel (scalarAdvance D a z) := rowEndpoint_markov _ hR (clock (hab.trans hbz))
  refine ⟨inferInstance, ?_, ?_⟩
  · unfold scalarSideEntrance
    rw [Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.id_comp]
    dsimp only [K, scalarAdvance]
    rw [Marked.rowFieldEndpointV3_comp _ hR _ _ _ (clock hstart) (clock hab)]
  · intro x
    unfold scalarChildMean
    have comp : (tail ∘ₖ scalarAdvance D b z) ∘ₖ K = tail ∘ₖ scalarAdvance D a z := by
      rw [Kernel.comp_assoc]
      dsimp only [K, scalarAdvance]
      rw [Marked.rowFieldEndpointV3_comp _ hR _ _ _ (clock hab) (clock hbz)]
    have it := integrable_of_unit_bound (μ := (tail ∘ₖ scalarAdvance D a z) x) ht bt
    rw [← comp] at it ⊢
    exact Kernel.integral_comp it

theorem nativeScalarProductMoment_variation {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (clock : Monotone (varianceMap D))
    (cell : Set Level) (start : Level) (roots : Fin 4 → Level)
    (μ : Measure (S × RowEntrance 1)) [IsProbabilityMeasure μ]
    (side : S → ℝ) (hs : Measurable side) (bs : ∀ s, |side s| ≤ 1)
    (tails : Fin 4 → Kernel (RowEntrance 1) Y) (markov : ∀ i, IsMarkovKernel (tails i))
    (tests : Fin 4 → Y → ℝ) (ht : ∀ i, Measurable (tests i)) (bt : ∀ i y, |tests i y| ≤ 1)
    (hstart : ∀ q ∈ cell, start ≤ q) (hroots : ∀ q ∈ cell, ∀ i, q ≤ roots i) :
    let value := fun q => scalarProductMoment (scalarSideEntrance D start q μ) side
      (fun i => scalarChildMean D q (roots i) (tails i) (tests i))
    (∀ q ∈ cell, |value q| ≤ 1) ∧ eVariationOn value cell ≤ 6 := by
  refine scalarProductMoment_variation cell _ ?_ side hs bs _ ?_ ?_ ?_
  · intro q hq
    let _ : IsMarkovKernel (scalarAdvance D start q) := rowEndpoint_markov _ hR (clock (hstart q hq))
    unfold scalarSideEntrance
    infer_instance
  · intro q hq i
    let := markov i
    let _ : IsMarkovKernel (scalarAdvance D q (roots i)) := rowEndpoint_markov _ hR (clock (hroots q hq i))
    exact (ht i).stronglyMeasurable.integral_kernel.measurable
  · intro q hq i x
    let := markov i
    let _ : IsMarkovKernel (scalarAdvance D q (roots i)) := rowEndpoint_markov _ hR (clock (hroots q hq i))
    exact abs_integral_le_one (ht i) (bt i)
  · intro a ha b hb hab
    refine ⟨scalarAdvance D a b, rowEndpoint_markov _ hR (clock hab), ?_, ?_⟩
    · let := markov 0
      exact (scalarSideEntrance_childMean_transport D hR clock (hstart a ha) hab (hroots b hb 0)
        μ (tails 0) (tests 0) (ht 0) (bt 0)).2.1
    · intro i x
      let := markov i
      exact (scalarSideEntrance_childMean_transport D hR clock (hstart a ha) hab (hroots b hb i)
        μ (tails i) (tests i) (ht i) (bt i)).2.2 x

abbrev distinctBranchTree := RouteSingleForkPhysicalState.strictTree

abbrev distinctBranchLevels := RouteSingleForkPhysicalState.strictSchedule

def distinctBranchLabels : Fin 4 ≃ SpinAddress distinctBranchTree :=
  (Equiv.swap (1 : Fin 4) 2).trans RouteSingleForkPhysicalState.strictLabels

def distinctBranchOriginal (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂) : OriginalTree 4 :=
  { RouteSingleForkPhysicalState.strictOriginal q z₁ z₂ hq hz with labels := distinctBranchLabels }

abbrev nativeSameMeetSpinPair {m : ℕ} := @Marked.thermalPairFromV3 m

private theorem nativeSameMeetSpinPair_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (z : Level) : IsMarkovKernel (nativeSameMeetSpinPair R z) := by
  let := Marked.rowTerminalFromV3_markov R hR z
  unfold nativeSameMeetSpinPair Marked.thermalPairFromV3
  infer_instance

private theorem rowSpinKernel_advance_fixed {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d) :
    rowSpinKernel R q (rowScheduleKernel R q) (.advance T) =
      rowSpinKernel R q (rowScheduleKernel R q) T ∘ₖ Marked.rowFieldEndpointV3 R (q (d + 1)) (q d) := by
  rw [rowSpinKernel_advance R q _ (Subdivision.rowScheduleKernel_markov_admissible R hR q hq)]
  rfl

def rootEntranceLaw {m : ℕ} (R : CascadeRow m) : Measure (RowEntrance m) :=
  (rowRoot R).map (fun g => (g, (0 : Fin m → ℝ)))

private theorem rootEntranceLaw_probability {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    IsProbabilityMeasure (rootEntranceLaw R) := by
  let := (Marked.normalizedRowLawsV3.1 m R hR).1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).2 inferInstance

private theorem rawLaw_map_spins {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d) :
    (rawLaw R q T).map (fun z => spins T z.2) =
      rowSpinKernel R q (rowScheduleKernel R q) T ∘ₘ rootEntranceLaw R := by
  let := (Marked.normalizedRowLawsV3.1 m R hR).1
  let edge := rowScheduleKernel R q
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR q hq
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR q
  let := rowRecordKernel_markov R q edge he T
  let _ : IsMarkovKernel (rowRootRecordKernel R q edge T) := Kernel.IsMarkovKernel.comap _ _
  have hm := measurable_spins (E := VectorBrownianSample m) (S := Configuration m) T
  rw [rawLaw_eq_compProd R q edge he ha, ← Function.comp_def (f := spins T) (g := Prod.snd),
    ← Measure.map_map hm measurable_snd]
  change ((rowRoot R ⊗ₘ rowRootRecordKernel R q edge T).snd).map (spins T) = _
  rw [Measure.snd_compProd, Measure.map_comp _ _ hm]
  let κ := rowSpinKernel R q edge T
  let η := (rowRootRecordKernel R q edge T).map (spins T)
  change (rowRoot R).bind η = (rootEntranceLaw R).bind κ
  ext s hs
  rw [Measure.bind_apply hs η.aemeasurable, Measure.bind_apply hs κ.aemeasurable, rootEntranceLaw,
    lintegral_map (κ.measurable_coe hs)
      (show Measurable (fun g : Couplings m => (g, (0 : Fin m → ℝ))) from measurable_id.prodMk measurable_const)]
  apply lintegral_congr
  intro g
  dsimp only [η, κ]
  rw [Kernel.map_apply _ hm, rowRootRecordKernel, Kernel.comap_apply,
    rowSpinKernel, Kernel.map_apply _ hm]

theorem distinctBranch_nativeSpinLaw {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {q z₁ z₂ : Level} (hq : q ≤ z₁) (hz : z₁ ≤ z₂) :
    (rawLaw R (distinctBranchLevels q z₁ z₂) distinctBranchTree).map
        (fun z => spins distinctBranchTree z.2) =
      ((nativeSameMeetSpinPair R z₁ ∘ₖ Marked.rowFieldEndpointV3 R q z₁) ×ₖ
        (nativeSameMeetSpinPair R z₂ ∘ₖ Marked.rowFieldEndpointV3 R q z₂)) ∘ₘ
        (Marked.rowFieldEndpointV3 R 0 q ∘ₘ rootEntranceLaw R) := by
  let levels := distinctBranchLevels q z₁ z₂
  have hlevels := RouteSingleForkPhysicalState.strictSchedule_antitone hq hz
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR levels hlevels
  rw [rawLaw_map_spins R hR levels hlevels]
  simp only [distinctBranchTree, RouteSingleForkPhysicalState.strictTree, RouteSingleForkPhysicalState.firstArm,
    RouteSingleForkPhysicalState.secondArm, rowSpinKernel_advance_fixed R hR levels hlevels,
    rowSpinKernel_fork R levels _ he, rowSpinKernel_leaf]
  let E := Marked.rowFieldEndpointV3 R
  let G := rowGibbsKernel R
  change (((((G ∘ₖ E z₂ 1 ∘ₖ E z₁ z₂) ×ₖ (G ∘ₖ E z₂ 1 ∘ₖ E z₁ z₂)) ∘ₖ E q z₁) ×ₖ
    (((G ∘ₖ E z₂ 1) ×ₖ (G ∘ₖ E z₂ 1)) ∘ₖ E z₁ z₂ ∘ₖ E q z₁)) ∘ₖ E 0 q) ∘ₘ rootEntranceLaw R = _
  rw [Kernel.comp_assoc G, Marked.rowFieldEndpointV3_comp R hR _ _ _ hz z₂.property.2,
    Kernel.comp_assoc ((G ∘ₖ E z₂ 1) ×ₖ (G ∘ₖ E z₂ 1)),
    Marked.rowFieldEndpointV3_comp R hR _ _ _ hq hz, Measure.comp_assoc]
  rfl

def distinctBranchPairs : Fin 3 → Fin 4 × Fin 4
  | 0 => (0,1)
  | 1 => (0,2)
  | _ => (1,3)

structure DistinctBranchReadout {H : HistoryTree 2} (X : ConnectedSummand H)
    (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂) where
  labels : Fin X.arity ≃ Fin 4
  pairs : ∀ b, ((labels (X.pair 0 1 b).1), labels (X.pair 0 1 b).2) = distinctBranchPairs b
  meets : ∀ i j, meetLevel X.history.original.level (X.history.original.labels i)
      (X.history.original.labels j) =
    meetLevel (distinctBranchLevels q z₁ z₂) (distinctBranchLabels (labels i))
      (distinctBranchLabels (labels j))

abbrev ScalarPair := Configuration 1 × Configuration 1

def scalarSign (s : Configuration 1) : ℝ := Paper.spinSign (s 0)

def branchSignTest (B : Finset (Fin 3)) (fresh : Fin 3) (s : ScalarPair) : ℝ :=
  (if 0 ∈ B then scalarSign s.1 else 1) *
    (if fresh ∈ B then scalarSign s.1 * scalarSign s.2 else 1)

private theorem branchSignTest_abs (B : Finset (Fin 3)) (i : Fin 3) (s : ScalarPair) :
    |branchSignTest B i s| ≤ 1 := by
  by_cases h0 : 0 ∈ B <;> by_cases hi : i ∈ B <;>
    simp [branchSignTest, scalarSign, abs_mul, Paper.abs_spinSign, h0, hi]

def distinctBranchScalarMoment (D : Trial) (z₁ z₂ : Level) (B : Finset (Fin 3)) (q : Level) : ℝ :=
  let R := responseScalarRow D
  let left := scalarChildMean D q z₁ (nativeSameMeetSpinPair R (varianceMap D z₁)) (branchSignTest B 1)
  let right := scalarChildMean D q z₂ (nativeSameMeetSpinPair R (varianceMap D z₂)) (branchSignTest B 2)
  ∫ x, left x * right x ∂(scalarAdvance D 0 q ∘ₘ rootEntranceLaw R)

private theorem normalized_pairMoment_integral (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0)
    {q z₁ z₂ : Level} (hq : q ≤ z₁) (hz : z₁ ≤ z₂) (B : Finset (Fin 3)) :
    (∫ p : ScalarPair × ScalarPair, branchSignTest B 1 p.1 * branchSignTest B 2 p.2
      ∂(rawLaw (responseScalarRow D) (distinctBranchLevels (varianceMap D q) (varianceMap D z₁)
        (varianceMap D z₂)) distinctBranchTree).map (fun w => spins distinctBranchTree w.2)) =
      distinctBranchScalarMoment D z₁ z₂ B q := by
  let _ : IsMarkovKernel (scalarAdvance D q z₁) := rowEndpoint_markov _ hR (clock hq)
  let _ : IsMarkovKernel (scalarAdvance D q z₂) := rowEndpoint_markov _ hR (clock (hq.trans hz))
  let _ : IsMarkovKernel (scalarAdvance D 0 q) := rowEndpoint_markov _ hR (clock q.property.1)
  let _ := rootEntranceLaw_probability _ hR
  let _ := nativeSameMeetSpinPair_markov _ hR (varianceMap D z₁)
  let _ := nativeSameMeetSpinPair_markov _ hR (varianceMap D z₂)
  rw [distinctBranch_nativeSpinLaw _ hR (clock hq) (clock hz), distinctBranchScalarMoment]
  change (∫ p : ScalarPair × ScalarPair, branchSignTest B 1 p.1 * branchSignTest B 2 p.2 ∂
    (((nativeSameMeetSpinPair (responseScalarRow D) (varianceMap D z₁) ∘ₖ scalarAdvance D q z₁) ×ₖ
    (nativeSameMeetSpinPair (responseScalarRow D) (varianceMap D z₂) ∘ₖ scalarAdvance D q z₂)) ∘ₘ
      (Marked.rowFieldEndpointV3 (responseScalarRow D) 0 (varianceMap D q) ∘ₘ rootEntranceLaw (responseScalarRow D)))) = _
  have hinitial : Marked.rowFieldEndpointV3 (responseScalarRow D) 0 (varianceMap D q) =
      scalarAdvance D 0 q := by unfold scalarAdvance; rw [zero]
  rw [hinitial, integral_measureComp _ _ Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Kernel.prod_apply, integral_prod_mul]
  rfl

private def imageOriginal (D : Trial) {k : ℕ} (G : OriginalTree k)
    (clock : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1) :
    OriginalTree k :=
  { G with level := varianceMap D ∘ G.level
           schedule := ⟨clock.comp_antitone G.schedule.1,
             by rw [Function.comp_apply, G.schedule.2.1, one],
             by rw [Function.comp_apply, G.schedule.2.2, zero]⟩ }

private theorem read_relabelledSpinLaw (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {H : HistoryTree 2} (X : ConnectedSummand H) {q z₁ z₂ : Level} {hq : q ≤ z₁} {hz : z₁ ≤ z₂}
    (read : DistinctBranchReadout X q z₁ z₂ hq hz) :
    let G := X.history.original
    let K := distinctBranchOriginal (varianceMap D q) (varianceMap D z₁) (varianceMap D z₂) (clock hq) (clock hz)
    (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map
        (fun y i => spinAt (E := VectorBrownianSample 1) (G.labels i) y.2) =
      (rawLaw (responseScalarRow D) K.level K.tree).map
        (fun y i => spinAt (E := VectorBrownianSample 1) (K.labels (read.labels i)) y.2) := by
  intro G K
  let G' := imageOriginal D G clock zero one
  let K' : OriginalTree X.arity := ⟨K.depth, K.tree, K.level, K.schedule, read.labels.trans K.labels⟩
  apply Marked.rawSpinLaw_eq_of_sameMeetsV3 _ hR G' K'
  intro i j
  have hlevels : K.level = varianceMap D ∘ distinctBranchLevels q z₁ z₂ := by
    funext d
    rcases d with _ | _ | _ | _ | d
    · exact one.symm
    · rfl
    · rfl
    · rfl
    · exact zero.symm
  change meetLevel (varianceMap D ∘ G.level) (G.labels i) (G.labels j) =
    meetLevel K.level (distinctBranchLabels (read.labels i)) (distinctBranchLabels (read.labels j))
  rw [hlevels]
  exact congrArg (varianceMap D) (read.meets i j)

private theorem product_three_blocks (B : Finset (Fin 3)) (p : ScalarPair × ScalarPair) :
    (∏ b ∈ B, (fun i : Fin 4 => if i = 0 then scalarSign p.1.1 else if i = 1 then scalarSign p.2.1
        else if i = 2 then scalarSign p.1.2 else scalarSign p.2.2) (distinctBranchPairs b).1 *
      (fun i : Fin 4 => if i = 0 then scalarSign p.1.1 else if i = 1 then scalarSign p.2.1
        else if i = 2 then scalarSign p.1.2 else scalarSign p.2.2) (distinctBranchPairs b).2) =
      branchSignTest B 1 p.1 * branchSignTest B 2 p.2 := by
  let f := fun i : Fin 4 => if i = 0 then scalarSign p.1.1 else if i = 1 then scalarSign p.2.1
    else if i = 2 then scalarSign p.1.2 else scalarSign p.2.2
  let term := fun b => f (distinctBranchPairs b).1 * f (distinctBranchPairs b).2
  change ∏ b ∈ B, term b = _
  have e : (Finset.univ.filter fun b : Fin 3 => b ∈ B) = B := by ext b; simp
  rw [← e, Finset.prod_filter, Fin.prod_univ_three]
  rw [e]
  by_cases h0 : 0 ∈ B <;> by_cases h1 : 1 ∈ B <;> by_cases h2 : 2 ∈ B <;>
    simp [term, f, distinctBranchPairs, branchSignTest, h0, h1, h2] <;> ring

theorem scalarPairMoment_eq_distinctBranchScalarMoment (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {H : HistoryTree 2} (X : ConnectedSummand H) {q z₁ z₂ : Level} {hq : q ≤ z₁} {hz : z₁ ≤ z₂}
    (read : DistinctBranchReadout X q z₁ z₂ hq hz) (B : Finset (Fin 3)) :
    scalarPairMoment D X 0 1 B = distinctBranchScalarMoment D z₁ z₂ B q := by
  let G := X.history.original
  let K := distinctBranchOriginal (varianceMap D q) (varianceMap D z₁) (varianceMap D z₂) (clock hq) (clock hz)
  let get := fun (T : OriginalTree X.arity) (y : Marked.RawSample 1 T.tree) i =>
    spinAt (E := VectorBrownianSample 1) (T.labels i) y.2
  let getK := fun (y : Marked.RawSample 1 K.tree) i =>
    spinAt (E := VectorBrownianSample 1) (K.labels (read.labels i)) y.2
  have mg : Measurable (get G) := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have mk : Measurable getK := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin K.tree (K.labels (read.labels i))).comp measurable_snd
  let test := fun σ : Fin X.arity → Configuration 1 =>
    ∏ b ∈ B, scalarSign (σ (X.pair 0 1 b).1) * scalarSign (σ (X.pair 0 1 b).2)
  have ht : Measurable test := measurable_of_finite _
  change (∫ y, test (get G y) ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) = _
  rw [← integral_map mg.aemeasurable ht.aestronglyMeasurable,
    read_relabelledSpinLaw D hR clock zero one X read,
    integral_map mk.aemeasurable ht.aestronglyMeasurable,
    ← normalized_pairMoment_integral D hR clock zero hq hz B]
  let F := fun p : ScalarPair × ScalarPair => branchSignTest B 1 p.1 * branchSignTest B 2 p.2
  have mspins : Measurable (fun y : Marked.RawSample 1 distinctBranchTree => spins distinctBranchTree y.2) :=
    (measurable_spins distinctBranchTree).comp measurable_snd
  let P := rawLaw (responseScalarRow D) (distinctBranchLevels (varianceMap D q) (varianceMap D z₁)
    (varianceMap D z₂)) distinctBranchTree
  change (∫ y : Marked.RawSample 1 distinctBranchTree, test (getK y) ∂P) =
    ∫ p, F p ∂P.map (fun y => spins distinctBranchTree y.2)
  have hproj := integral_map (μ := P) mspins.aemeasurable (measurable_of_finite F).aestronglyMeasurable
  refine Eq.trans ?_ hproj.symm
  apply integral_congr_ae
  filter_upwards [] with y
  let p : ScalarPair × ScalarPair := spins distinctBranchTree y.2
  let lookup := fun i : Fin 4 => if i = 0 then scalarSign p.1.1 else if i = 1 then scalarSign p.2.1
    else if i = 2 then scalarSign p.1.2 else scalarSign p.2.2
  have hlookup (i : Fin X.arity) : scalarSign (getK y i) = lookup (read.labels i) := by
    have e (j : Fin 4) : scalarSign (spinAt (E := VectorBrownianSample 1) (K.labels j) y.2) = lookup j := by
      fin_cases j <;> rfl
    exact e (read.labels i)
  change (∏ b ∈ B, scalarSign (getK y (X.pair 0 1 b).1) * scalarSign (getK y (X.pair 0 1 b).2)) = F p
  simp_rw [hlookup]
  have pair₁ (b : Fin 3) : read.labels (X.pair 0 1 b).1 = (distinctBranchPairs b).1 :=
    congrArg Prod.fst (read.pairs b)
  have pair₂ (b : Fin 3) : read.labels (X.pair 0 1 b).2 = (distinctBranchPairs b).2 :=
    congrArg Prod.snd (read.pairs b)
  simp_rw [pair₁, pair₂]
  exact product_three_blocks B p

theorem distinctBranch_meetLevel (q z₁ z₂ : Level) (i j : Fin 4) :
    meetLevel (distinctBranchLevels q z₁ z₂) (distinctBranchLabels i) (distinctBranchLabels j) =
      if i = j then 1 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then z₁
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then z₂ else q := by
  fin_cases i <;> fin_cases j <;> rfl

def DistinctBranchReadout.of_roles {H : HistoryTree 2} (X : ConnectedSummand H)
    (q z₁ z₂ : Level) (hq : q ≤ z₁) (hz : z₁ ≤ z₂) (e : Fin 4 ≃ Fin X.arity)
    (hold₀ : e 0 = X.original 0) (hold₁ : e 2 = X.original 1)
    (hfirst : (e 0, e 1) = X.first) (hsecond : (e 2, e 3) = X.second)
    (hMeet : ∀ i j, pairMeet X.history.original (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q) :
    DistinctBranchReadout X q z₁ z₂ hq hz := by
  let f := e.symm.trans (Equiv.swap (1 : Fin 4) 2)
  have hf (i : Fin 4) : f (e i) = Equiv.swap (1 : Fin 4) 2 i := by
    simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro b
    fin_cases b
    · change (f (X.original 0), f (X.original 1)) = (0,1)
      rw [← hold₀, ← hold₁, hf, hf]
      rfl
    · change (f X.first.1, f X.first.2) = (0,2)
      rw [← hfirst]
      change (f (e 0), f (e 1)) = (0,2)
      rw [hf, hf]
      rfl
    · change (f X.second.1, f X.second.2) = (1,3)
      rw [← hsecond]
      change (f (e 2), f (e 3)) = (1,3)
      rw [hf, hf]
      rfl
  · intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have hlabels (b : Fin 4) : distinctBranchLabels (f (e b)) = RouteSingleForkPhysicalState.strictLabels b := by
      rw [hf]
      fin_cases b <;> rfl
    rw [hlabels, hlabels]
    change pairMeet X.history.original (e i, e j) =
      pairMeet (RouteSingleForkPhysicalState.strictOriginal q z₁ z₂ hq hz) (i, j)
    rw [hMeet, RouteSingleForkPhysicalState.strictOriginal_meets]

theorem distinctBranchScalarMoment_variation (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) {z₁ z₂ : Level} (hz : z₁ ≤ z₂) (B : Finset (Fin 3)) :
    (∀ q ∈ Ioo (0 : Level) z₁, |distinctBranchScalarMoment D z₁ z₂ B q| ≤ 1) ∧
      eVariationOn (distinctBranchScalarMoment D z₁ z₂ B) (Ioo (0 : Level) z₁) ≤ 6 := by
  let R := responseScalarRow D
  let _ := rootEntranceLaw_probability R hR
  let roots : Fin 4 → Level := ![z₁, z₂, z₁, z₁]
  let tails := fun i => nativeSameMeetSpinPair R (varianceMap D (roots i))
  let tests : Fin 4 → ScalarPair → ℝ := ![branchSignTest B 1, branchSignTest B 2, fun _ => 1, fun _ => 1]
  let μ : Measure (Unit × RowEntrance 1) := (Measure.dirac ()).prod (rootEntranceLaw R)
  let cell := Ioo (0 : Level) z₁
  have hroots (q : Level) (hq : q ∈ cell) (i : Fin 4) : q ≤ roots i := by
    fin_cases i
    · exact hq.2.le
    · exact hq.2.le.trans hz
    · exact hq.2.le
    · exact hq.2.le
  have htests (i : Fin 4) (p : ScalarPair) : |tests i p| ≤ 1 := by
    fin_cases i
    · exact branchSignTest_abs B 1 p
    · exact branchSignTest_abs B 2 p
    · exact abs_one.le
    · exact abs_one.le
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have result := nativeScalarProductMoment_variation D hR clock cell 0 roots μ
    (fun _ : Unit => 1) measurable_const (fun _ => abs_one.le) tails
    (fun i => nativeSameMeetSpinPair_markov R hR _) tests (fun _ => measurable_of_finite _) htests
    (fun q _ => q.property.1) hroots
  let value := fun q => scalarProductMoment (scalarSideEntrance D 0 q μ) (fun _ : Unit => 1)
    (fun i => scalarChildMean D q (roots i) (tails i) (tests i))
  have same : EqOn (distinctBranchScalarMoment D z₁ z₂ B) value cell := by
    intro q hq
    let _ : IsMarkovKernel (scalarAdvance D 0 q) := rowEndpoint_markov _ hR (clock q.property.1)
    let _ : IsMarkovKernel (scalarAdvance D q z₁) := rowEndpoint_markov _ hR (clock hq.2.le)
    let _ : IsMarkovKernel (nativeSameMeetSpinPair R (varianceMap D z₁)) :=
      nativeSameMeetSpinPair_markov R hR _
    have tail : scalarChildMean D q z₁ (nativeSameMeetSpinPair R (varianceMap D z₁))
        (fun _ => 1) = fun _ => 1 := by
      funext x
      simp [scalarChildMean]
    have side : scalarSideEntrance D 0 q μ =
        (Measure.dirac ()).prod (scalarAdvance D 0 q ∘ₘ rootEntranceLaw R) := by
      unfold scalarSideEntrance μ
      rw [Measure.prod_comp_right]
    change _ = ∫ x, 1 * productFour (fun i => scalarChildMean D q (roots i) (tails i) (tests i) x.2)
      ∂scalarSideEntrance D 0 q μ
    rw [side, Measure.dirac_prod]
    have hm : ∀ i, Measurable (scalarChildMean D q (roots i) (tails i) (tests i)) := by
      intro i
      let _ : IsMarkovKernel (tails i) := nativeSameMeetSpinPair_markov R hR _
      let _ : IsMarkovKernel (scalarAdvance D q (roots i)) := rowEndpoint_markov _ hR (clock (hroots q hq i))
      exact (measurable_of_finite (tests i)).stronglyMeasurable.integral_kernel.measurable
    have munit : Measurable (Prod.mk () : RowEntrance 1 → Unit × RowEntrance 1) :=
      measurable_const.prodMk measurable_id
    have mp : Measurable (fun x : Unit × RowEntrance 1 =>
        1 * productFour (fun i => scalarChildMean D q (roots i) (tails i) (tests i) x.2)) :=
      ((measurable_productFour hm).comp measurable_snd).const_mul 1
    rw [integral_map munit.aemeasurable mp.aestronglyMeasurable]
    simp only [productFour, one_mul]
    change _ = ∫ x, scalarChildMean D q z₁ _ (branchSignTest B 1) x *
      scalarChildMean D q z₂ _ (branchSignTest B 2) x *
      scalarChildMean D q z₁ (nativeSameMeetSpinPair R (varianceMap D z₁)) (fun _ => 1) x *
      scalarChildMean D q z₁ (nativeSameMeetSpinPair R (varianceMap D z₁)) (fun _ => 1) x ∂_
    simp only [tail, mul_one, distinctBranchScalarMoment]
    rfl
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [same hq]
    exact result.1 q hq
  · rw [eVariationOn.congr same]
    exact result.2

private theorem eVariationOn_add_bound {I : Type*} [LinearOrder I] (cell : Set I) (f g : I → ℝ) :
    eVariationOn (fun q => f q + g q) cell ≤ eVariationOn f cell + eVariationOn g cell := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  have h (i : ℕ) : edist (f (u (i+1)) + g (u (i+1))) (f (u i) + g (u i)) ≤
      edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i)) := by
    simp only [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show f (u (i+1)) + g (u (i+1)) - (f (u i) + g (u i)) =
      (f (u (i+1)) - f (u i)) + (g (u (i+1)) - g (u i)) by ring]
    exact abs_add_le _ _
  simp only
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (eVariationOn.sum_le (f := f) hu hus) (eVariationOn.sum_le (f := g) hu hus)

private theorem eVariationOn_neg_eq {I : Type*} [LinearOrder I] (cell : Set I) (f : I → ℝ) :
    eVariationOn (fun q => -f q) cell = eVariationOn f cell := by
  simp only [eVariationOn, edist_neg_neg]

private theorem eVariationOn_sub_bound {I : Type*} [LinearOrder I] (cell : Set I) (f g : I → ℝ) :
    eVariationOn (fun q => f q - g q) cell ≤ eVariationOn f cell + eVariationOn g cell := by
  simpa only [← sub_eq_add_neg, eVariationOn_neg_eq] using eVariationOn_add_bound cell f (fun q => -g q)

private theorem eVariationOn_mul_unit_bound {I : Type*} [LinearOrder I] (cell : Set I) {f g : I → ℝ}
    (bf : ∀ q ∈ cell, |f q| ≤ 1) (bg : ∀ q ∈ cell, |g q| ≤ 1) :
    eVariationOn (fun q => f q * g q) cell ≤ eVariationOn f cell + eVariationOn g cell := by
  have hb {f : I → ℝ} (bound : ∀ q ∈ cell, |f q| ≤ 1) (q : I) (hq : q ∈ cell) : ‖f q‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (bound q hq)
  simpa only [one_mul, add_comm] using eVariationOn_fun_mul_le (hb bf) (hb bg)

theorem scalarCumulant_variation_of_blocks {I : Type*} [LinearOrder I] (cell : Set I)
    (m : Finset (Fin 3) → I → ℝ) (bm : ∀ B q, q ∈ cell → |m B q| ≤ 1)
    (vm : ∀ B, eVariationOn (m B) cell ≤ 6) :
    let κ := fun q => m {0,1,2} q - m {0} q * m {1,2} q - m {1} q * m {0,2} q -
      m {2} q * m {0,1} q + 2 * m {0} q * m {1} q * m {2} q
    (∀ q ∈ cell, |κ q| ≤ 6) ∧ eVariationOn κ cell ≤ 78 := by
  intro κ
  let f := fun q => m {0,1,2} q
  let c₀ := fun q => m {0} q * m {1,2} q
  let c₁ := fun q => m {1} q * m {0,2} q
  let c₂ := fun q => m {2} q * m {0,1} q
  let t := fun q => m {0} q * m {1} q * m {2} q
  have cB {A B : Finset (Fin 3)} (q) (hq : q ∈ cell) : |m A q * m B q| ≤ 1 :=
    abs_mul_unit (bm A q hq) (bm B q hq)
  have tB (q) (hq : q ∈ cell) : |t q| ≤ 1 := abs_mul_unit (cB q hq) (bm _ q hq)
  have cV (A B : Finset (Fin 3)) : eVariationOn (fun q => m A q * m B q) cell ≤ 12 := by
    refine (eVariationOn_mul_unit_bound cell (bm A) (bm B)).trans ((add_le_add (vm A) (vm B)).trans ?_)
    norm_num
  have tV : eVariationOn t cell ≤ 18 := by
    refine (eVariationOn_mul_unit_bound cell cB (bm {2})).trans ((add_le_add (cV {0} {1}) (vm {2})).trans ?_)
    norm_num
  have stV : eVariationOn (fun q => (2 : ℝ) * t q) cell ≤ 36 := by
    have bT (q : I) (hq : q ∈ cell) : ‖t q‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (tB q hq)
    have h := eVariationOn_fun_mul_le (s := cell) (f := fun _ => (2 : ℝ)) (g := t)
      (C := 2) (fun _ _ => by norm_num [Real.enorm_eq_ofReal_abs]) bT
    refine h.trans ?_
    have hconst : eVariationOn (fun _ : I => (2 : ℝ)) cell = 0 := by simp [eVariationOn]
    simp only [hconst, mul_zero, add_zero]
    exact (mul_le_mul' (le_refl (2 : ℝ≥0∞)) tV).trans (by norm_num)
  have eq : κ = fun q => f q - c₀ q - c₁ q - c₂ q + 2 * t q := by
    funext q
    dsimp [κ, f, c₀, c₁, c₂, t]
    ring
  rw [eq]
  constructor
  · intro q hq
    have ht : |2 * t q| ≤ 2 := by simpa using mul_le_mul_of_nonneg_left (tB q hq) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [abs_add_le (f q - c₀ q - c₁ q - c₂ q) (2 * t q),
      abs_sub (f q - c₀ q - c₁ q) (c₂ q), abs_sub (f q - c₀ q) (c₁ q),
      abs_sub (f q) (c₀ q), bm {0,1,2} q hq,
      (show |c₀ q| ≤ 1 from cB q hq), (show |c₁ q| ≤ 1 from cB q hq),
      (show |c₂ q| ≤ 1 from cB q hq), ht]
  · have h₀ := eVariationOn_sub_bound cell f c₀
    have h₁ := eVariationOn_sub_bound cell (fun q => f q - c₀ q) c₁
    have h₂ := eVariationOn_sub_bound cell (fun q => f q - c₀ q - c₁ q) c₂
    have h₃ := eVariationOn_add_bound cell (fun q => f q - c₀ q - c₁ q - c₂ q) (fun q => 2 * t q)
    refine h₃.trans ?_
    grw [h₂, h₁, h₀, show eVariationOn f cell ≤ 6 from vm _,
      show eVariationOn c₀ cell ≤ 12 from cV _ _, show eVariationOn c₁ cell ≤ 12 from cV _ _,
      show eVariationOn c₂ cell ≤ 12 from cV _ _, stV]
    norm_num

def distinctBranchScalarCumulant (D : Trial) (z₁ z₂ q : Level) : ℝ :=
  let m := fun B => distinctBranchScalarMoment D z₁ z₂ B q
  m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} - m {2} * m {0,1} + 2 * m {0} * m {1} * m {2}

theorem scalarSourceCumulant_eq_distinctBranchScalarCumulant (D : Trial)
    (hR : AdmissibleRow (responseScalarRow D)) (clock : Monotone (varianceMap D))
    (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {H : HistoryTree 2} (X : ConnectedSummand H) {q z₁ z₂ : Level} {hq : q ≤ z₁} {hz : z₁ ≤ z₂}
    (read : DistinctBranchReadout X q z₁ z₂ hq hz) :
    scalarSourceCumulant D X 0 1 = distinctBranchScalarCumulant D z₁ z₂ q := by
  simp only [scalarSourceCumulant, distinctBranchScalarCumulant,
    scalarPairMoment_eq_distinctBranchScalarMoment D hR clock zero one X read]

theorem distinctBranchScalarCumulant_variation (D : Trial)
    (hR : AdmissibleRow (responseScalarRow D)) (clock : Monotone (varianceMap D))
    {z₁ z₂ : Level} (hz : z₁ ≤ z₂) :
    (∀ q ∈ Ioo (0 : Level) z₁, |distinctBranchScalarCumulant D z₁ z₂ q| ≤ 6) ∧
      eVariationOn (distinctBranchScalarCumulant D z₁ z₂) (Ioo (0 : Level) z₁) ≤ 78 := by
  exact scalarCumulant_variation_of_blocks _ (distinctBranchScalarMoment D z₁ z₂)
    (fun B => (distinctBranchScalarMoment_variation D hR clock hz B).1)
    (fun B => (distinctBranchScalarMoment_variation D hR clock hz B).2)

theorem scalarSourceCumulant_variation_of_distinctBranchReadout (D : Trial)
    (hR : AdmissibleRow (responseScalarRow D)) (clock : Monotone (varianceMap D))
    (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1) {z₁ z₂ : Level} (hz : z₁ ≤ z₂)
    (H : Level → HistoryTree 2) (X : (q : Level) → ConnectedSummand (H q))
    (read : ∀ q (hq : q ∈ Ioo (0 : Level) z₁), DistinctBranchReadout (X q) q z₁ z₂ hq.2.le hz) :
    (∀ q ∈ Ioo (0 : Level) z₁, |scalarSourceCumulant D (X q) 0 1| ≤ 6) ∧
      eVariationOn (fun q => scalarSourceCumulant D (X q) 0 1) (Ioo (0 : Level) z₁) ≤ 78 := by
  have same : EqOn (fun q => scalarSourceCumulant D (X q) 0 1)
      (distinctBranchScalarCumulant D z₁ z₂) (Ioo (0 : Level) z₁) := by
    intro q hq
    exact scalarSourceCumulant_eq_distinctBranchScalarCumulant D hR clock zero one (X q) (read q hq)
  have budget := distinctBranchScalarCumulant_variation D hR clock hz
  refine ⟨fun q hq => ?_, (eVariationOn.congr same).le.trans budget.2⟩
  change |(fun q => scalarSourceCumulant D (X q) 0 1) q| ≤ 6
  rw [same hq]
  exact budget.1 q hq

theorem strictOldFresh_scalarWeight_eq {D : Trial} (hR : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {q z₁ z₂ : Level} (hq : q ≤ z₁) (hz : z₁ ≤ z₂)
    (A : ConnectedAppends D 2) (i : Fin (A.base.vertices + 1)) (r : ℝ)
    (hL : legalChoice D A.base.skeleton (.inr (i,r)))
    (j : Fin ((A.first.oldFresh 0 (.inr (i,r))).after.vertices + 1)) (s : ℝ)
    (hRchoice : legalChoice D (A.first.oldFresh 0 (.inr (i,r))).after.skeleton (.inr (j,s))) :
    let u : A.FirstChoice := .oldFresh 0 (.inr (i,r))
    let U := u.apply A.first
    let v : A.SecondChoice u := .oldFresh (U.keep.spin 1) (.inr (j,s))
    let X := A.summand u v
    (∀ (e : Fin 4 ≃ Fin X.arity), e 0 = X.original 0 → e 2 = X.original 1 →
      (e 0,e 1) = X.first → (e 2,e 3) = X.second → ∀ a b,
      pairMeet X.history.original (e a,e b) =
        if a = b then 1 else if a < 2 ∧ b < 2 then z₁ else if 2 ≤ a ∧ 2 ≤ b then z₂ else q) →
    (u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton) * scalarSourceCumulant D X 0 1 =
      4 * distinctBranchScalarCumulant D z₁ z₂ q := by
  intro u U v X hMeet
  obtain ⟨weight, e, hold₀, hold₁, hfirst, hsecond⟩ :=
    RouteSingleForkPhysicalState.strictOldFresh_roles A i r hL j s hRchoice
  have read := DistinctBranchReadout.of_roles X q z₁ z₂ hq hz e hold₀ hold₁ hfirst hsecond
    (hMeet e hold₀ hold₁ hfirst hsecond)
  change u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton = _ at weight
  rw [weight, scalarSourceCumulant_eq_distinctBranchScalarCumulant D hR clock zero one X read]

end SKUpper.Route
