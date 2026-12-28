module
public import UShortCutBlocks
public import UShortSquareLedger

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem cut_tail_square {T Y : Type} [MeasurableSpace T] [MeasurableSpace Y]
    (χ : Measure T) (ν : Measure Y) [IsFiniteMeasure χ] [IsFiniteMeasure ν]
    {S : Set (T×Y)} (hS : MeasurableSet S) {a b B C : ℝ}
    (hC : 0 ≤ C)
    (hVert : ∀ᵐ z ∂χ, ν.real ((fun y => (z,y)) ⁻¹' S) ≤ a)
    (hHor : ∀ᵐ y ∂ν, χ.real ((fun z => (z,y)) ⁻¹' S) ≤ b)
    {f : T×Y → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hg₀ : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B) (hB : ∀ z, |f z| ≤ C*g z.2) :
    |∫ z in S, f z ∂χ.prod ν| ≤ C*Real.sqrt (a*χ.real univ)*Real.sqrt (b*(∫ y, g y^2 ∂ν)) := by
  let Q := χ.prod ν
  let μ := Q.restrict S
  let G : T×Y → ℝ := g ∘ Prod.snd
  let vSec (z : T) := (fun y : Y => (z,y)) ⁻¹' S
  let hSec (y : Y) := (fun z : T => (z,y)) ⁻¹' S
  have hG : Measurable G := hg.comp measurable_snd
  have hAbs (z : T×Y) : ‖G z‖ ≤ B := by
    change ‖g z.2‖ ≤ B
    rw [Real.norm_of_nonneg (hg₀ z.2)]
    exact hgB z.2
  have hgI : Integrable (fun y => g y^2) ν := Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (B^2)
    (.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hg₀ y) (hgB y) 2)
  have hG2 : MemLp G 2 μ := (MemLp.of_bound (μ:=μ) hG.aestronglyMeasurable B (.of_forall hAbs)).mono_exponent le_top
  have hI : Integrable G μ := hG2.integrable one_le_two
  have hfI : Integrable f μ := (hI.const_mul C).mono' hf.aestronglyMeasurable (.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hB z)
  have hConst : MemLp (fun _ : T×Y => (1:ℝ)) 2 μ := memLp_const _
  have hMass : (∫ _z : T×Y, (1:ℝ)^2 ∂μ) ≤ a*χ.real univ := by
    let I : T×Y → ℝ := S.indicator (fun _ => 1)
    have hInt : Integrable I Q := (integrable_const _).indicator hS
    have hIntV : Integrable (fun z => ∫ y,I (z,y) ∂ν) χ := hInt.integral_prod_left
    rw [one_pow,← integral_indicator hS,integral_prod I hInt]
    have hEq (z : T) : (∫ y,I (z,y) ∂ν) = ν.real (vSec z) := by
      change (∫ y,(vSec z).indicator (fun _ => (1:ℝ)) y ∂ν) = _
      rw [integral_indicator (measurable_prodMk_left hS),setIntegral_const,smul_eq_mul,mul_one]
    refine (integral_mono_ae hIntV (integrable_const a) (hVert.mono fun z hz => (hEq z).trans_le hz)).trans_eq ?_
    rw [integral_const,smul_eq_mul,mul_comm]
  have hSq : (∫ z,G z^2 ∂μ) ≤ b*(∫ y,g y^2 ∂ν) := by
    let I : T×Y → ℝ := S.indicator (fun z => G z^2)
    have hInt : Integrable I Q := by
      refine (Integrable.of_bound (μ:=Q) (hG.pow_const 2).aestronglyMeasurable (B^2)
        (.of_forall fun z => ?_)).indicator hS
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hg₀ z.2) (hgB z.2) 2
    have hIntH : Integrable (fun y => ∫ z,I (z,y) ∂χ) ν := hInt.integral_prod_right
    rw [← integral_indicator hS,integral_prod_symm I hInt]
    have hEq (y : Y) : (∫ z,I (z,y) ∂χ) = χ.real (hSec y)*g y^2 := by
      change (∫ z,(hSec y).indicator (fun _ => g y^2) z ∂χ) = _
      rw [integral_indicator (measurable_prodMk_right hS),setIntegral_const,smul_eq_mul]
    refine (integral_mono_ae hIntH (hgI.const_mul b) (hHor.mono fun y hy => ?_)).trans_eq (integral_const_mul _ _)
    exact (hEq y).trans_le (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  have hGN : 0 ≤ (∫ z,G z ∂μ) := integral_nonneg fun z => hg₀ z.2
  have hBound : (∫ z,G z ∂μ) ≤ Real.sqrt (a*χ.real univ)*Real.sqrt (b*(∫ y,g y^2 ∂ν)) := by
    have h := SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.cs_bound μ (fun _ => 1) G hConst hG2
    simp only [one_mul,abs_of_nonneg hGN] at h
    refine h.trans ?_
    change Real.sqrt (∫ _z : T×Y, (1:ℝ)^2 ∂μ) * Real.sqrt (∫ z,G z^2 ∂μ) ≤ _
    exact mul_le_mul (Real.sqrt_le_sqrt hMass) (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change |∫ z,f z ∂μ| ≤ _
  calc
    _ ≤ ∫ z,|f z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z,C*G z ∂μ := integral_mono hfI.abs (hI.const_mul _) hB
    _ = C*(∫ z,G z ∂μ) := integral_const_mul _ _
    _ ≤ C*(Real.sqrt (a*χ.real univ)*Real.sqrt (b*(∫ y,g y^2 ∂ν))) := mul_le_mul_of_nonneg_left hBound hC
    _ = _ := by ring

end
end SKSharp.UpperFlank
