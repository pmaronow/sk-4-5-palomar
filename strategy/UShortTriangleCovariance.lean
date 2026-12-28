module
public import UShortTriangle
public import UShortSquareLedger
public import UShortCutTailRank

@[expose] public section

open MeasureTheory Set

namespace SKSharp.UpperFlank
noncomputable section

def cutCovKernel {T R Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : T → Ω → ℝ) (G : R → Ω → ℝ) (p : T×R) : ℝ :=
  ∫ ω,F p.1 ω*G p.2 ω ∂P

theorem cutCovKernel_measurable {T R Ω : Type*} [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {F : T → Ω → ℝ} {G : R → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) :
    Measurable (cutCovKernel P F G) := by
  let J₁ (z : (T×R)×Ω) : T×Ω := (z.1.1,z.2)
  let J₂ (z : (T×R)×Ω) : R×Ω := (z.1.2,z.2)
  have hJ₁ : Measurable J₁ := measurable_fst.fst.prodMk measurable_snd
  have hJ₂ : Measurable J₂ := measurable_fst.snd.prodMk measurable_snd
  exact ((hF.comp hJ₁).mul (hG.comp hJ₂)).stronglyMeasurable.integral_prod_right'.measurable

theorem cutCovKernel_bound {T R Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {F : T → Ω → ℝ} {G : R → Ω → ℝ} {U V : ℝ}
    (hU : 0 ≤ U) (hF : ∀ z ω, |F z ω| ≤ U) (hG : ∀ y ω, |G y ω| ≤ V) (p : T×R) :
    |cutCovKernel P F G p| ≤ (U*V)*P.real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hF _ _) (hG _ _) (abs_nonneg _) hU)

set_option maxHeartbeats 1400000 in
theorem cutCovKernel_rectangle {T R Ω : Type*} [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace Ω]
    (χ : Measure T) (ν : Measure R) (P : Measure Ω) [IsFiniteMeasure χ] [IsFiniteMeasure ν] [IsFiniteMeasure P]
    {F : T → Ω → ℝ} {G : R → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    {U V : ℝ} (hU : 0 ≤ U) (hF' : ∀ z ω, |F z ω| ≤ U) (hG' : ∀ y ω, |G y ω| ≤ V)
    (S : Set T) (I : Set R) :
    (∫ p in S×ˢ I,cutCovKernel P F G p ∂χ.prod ν) =
      ∫ ω,(∫ z in S,F z ω ∂χ)*(∫ y in I,G y ω ∂ν) ∂P := by
  rw [← Measure.prod_restrict]
  let χs := χ.restrict S
  let νi := ν.restrict I
  let g (ω : Ω) := ∫ y,G y ω ∂νi
  have hg : Measurable g := hG.stronglyMeasurable.integral_prod_left'.measurable
  have hb (ω : Ω) : |g ω| ≤ V*νi.real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (.of_forall fun y => hG' y ω)
  have hCov := cutCovKernel_measurable P hF hG
  have hCovI : Integrable (cutCovKernel P F G) (χs.prod νi) :=
    Integrable.of_bound hCov.aestronglyMeasurable ((U*V)*P.real univ)
      (.of_forall fun p => cutCovKernel_bound P hU hF' hG' p)
  rw [integral_prod _ hCovI]
  have hSwap (z : T) : (∫ y,cutCovKernel P F G (z,y) ∂νi) = ∫ ω,F z ω*g ω ∂P := by
    have hFz : Measurable (F z) := hF.comp (measurable_const.prodMk measurable_id)
    let e (p : R×Ω) := F z p.2*G p.1 p.2
    have he : Measurable e := (hFz.comp measurable_snd).mul hG
    have hI : Integrable e (νi.prod P) :=
      Integrable.of_bound he.aestronglyMeasurable (U*V) (.of_forall fun p => by
        change |F z p.2*G p.1 p.2| ≤ U*V
        rw [abs_mul]
        exact mul_le_mul (hF' _ _) (hG' _ _) (abs_nonneg _) hU)
    change (∫ y,∫ ω,e (y,ω) ∂P ∂νi) = _
    rw [integral_integral_swap (f:=fun y ω => e (y,ω)) hI]
    simp_rw [e,integral_const_mul]
    rfl
  simp_rw [hSwap]
  let h (p : T×Ω) := F p.1 p.2*g p.2
  have hh : Measurable h := hF.mul (hg.comp measurable_snd)
  have hHI : Integrable h (χs.prod P) :=
    Integrable.of_bound hh.aestronglyMeasurable (U*(V*νi.real univ)) (.of_forall fun p => by
      change |F p.1 p.2*g p.2| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hF' _ _) (hb _) (abs_nonneg _) hU)
  change (∫ z,∫ ω,h (z,ω) ∂P ∂χs) = _
  rw [integral_integral_swap (f:=fun z ω => h (z,ω)) hHI]
  simp_rw [h,integral_mul_const]
  rfl

set_option maxHeartbeats 1200000 in
theorem cut_depth_covariance_price {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    (χ : Measure T) (ν : Measure ℝ) (P : Measure Ω) [IsFiniteMeasure χ] [IsFiniteMeasure ν] [IsFiniteMeasure P]
    {F : T → Ω → ℝ} {G : ℝ → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    {U V : ℝ} (hU : 0 ≤ U) (hF' : ∀ z ω, |F z ω| ≤ U) (hG' : ∀ y ω, |G y ω| ≤ V)
    {R : ℝ} {t x : T → ℝ} (N : ℕ) (n : ℕ)
    {A B : ℝ}
    (hSumF : (∑ a : Fin N×Fin (2^n), ∫ ω,(∫ z in cutListRect R t x n a.1 a.2,F z ω ∂χ)^2 ∂P) ≤ A)
    (hSumG : (∑ a : Fin N×Fin (2^n), ∫ ω,(∫ y in cutLevelRect R n a.1 a.2,G y ω ∂ν)^2 ∂P) ≤ B) :
    (∑ a : Fin N×Fin (2^n), |∫ p in cutListRect R t x n a.1 a.2×ˢ cutLevelRect R n a.1 a.2,
      cutCovKernel P F G p ∂χ.prod ν|) ≤ Real.sqrt A*Real.sqrt B := by
  let F₁ (a : Fin N×Fin (2^n)) (ω : Ω) := ∫ z in cutListRect R t x n a.1 a.2,F z ω ∂χ
  let G₁ (a : Fin N×Fin (2^n)) (ω : Ω) := ∫ y in cutLevelRect R n a.1 a.2,G y ω ∂ν
  have hMF (a : Fin N×Fin (2^n)) : MemLp (F₁ a) 2 P :=
    MemLp.of_bound (hF.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
      (U*χ.real (cutListRect R t x n a.1 a.2))
      (.of_forall fun ω => by
        have h := norm_integral_le_of_norm_le_const (μ:=χ.restrict (cutListRect R t x n a.1 a.2))
          (.of_forall fun z => hF' z ω : ∀ᵐ z ∂χ.restrict (cutListRect R t x n a.1 a.2), ‖F z ω‖ ≤ U)
        simpa only [measureReal_restrict_apply_univ] using h)
  have hMG (a : Fin N×Fin (2^n)) : MemLp (G₁ a) 2 P :=
    MemLp.of_bound (hG.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
      (V*ν.real (cutLevelRect R n a.1 a.2))
      (.of_forall fun ω => by
        have h := norm_integral_le_of_norm_le_const (μ:=ν.restrict (cutLevelRect R n a.1 a.2))
          (.of_forall fun y => hG' y ω : ∀ᵐ y ∂ν.restrict (cutLevelRect R n a.1 a.2), ‖G y ω‖ ≤ V)
        simpa only [measureReal_restrict_apply_univ] using h)
  simp_rw [cutCovKernel_rectangle χ ν P hF hG hU hF' hG']
  exact covariance_square_sum P Finset.univ F₁ G₁ (fun a _ => hMF a) (fun a _ => hMG a) hSumF hSumG

end
end SKSharp.UpperFlank
