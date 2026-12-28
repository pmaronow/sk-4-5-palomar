module
public import KMovingRectangleAlgebra
public import MovingForecastCost

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Moving
noncomputable section

open SKSharp.Path

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {L R : StieltjesFunction Level} {B C M : ℝ} {A : Level → Level → ℝ}
  {ν μ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
  {F G : Level → Ω → ℝ} {W : Ω → ℝ}

theorem Change.continuous {a : Level → ℝ} (h : Change L B a) (hL : Continuous L) : Continuous a := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h₀ : Tendsto (fun y => B * |L y-L x|) (nhds x) (nhds 0) := by
    simpa using ((hL.continuousAt.tendsto (x:=x)).sub_const (L x)).abs.const_mul B
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h₀
  rw [Real.dist_eq]
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (L.mono hxy))]
    exact h.inc x y hxy
  rw [abs_sub_comm,abs_sub_comm (L y),abs_of_nonneg (sub_nonneg.mpr (L.mono hyx))]
  exact h.inc y x hyx

theorem Rectangle.measurable (h : Rectangle L R B A) (hL : Continuous L) :
    Measurable (Function.uncurry A) := by
  refine measurable_uncurry_of_continuous_of_measurable (fun y => (h.slice y).continuous hL) ?_
  intro x
  have h₁ : Change R B (A x) := ⟨h.pos,h.size x,fun y z hyz => h.yinc y z hyz x⟩
  exact h₁.measurable

def mixedIntegral (P : Measure Ω) (ν μ : Measure Level)
    (A : Level → Level → ℝ) (W : Ω → ℝ) (F G : Level → Ω → ℝ) : ℝ :=
  ∫ y, ∫ x, A x y * (∫ ω, W ω * (F x ω * G y ω) ∂P) ∂ν ∂μ

theorem mixedIntegral_swap (hA : Measurable (Function.uncurry A)) (hB : ∀ x y, |A x y| ≤ B)
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hf : ∀ x ω, |F x ω| ≤ C) (hg : ∀ y ω, |G y ω| ≤ C)
    (hW : Measurable W) (hw : ∀ ω, |W ω| ≤ M) :
    mixedIntegral P ν μ A W F G =
      ∫ ω, W ω * (∫ y, (∫ x, A x y * F x ω ∂ν) * G y ω ∂μ) ∂P := by
  let J (y x : Level) (ω : Ω) := A x y * (W ω * (F x ω * G y ω))
  have hj (x y : Level) (ω : Ω) : ‖J y x ω‖ ≤ B * (M * (C*C)) := by
    simp only [J,Real.norm_eq_abs,abs_mul]
    have hc := (abs_nonneg _).trans (hf x ω)
    have hm := (abs_nonneg _).trans (hw ω)
    have hb := (abs_nonneg _).trans (hB x y)
    exact mul_le_mul (hB x y) (mul_le_mul (hw ω) (mul_le_mul (hf x ω) (hg y ω)
      (abs_nonneg _) hc) (by positivity) hm) (by positivity) hb
  have h₁ (y : Level) : Integrable (Function.uncurry (J y)) (ν.prod P) := by
    have h : Measurable (Function.uncurry (J y)) :=
      (hA.comp (measurable_fst.prodMk (measurable_const (a:=y)))).mul
        ((hW.comp measurable_snd).mul (hF.mul (hG.comp (measurable_const.prodMk measurable_snd))))
    exact Integrable.of_bound h.aestronglyMeasurable _ (.of_forall fun z => hj z.1 y z.2)
  have h₂ : Integrable (fun z : Level × Ω => ∫ x, J z.1 x z.2 ∂ν) (μ.prod P) := by
    have h : Measurable (fun z : Level × (Level × Ω) => J z.2.1 z.1 z.2.2) :=
      (hA.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        ((hW.comp measurable_snd.snd).mul
          ((hF.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hG.comp measurable_snd)))
    have h' : Integrable (fun z : Level × (Level × Ω) => J z.2.1 z.1 z.2.2) (ν.prod (μ.prod P)) :=
      Integrable.of_bound h.aestronglyMeasurable _ (.of_forall fun z => hj z.1 z.2.1 z.2.2)
    exact h'.integral_prod_right
  have h₃ (y : Level) :
      (∫ x, A x y * (∫ ω, W ω * (F x ω * G y ω) ∂P) ∂ν) = ∫ ω, (∫ x, J y x ω ∂ν) ∂P := by
    rw [← integral_integral_swap (h₁ y)]
    simp only [J,integral_const_mul]
  unfold mixedIntegral
  simp_rw [h₃]
  rw [integral_integral_swap (f:=fun y ω => ∫ x, J y x ω ∂ν) h₂]
  have he (y x : Level) (ω : Ω) : J y x ω = W ω * (A x y * F x ω * G y ω) := by
    unfold J
    ring
  simp_rw [he,integral_const_mul,integral_mul_const]

end
end SKSharp.Moving
