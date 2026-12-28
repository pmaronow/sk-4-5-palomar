module
public import MovingRectangleFubini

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

theorem mixedIntegral_price {H : Ω → ℝ}
    (hA : Rectangle L R B A) (hL : Continuous L)
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hf : ∀ x ω, |F x ω| ≤ C) (hg : ∀ y ω, |G y ω| ≤ C)
    (hW : Measurable W) (hw : ∀ ω, |W ω| ≤ M) (hh : ∀ᵐ ω ∂P, |W ω| ≤ H ω)
    {l r c d : Level} (hl : l ≤ r) (hc : c ≤ d)
    (hi : Integrable (fun ω => H ω * (|envelope L ν (fun x => F x ω) l r| *
      |envelope R μ (fun y => G y ω) c d|)) P) :
    |mixedIntegral P (ν.restrict (Ioc l r)) (μ.restrict (Ioc c d)) A W F G| ≤
      B * ∫ ω, H ω * (|envelope L ν (fun x => F x ω) l r| *
        |envelope R μ (fun y => G y ω) c d|) ∂P := by
  rw [mixedIntegral_swap (hA.measurable hL) hA.size hF hG hf hg hW hw,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi.const_mul B) ?_)
  filter_upwards [hh] with ω hw'
  have hf' : Integrable (fun x => F x ω) ν :=
    Integrable.of_bound (hF.comp (measurable_prodMk_right (y:=ω))).aestronglyMeasurable C
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hf x ω))
  have hg' : Integrable (fun y => G y ω) μ :=
    Integrable.of_bound (hG.comp (measurable_prodMk_right (y:=ω))).aestronglyMeasurable C
      (.of_forall fun y => (Real.norm_eq_abs _).trans_le (hg y ω))
  rw [abs_mul,abs_of_nonneg (envelope_nonneg L ν _ _ _),abs_of_nonneg (envelope_nonneg R μ _ _ _)]
  exact (mul_le_mul hw' (hA.bound hl hc hf' hg') (abs_nonneg _) ((abs_nonneg _).trans hw')).trans_eq
    (by ring)

end
end SKSharp.Moving
