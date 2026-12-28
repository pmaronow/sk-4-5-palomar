module
public import ShortThermalStieltjes

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 500000 in
theorem twoOrders_balance_integral {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (ν : Measure I) [IsFiniteMeasure ν] (P : Measure Ω) [IsFiniteMeasure P]
    {mp mq H : Ω → ℝ} {V : I → Ω → ℝ} {a K : ℝ}
    (hν : ν.real univ = 1-a) (hmp : Measurable mp) (hmq : Measurable mq)
    (hmpb : ∀ ω, |mp ω| ≤ 1) (hmqb : ∀ ω, |mq ω| ≤ 1)
    (hVm : Measurable (fun z : I × Ω => V z.1 z.2))
    (hbV : ∀ u ω, |V u ω| ≤ K)
    (htail : ∀ ω, H ω = 1-a*mq ω^2 - ∫ u, V u ω ∂ν)
    (hmixed : (∫ ω, mp ω*mq ω ∂P) = ∫ ω, mp ω^2 ∂P) :
    (∫ ω, mp ω^2*(1-mq ω^2) ∂P) -
      a*(∫ ω, mp ω*mq ω^3-mp ω^2*mq ω^2 ∂P) -
      (∫ u, ∫ ω, mp ω*mq ω*V u ω-mp ω^2*mq ω^2 ∂P ∂ν) =
      ∫ ω, mp ω*mq ω*H ω ∂P := by
  let f := fun ω => mp ω^2*(1-mq ω^2)
  let g := fun ω => mp ω*mq ω^3-mp ω^2*mq ω^2
  let k := fun u ω => mp ω*mq ω*V u ω-mp ω^2*mq ω^2
  have mp2 (ω : Ω) : |mp ω|^2 ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) (hmpb ω) 2).trans_eq (one_pow _)
  have mq2 (ω : Ω) : |mq ω|^2 ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) (hmqb ω) 2).trans_eq (one_pow _)
  have mq3 (ω : Ω) : |mq ω|^3 ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) (hmqb ω) 3).trans_eq (one_pow _)
  have hprod (ω : Ω) : |mp ω*mq ω| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hmpb ω) (hmqb ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hprod2 (ω : Ω) : |mp ω^2*mq ω^2| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (mp2 ω) (mq2 ω) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfm : Measurable f := (hmp.pow_const 2).mul (measurable_const.sub (hmq.pow_const 2))
  have hgm : Measurable g := (hmp.mul (hmq.pow_const 3)).sub
    ((hmp.pow_const 2).mul (hmq.pow_const 2))
  have hiF : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 2 <|
    .of_forall fun ω => by
      rw [Real.norm_eq_abs, show f ω = mp ω^2*(1-mq ω^2) from rfl, abs_mul, abs_pow]
      have h : |1-mq ω^2| ≤ 2 := (abs_sub _ _).trans (by
        rw [abs_one, abs_pow]; linarith only [mq2 ω])
      exact (mul_le_mul (mp2 ω) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hiG : Integrable g P := Integrable.of_bound hgm.aestronglyMeasurable 2 <|
    .of_forall fun ω => by
      have h : |mp ω * mq ω^3| ≤ 1 := by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul (hmpb ω) (mq3 ω) (pow_nonneg (abs_nonneg _) _) zero_le_one)
          |>.trans_eq (one_mul _)
      rw [Real.norm_eq_abs, show g ω = mp ω*mq ω^3-mp ω^2*mq ω^2 from rfl]
      exact (abs_sub _ _).trans ((add_le_add h (hprod2 ω)).trans (by norm_num))
  have hKm : Measurable (fun z : I × Ω => k z.1 z.2) :=
    (((hmp.mul hmq).comp measurable_snd).mul hVm).sub
      (((hmp.pow_const 2).mul (hmq.pow_const 2)).comp measurable_snd)
  have hKBound (u : I) (ω : Ω) : ‖k u ω‖ ≤ K+1 := by
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ (hprod2 ω))
    rw [abs_mul]
    exact (mul_le_mul (hprod ω) (hbV u ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hiK : Integrable (fun z : I × Ω => k z.1 z.2) (ν.prod P) :=
    Integrable.of_bound hKm.aestronglyMeasurable (K+1) (.of_forall fun z => hKBound z.1 z.2)
  have hiK' : Integrable (fun ω => ∫ u, k u ω ∂ν) P := hiK.integral_prod_right
  have point (ω : Ω) :
      f ω-a*g ω-(∫ u, k u ω ∂ν) = mp ω*mq ω*H ω+(mp ω^2-mp ω*mq ω) := by
    have hvI : Integrable (fun u => V u ω) ν := Integrable.of_bound
      (hVm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
      (.of_forall fun u => hbV u ω)
    unfold f g
    change _ - (∫ u, mp ω*mq ω*V u ω-mp ω^2*mq ω^2 ∂ν) = _
    rw [integral_sub (hvI.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, hν, htail ω]
    ring
  have hiP : Integrable (fun ω => mp ω^2-mp ω*mq ω) P := by
    apply Integrable.of_bound ((hmp.pow_const 2).sub (hmp.mul hmq)).aestronglyMeasurable 2
    filter_upwards with ω
    change ‖mp ω^2-mp ω*mq ω‖ ≤ 2
    rw [Real.norm_eq_abs]
    have hs : |mp ω^2| ≤ 1 := by simpa only [abs_pow] using mp2 ω
    exact (abs_sub _ _).trans ((add_le_add hs (hprod ω)).trans (by norm_num))
  have hiH : Integrable (fun ω => mp ω*mq ω*H ω) P := by
    apply ((hiF.sub (hiG.const_mul a)).sub hiK').sub hiP |>.congr
    filter_upwards with ω
    change f ω-a*g ω-(∫ u, k u ω ∂ν) - (mp ω^2-mp ω*mq ω) = _
    rw [point, add_sub_cancel_right]
  have pointIntegrated : (∫ ω, f ω-a*g ω-(∫ u, k u ω ∂ν) ∂P) =
      ∫ ω, mp ω*mq ω*H ω+(mp ω^2-mp ω*mq ω) ∂P :=
    integral_congr_ae (.of_forall point)
  have hpk : Integrable (fun ω => mp ω*mq ω) P := Integrable.of_bound
    (hmp.mul hmq).aestronglyMeasurable 1 (.of_forall fun ω => hprod ω)
  have hps : Integrable (fun ω => mp ω^2) P := Integrable.of_bound
    (hmp.pow_const 2).aestronglyMeasurable 1 (.of_forall fun ω => by rw [norm_pow]; exact mp2 ω)
  have hiFG : Integrable (fun ω => f ω-a*g ω) P := hiF.sub (hiG.const_mul a)
  rw [integral_sub hiFG hiK', integral_sub hiF (hiG.const_mul a),
    integral_const_mul, integral_add hiH hiP, integral_sub hps hpk,
    hmixed, sub_self, add_zero] at pointIntegrated
  rw [← integral_integral_swap (μ := ν) (ν := P) (f := k) hiK] at pointIntegrated
  exact pointIntegrated

end
end SKSharp.Thermal
