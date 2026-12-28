module
public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SKSharp.LowerTruncation
noncomputable section

theorem add_pow_le (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^k ≤ 2^k*(a^k+b^k) := by
  rcases le_total a b with h|h
  · calc
      _ ≤ (2*b)^k := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
  · calc
      _ ≤ (2*a)^k := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb _)) (by positivity)

theorem average_mul_moment {QType PType : Type*} [MeasurableSpace QType] [MeasurableSpace PType]
    (Q : Measure QType) (P : Measure PType) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W G : QType → PType → ℝ) (hWm : Measurable (Function.uncurry W))
    (hGm : Measurable (Function.uncurry G)) {B A T₀ C : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hT₀ : 0 < T₀) (hW : ∀ z ω, W z ω ∈ Icc 0 B) (hG : ∀ z ω, G z ω ∈ Icc 0 A)
    (j k : ℕ) (hM : ∀ᵐ z ∂Q, (∫ ω, (G z ω)^j ∂P) ≤ C) :
    (∫ ω, (∫ z, W z ω*G z ω ∂Q)^(k+1) ∂P) ≤
      2^(k+1)*(T₀^(k+1)*(∫ ω, (∫ z, W z ω ∂Q)^(k+1) ∂P)
        + (B*A)^(k+1)*(C/T₀^j)) := by
  let R (z : QType) (ω : PType) := if T₀ < G z ω then (1:ℝ) else 0
  let L (ω : PType) := ∫ z, W z ω ∂Q
  let T (ω : PType) := ∫ z, R z ω ∂Q
  have hR : Measurable (Function.uncurry R) := by
    unfold Function.uncurry R
    exact Measurable.ite (measurableSet_lt measurable_const hGm) measurable_const measurable_const
  have hRB (z : QType) (ω : PType) : R z ω ∈ Icc (0:ℝ) 1 := by
    unfold R
    split <;> norm_num
  have hL : Measurable L := hWm.stronglyMeasurable.integral_prod_left'.measurable
  have hT : Measurable T := hR.stronglyMeasurable.integral_prod_left'.measurable
  have hL0 (ω : PType) : 0 ≤ L ω := integral_nonneg fun z => (hW z ω).1
  have hL1 (ω : PType) : L ω ≤ B := by
    exact (integral_mono_of_nonneg (.of_forall fun z => (hW z ω).1) (integrable_const B)
      (.of_forall fun z => (hW z ω).2)).trans_eq (by simp)
  have hT0 (ω : PType) : 0 ≤ T ω := integral_nonneg fun z => (hRB z ω).1
  have hT1 (ω : PType) : T ω ≤ 1 := by
    exact (integral_mono_of_nonneg (.of_forall fun z => (hRB z ω).1) (integrable_const (1:ℝ))
      (.of_forall fun z => (hRB z ω).2)).trans_eq (by simp)
  have hWint (ω : PType) : Integrable (fun z => W z ω) Q :=
    Integrable.of_bound (hWm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hW z ω).1]; exact (hW z ω).2)
  have hRint (ω : PType) : Integrable (fun z => R z ω) Q :=
    Integrable.of_bound (hR.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hRB z ω).1]; exact (hRB z ω).2)
  have hRP : Integrable (Function.uncurry R) (Q.prod P) :=
    Integrable.of_bound hR.aestronglyMeasurable 1 (.of_forall fun z => by
      change ‖R z.1 z.2‖ ≤ 1
      rw [Real.norm_of_nonneg (hRB z.1 z.2).1]; exact (hRB z.1 z.2).2)
  have hp (z : QType) (ω : PType) : R z ω ≤ (G z ω)^j / T₀^j := by
    unfold R
    split
    · rename_i h
      exact (le_div_iff₀ (pow_pos hT₀ j)).mpr
        ((one_mul _).trans_le (pow_le_pow_left₀ hT₀.le h.le _))
    · exact div_nonneg (pow_nonneg (hG z ω).1 _) (pow_nonneg hT₀.le _)
  have hmeanT : (∫ ω, T ω ∂P) ≤ C/T₀^j := by
    have hem (z : QType) : (∫ ω, R z ω ∂P) ≤ (∫ ω, G z ω^j ∂P)/T₀^j := by
      rw [← integral_div]
      apply integral_mono_of_nonneg (.of_forall fun ω => (hRB z ω).1) _ (.of_forall fun ω => hp z ω)
      refine (Integrable.of_bound ((hGm.comp (measurable_const.prodMk measurable_id)).pow_const j).aestronglyMeasurable
        (A^j) (.of_forall fun ω => ?_)).div_const _
      change ‖G z ω^j‖ ≤ A^j
      rw [Real.norm_of_nonneg (pow_nonneg (hG z ω).1 _)]
      exact pow_le_pow_left₀ (hG z ω).1 (hG z ω).2 _
    have he : ∀ᵐ z ∂Q, (∫ ω, R z ω ∂P) ≤ C/T₀^j :=
      hM.mono fun z hz => (hem z).trans (div_le_div_of_nonneg_right hz (pow_nonneg hT₀.le _))
    change (∫ ω, ∫ z, R z ω ∂Q ∂P) ≤ _
    rw [← integral_integral_swap hRP]
    exact (integral_mono_of_nonneg (.of_forall fun z => integral_nonneg fun ω => (hRB z ω).1)
      (integrable_const _) he).trans_eq (by simp)
  have hWprod (z : QType) (ω : PType) :
      W z ω * G z ω ≤ T₀*W z ω + (B*A)*R z ω := by
    by_cases h : T₀ < G z ω
    · have h' := mul_le_mul (hW z ω).2 (hG z ω).2 (hG z ω).1 hB
      simpa only [R,ite_eq_left h,mul_one] using h'.trans
        (le_add_of_nonneg_left (mul_nonneg hT₀.le (hW z ω).1))
    · simpa only [R,ite_eq_right h,mul_zero,add_zero,mul_comm T₀] using
        mul_le_mul_of_nonneg_left (le_of_not_gt h) (hW z ω).1
  have hrow (ω : PType) : (∫ z, W z ω*G z ω ∂Q) ≤ T₀*L ω+(B*A)*T ω := by
    have h := integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (hW z ω).1 (hG z ω).1)
      (((hWint ω).const_mul T₀).add ((hRint ω).const_mul (B*A))) (.of_forall fun z => hWprod z ω)
    refine h.trans_eq ?_
    change (∫ z, T₀*W z ω+(B*A)*R z ω ∂Q) = T₀*L ω+(B*A)*T ω
    rw [integral_add ((hWint ω).const_mul T₀) ((hRint ω).const_mul _),
      integral_const_mul,integral_const_mul]

  have hrow' (ω : PType) :
      (∫ z, W z ω*G z ω ∂Q)^(k+1) ≤
        2^(k+1)*(T₀^(k+1)*L ω^(k+1) + (B*A)^(k+1)*T ω) := by
    have ha := mul_nonneg hT₀.le (hL0 ω)
    have hb := mul_nonneg (mul_nonneg hB hA) (hT0 ω)
    have h0 : 0 ≤ ∫ z, W z ω*G z ω ∂Q := integral_nonneg fun z => mul_nonneg (hW z ω).1 (hG z ω).1
    have hc : T ω^(k+1) ≤ T ω := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (hT0 ω) (hT1 ω)) (hT0 ω)).trans_eq (one_mul _)
    refine (pow_le_pow_left₀ h0 (hrow ω) _).trans ((add_pow_le _ ha hb).trans ?_)
    simp only [mul_pow]
    gcongr
  have hLi : Integrable (fun ω => T₀^(k+1)*L ω^(k+1)) P := by
    refine (Integrable.of_bound (hL.pow_const (k+1)).aestronglyMeasurable (B^(k+1))
      (.of_forall fun ω => ?_)).const_mul _
    rw [Real.norm_of_nonneg (pow_nonneg (hL0 ω) _)]
    exact pow_le_pow_left₀ (hL0 ω) (hL1 ω) _
  have hTi : Integrable (fun ω => (B*A)^(k+1)*T ω) P :=
    (Integrable.of_bound hT.aestronglyMeasurable 1
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hT0 ω)]; exact hT1 ω)).const_mul _
  calc
    _ ≤ ∫ ω, 2^(k+1)*(T₀^(k+1)*L ω^(k+1)+(B*A)^(k+1)*T ω) ∂P :=
      integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg
        (integral_nonneg fun z => mul_nonneg (hW z ω).1 (hG z ω).1) _)
        ((hLi.add hTi).const_mul _) (.of_forall hrow')
    _ = 2^(k+1)*(T₀^(k+1)*(∫ ω,L ω^(k+1) ∂P)+(B*A)^(k+1)*(∫ ω,T ω ∂P)) := by
      rw [integral_const_mul,integral_add hLi hTi,integral_const_mul,integral_const_mul]
    _ ≤ _ := by gcongr

end
end SKSharp.LowerTruncation
