module
public import SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SKUpper.Route

private theorem scalarCutProduct_boundsV1 {I J : Type*} [LinearOrder I] (s : Set I) (js : Finset J)
    (f : J → I → ℝ) (bound : ∀ j ∈ js, ∀ q ∈ s, |f j q| ≤ 1) :
    (∀ q ∈ s, |∏ j ∈ js, f j q| ≤ 1) ∧
    eVariationOn (fun q => ∏ j ∈ js, f j q) s ≤ ∑ j ∈ js, eVariationOn (f j) s := by
  classical
  induction js using Finset.induction_on with
  | empty =>
    simp [eVariationOn]
  | @insert j js hj ih =>
    have hThis (q : I) (hq : q ∈ s) : |f j q| ≤ 1 := bound j (Finset.mem_insert_self j js) q hq
    obtain ⟨hRest,vRest⟩ := ih (fun k hk => bound k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul (hThis q hq) (hRest q hq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have hb {g : I → ℝ} (h : ∀ q ∈ s, |g q| ≤ 1) (q : I) (hq : q ∈ s) : ‖g q‖ₑ ≤ 1 := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (h q hq)
      have h := eVariationOn_fun_mul_le (hb hThis) (hb hRest)
      simp only [one_mul] at h
      exact h.trans ((add_le_add vRest (le_refl _)).trans_eq (add_comm _ _))

theorem scalarCutMoment_variationV1
    {I J Ω : Type*} [LinearOrder I] [MeasurableSpace Ω] (s : Set I) (js : Finset J)
    (law : Measure Ω) [IsProbabilityMeasure law]
    (side : Ω → ℝ) (hs : Measurable side) (bs : ∀ x, |side x| ≤ 1)
    (f : J → I → Ω → ℝ)
    (hf : ∀ j ∈ js, ∀ q ∈ s, Measurable (f j q))
    (bf : ∀ j ∈ js, ∀ q ∈ s, ∀ x, |f j q x| ≤ 1)
    (C : ℝ) (hC : 1 ≤ C)
    (vf : ∀ x, (∑ j ∈ js, eVariationOn (fun q => f j q x) s) ≤ ENNReal.ofReal C) :
    eVariationOn (fun q => ∫ x, side x * ∏ j ∈ js, f j q x ∂law) s ≤ ENNReal.ofReal C := by
  let row (q : I) (x : Ω) := side x * ∏ j ∈ js, f j q x
  have prodMeas (q : I) (hq : q ∈ s) : Measurable (fun x => ∏ j ∈ js, f j q x) := by
    classical
    fun_prop (disch := exact hf _ ‹_› _ hq)
  have hProduct (x : Ω) := scalarCutProduct_boundsV1 s js (fun j q => f j q x)
    (fun j hj q hq => bf j hj q hq x)
  have hAmp (x : Ω) (q : I) (hq : q ∈ s) : |row q x| ≤ C := by
    rw [show |row q x| = |side x| * |∏ j ∈ js, f j q x| from abs_mul _ _]
    exact ((mul_le_mul (bs x) ((hProduct x).1 q hq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans hC
  have hVar (x : Ω) : eVariationOn (fun q => row q x) s ≤ ENNReal.ofReal C := by
    have hbSide (q : I) (_ : q ∈ s) : ‖side x‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (bs x)
    have hbProduct (q : I) (hq : q ∈ s) : ‖∏ j ∈ js, f j q x‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((hProduct x).1 q hq)
    have h := eVariationOn_fun_mul_le (f := fun _ => side x) hbSide hbProduct
    have hConst : eVariationOn (fun _ : I => side x) s = 0 := by simp [eVariationOn]
    simp only [hConst,mul_zero,one_mul,add_zero] at h
    exact h.trans ((hProduct x).2.trans (vf x))
  exact (integral_variation_le law s row (fun _ => C) (integrable_const C)
    (by simp) (fun q hq => (hs.mul (prodMeas q hq)).aestronglyMeasurable)
    (.of_forall (fun x => ⟨zero_le_one.trans hC,hAmp x,hVar x⟩))).2

end SKUpper.Route
