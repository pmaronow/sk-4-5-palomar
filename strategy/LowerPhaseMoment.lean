module
public import LowerShiftGrid
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

open MeasureTheory Finset Set
open scoped NNReal ENNReal

namespace SKSharp.LowerShiftGrid
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private def phase (u : ℝ) : Measure ℝ :=
  ENNReal.ofReal u⁻¹ • volume.restrict (Ioc 0 u)

private theorem phase_probability {u : ℝ} (hu : 0 < u) :
    IsProbabilityMeasure (phase u) := by
  constructor
  rw [phase,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hu.le),inv_mul_cancel₀ hu.ne',ENNReal.ofReal_one]

private theorem phase_integral {u : ℝ} (hu : 0 < u) (g : ℝ → ℝ) :
    (∫ θ, g θ ∂phase u) = u⁻¹ * ∫ θ in (0:ℝ)..u, g θ := by
  rw [phase,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le),smul_eq_mul,
    intervalIntegral.integral_of_le hu.le]

theorem phase_moment {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f))
    {B : ℝ}
    (hb : ∀ x ω, f x ω ∈ Icc 0 B) {a h u : ℝ} (hh : 0 < h) (hu : 0 < u)
    (n k : ℕ) (hn : h ≤ (n:ℝ)*u) {C : ℝ}
    (hm : ∀ θ ∈ Ioc (0:ℝ) u,
      (∫ ω, (∑ i ∈ range n, f (a+θ+(i:ℝ)*u) ω)^k ∂P) ≤ C) :
    (∫ ω, ((∫ x in a..a+h, f x ω)/u)^k ∂P) ≤ C := by
  let S (θ : ℝ) (ω : Ω) := ∑ i ∈ range n, f (a+θ+(i:ℝ)*u) ω
  let Q := phase u
  have : IsProbabilityMeasure Q := phase_probability hu
  have hS : Measurable (Function.uncurry S) := by
    unfold S Function.uncurry
    refine Finset.measurable_sum _ fun i _ => ?_
    have hi : Measurable (fun z : ℝ × Ω => (a+z.1+(i:ℝ)*u,z.2)) :=
      ((measurable_const.add measurable_fst).add_const _).prodMk measurable_snd
    simpa only [Function.comp_def,Function.uncurry] using hf.comp hi
  have hS0 (θ : ℝ) (ω : Ω) : 0 ≤ S θ ω :=
    sum_nonneg fun _ _ => (hb _ _).1
  have hSB (θ : ℝ) (ω : Ω) : S θ ω ≤ n*B := by
    calc
      _ ≤ ∑ _i ∈ range n, B := sum_le_sum fun _ _ => (hb _ _).2
      _ = _ := by simp [nsmul_eq_mul]
  have hI₁ (ω : Ω) : Integrable (fun θ => S θ ω) Q :=
    Integrable.of_bound (hS.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (n*B)
      (.of_forall fun θ => by simpa only [Real.norm_of_nonneg (hS0 θ ω)] using hSB θ ω)
  have hI₂ : Integrable (fun z : ℝ × Ω => S z.1 z.2^k) (Q.prod P) := by
    refine Integrable.of_bound (hS.pow_const k).aestronglyMeasurable ((n*B)^k) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hS0 z.1 z.2) _)]
    exact pow_le_pow_left₀ (hS0 z.1 z.2) (hSB z.1 z.2) _
  have hf_nonneg (ω : Ω) : 0 ≤ (∫ x in a..a+h, f x ω)/u := by
    exact div_nonneg (intervalIntegral.integral_nonneg (le_add_of_nonneg_right hh.le)
      (fun x _ => (hb x ω).1)) hu.le
  have hbound (ω : Ω) : ((∫ x in a..a+h, f x ω)/u)^k ≤ ∫ θ, S θ ω^k ∂Q := by
    have hi (x y : ℝ) : IntervalIntegrable (fun z => f z ω) volume x y := by
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict (uIoc x y)) := by unfold uIoc; infer_instance
      refine Integrable.of_bound (hf.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable B (.of_forall fun z => ?_)
      exact (Real.norm_of_nonneg (hb z ω).1).trans_le (hb z ω).2
    have hv := interval_le_phase (a := a) hi (fun x => (hb x ω).1) hh.le n hn
    have hc := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hu.le)
    have hJ := (convexOn_pow (𝕜 := ℝ) k).map_integral_le (by fun_prop) isClosed_Ici
      (.of_forall fun θ => hS0 θ ω) (hI₁ ω)
      (Integrable.of_bound ((hS.comp (measurable_id.prodMk measurable_const)).pow_const k).aestronglyMeasurable
        ((n*B)^k) (.of_forall fun θ => by
          change ‖S θ ω^k‖ ≤ _
          rw [Real.norm_of_nonneg (pow_nonneg (hS0 θ ω) _)]
          exact pow_le_pow_left₀ (hS0 θ ω) (hSB θ ω) _))
    change (∫ θ, S θ ω ∂Q)^k ≤ _ at hJ
    have hq : (∫ x in a..a+h, f x ω)/u ≤ ∫ θ, S θ ω ∂Q := by
      rw [phase_integral hu,div_eq_inv_mul]
      exact hc
    exact (pow_le_pow_left₀ (hf_nonneg ω) hq _).trans hJ
  have hQ : ∀ᵐ θ ∂Q, θ ∈ Ioc (0:ℝ) u := by
    change Q (Ioc 0 u)ᶜ = 0
    simp [Q,phase,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioc.compl]
  have hbnd : (∫ θ, (∫ ω, S θ ω^k ∂P) ∂Q) ≤ C :=
    integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg (fun _ => pow_nonneg (hS0 _ _) _))
      (integrable_const C) (hQ.mono hm) |>.trans_eq (by simp)
  exact (integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (hf_nonneg ω) _)
    hI₂.integral_prod_right (.of_forall hbound)).trans
    ((integral_integral_swap hI₂).ge.trans hbnd)

end
end SKSharp.LowerShiftGrid
