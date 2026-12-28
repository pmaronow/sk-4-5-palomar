module
public import TiltTail
public import QuantitativePaper.VectorStochasticTaylor

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper
namespace SKSharp.TwoCopy
noncomputable section

set_option maxHeartbeats 350000

private theorem brownian_linear_exp {n : ℕ} (w : Fin n → ℝ) :
    Integrable (fun B : VectorBrownianSample n => Real.exp (∑ i, w i*Paper.canonicalBrownian 1 (B i)))
      (vectorBrownianMeasure n) ∧
    (∫ B : VectorBrownianSample n, Real.exp (∑ i, w i*Paper.canonicalBrownian 1 (B i))
      ∂vectorBrownianMeasure n) = Real.exp (∑ i, (w i)^2/2) := by
  have h : HasLaw (Paper.canonicalBrownian 1) (gaussianReal 0 1) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval 1
  have hi (i : Fin n) : Integrable (fun B => Real.exp (w i*Paper.canonicalBrownian 1 B))
      Paper.canonicalBrownianMeasure := h.integrable_comp (f := fun x : ℝ => Real.exp (w i*x))
      (integrable_exp_mul_gaussianReal (w i))
  simp_rw [Real.exp_sum]
  refine ⟨Integrable.fintype_prod hi,?_⟩
  unfold vectorBrownianMeasure
  rw [integral_fintype_prod_eq_prod (fun i => fun B => Real.exp (w i*Paper.canonicalBrownian 1 B))]
  apply Finset.prod_congr rfl
  intro i _
  have hm := mgf_gaussianReal h (w i)
  simpa [mgf] using hm

theorem terminalField_exp {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (p : Couplings n × ℝ) (σ τ : Configuration n) (a : ℝ) :
    let f := fun B : VectorBrownianSample n => Real.exp (a*(
      fieldDot (vectorMeasureState μ β t ht 1 (p,B)) σ -
      fieldDot (vectorMeasureState μ β t ht 1 (p,B)) τ))
    Integrable f (vectorBrownianMeasure n) ∧
      (∫ B, f B ∂vectorBrownianMeasure n) ≤ Real.exp ((2 * |a| + 2*a^2)*((1-t)*β^2)*n) := by
  let c := (1-t)*β^2
  let X := fun B : VectorBrownianSample n => vectorMeasureState μ β t ht 1 (p,B)
  let Y := fun B : VectorBrownianSample n => Real.sqrt c • vectorBrownian 1 B
  let F := fun x : Field n => fieldDot x σ - fieldDot x τ
  let f := fun B : VectorBrownianSample n => Real.exp (a*F (X B))
  let g := fun B : VectorBrownianSample n => Real.exp (a*F (Y B))
  change Integrable f (vectorBrownianMeasure n) ∧ (∫ B, f B ∂vectorBrownianMeasure n) ≤ _
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg β)
  have hshift (B : VectorBrownianSample n) : ‖X B-Y B‖ ≤ c*Real.sqrt (n:ℝ) := by
    have hh := norm_vectorAdditiveState_increment_sub_noise_le
      (vectorMeasureDriftData (n := n) μ β t ht) (Real.sqrt c) 0 1 0 1 zero_le_one (p,B)
    change ‖X B-vectorMeasureState μ β t ht 0 (p,B)-
      Real.sqrt c • disorderVectorBrownianIncrement 0 1 (p,B)‖ ≤ c*Real.sqrt (n:ℝ)*(1-0) at hh
    simpa [Y, disorderVectorBrownianIncrement, disorderVectorBrownian] using hh
  have hdiff (B : VectorBrownianSample n) : |F (X B)-F (Y B)| ≤ 2*c*n := by
    have he : F (X B)-F (Y B) = fieldDot (X B-Y B) σ-fieldDot (X B-Y B) τ := by
      simp only [F, ← fieldDot_sub]
      ring
    rw [he]
    calc
      _ ≤ |fieldDot (X B-Y B) σ|+|fieldDot (X B-Y B) τ| := abs_sub _ _
      _ ≤ 2*(Real.sqrt (n:ℝ)*‖X B-Y B‖) :=
        (add_le_add (abs_fieldDot _ _) (abs_fieldDot _ _)).trans_eq (by ring)
      _ ≤ 2*(Real.sqrt (n:ℝ)*(c*Real.sqrt (n:ℝ))) := by gcongr; exact hshift B
      _ = 2*c*n := by
        have h : Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
        linear_combination 2*c*h
  let w := fun i : Fin n => a*Real.sqrt c*(Paper.spinSign (σ i)-Paper.spinSign (τ i))
  have hg : g = fun B => Real.exp (∑ i, w i*Paper.canonicalBrownian 1 (B i)) := by
    funext B
    change Real.exp (a*(fieldDot (Y B) σ-fieldDot (Y B) τ)) = _
    congr 1
    unfold fieldDot
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Y, PiLp.smul_apply, smul_eq_mul, vectorBrownian_apply, w]
    ring
  obtain ⟨hgi,hgI⟩ : Integrable g (vectorBrownianMeasure n) ∧
      (∫ B, g B ∂vectorBrownianMeasure n) = Real.exp (∑ i, (w i)^2/2) := by
    rw [hg]
    exact brownian_linear_exp w
  have hsq (i : Fin n) : (w i)^2/2 ≤ 2*a^2*c := by
    have hspin : (Paper.spinSign (σ i)-Paper.spinSign (τ i))^2 ≤ 4 := by
      cases σ i <;> cases τ i <;> norm_num [Paper.spinSign]
    unfold w
    rw [mul_pow, mul_pow, Real.sq_sqrt hc]
    have h := mul_le_mul_of_nonneg_left hspin (mul_nonneg (sq_nonneg a) hc)
    linarith
  have hgBd : (∫ B, g B ∂vectorBrownianMeasure n) ≤ Real.exp (2*a^2*c*n) := by
    rw [hgI]
    refine Real.exp_le_exp.mpr ((Finset.sum_le_sum fun i _ => hsq i).trans_eq ?_)
    simp [nsmul_eq_mul, mul_comm]
  have hf : Measurable f := by
    have hin : Measurable (fun B : VectorBrownianSample n => ((1:NNReal),(p,B))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hX : Measurable X := by
      simpa only [X, Function.comp_def, Function.uncurry_apply_pair] using
        (measurable_uncurry_vectorMeasureState (n := n) μ β t ht).comp hin
    have hF : Continuous F := by
      unfold F
      simp_rw [fieldDot_eq_inner]
      fun_prop
    exact Real.measurable_exp.comp (measurable_const.mul (hF.measurable.comp hX))
  have hdom (B : VectorBrownianSample n) : f B ≤ Real.exp (2 * |a| * c * n)*g B := by
    have h : a*(F (X B)-F (Y B)) ≤ |a| * (2*c*n) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdiff B) (abs_nonneg _)
    change Real.exp (a*F (X B)) ≤ Real.exp (2 * |a| * c * n)*Real.exp (a*F (Y B))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [h])
  have henvelope := hgi.const_mul (Real.exp (2 * |a| * c * n))
  have hfi : Integrable f (vectorBrownianMeasure n) := henvelope.mono' hf.aestronglyMeasurable
    (.of_forall fun B => (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le (hdom B))
  refine ⟨hfi,(integral_mono hfi henvelope hdom).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hgBd (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem terminalField_exp_bound {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (p : Couplings n × ℝ) (σ τ : Configuration n) :
    let f := fun B : VectorBrownianSample n => Real.exp (2*(
      fieldDot (vectorMeasureState μ β t ht 1 (p,B)) σ -
      fieldDot (vectorMeasureState μ β t ht 1 (p,B)) τ))
    Integrable f (vectorBrownianMeasure n) ∧
      (∫ B, f B ∂vectorBrownianMeasure n) ≤ Real.exp (16*β^2*n*(1-t)) := by
  obtain ⟨hi,h⟩ := terminalField_exp μ β t ht p σ τ 2
  dsimp only
  refine ⟨hi,h.trans (Real.exp_le_exp.mpr ?_)⟩
  have hh : 0 ≤ (1-t)*β^2*(n:ℝ) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg β)) (Nat.cast_nonneg n)
  norm_num
  nlinarith only [hh]

end
end SKSharp.TwoCopy
