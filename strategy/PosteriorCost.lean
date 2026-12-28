module
public import FieldBound
public import FieldWeight
public import IntegrateTilt

@[expose] public section

open MeasureTheory QuantitativePaper SpinGlass
open scoped Classical
namespace SKSharp.TwoCopy
noncomputable section

variable {n : ℕ}

theorem oldWeight_meas (β : ℝ) (σ : Config n) :
    Measurable (fun g : SKMeanBias.Couplings n => oldWeight β g σ) := by
  unfold oldWeight SKMeanBias.partitionFunction SKMeanBias.hamiltonian
  fun_prop

def terminalCost (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (ω : VectorDisorderBrownianSample n) :=
  ∑ σ, terminalProb μ β t ht σ ω ^ 2 / oldWeight (β*Real.sqrt t) ω.1.1 σ

def posteriorCost (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (ω : VectorDisorderBrownianSample n) :=
  ∑ σ, posterior μ β t a ht q σ ω ^ 2 / oldWeight (β*Real.sqrt t) ω.1.1 σ

theorem posteriorCost_nonneg (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) :
    0 ≤ posteriorCost μ β t a ht q ω :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (oldWeight_pos _ _ _).le

private theorem terminalSection (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (p : Couplings n × ℝ) :
    Integrable (fun B => terminalCost μ β t ht (p,B)) (vectorBrownianMeasure n) ∧
      (∫ B, terminalCost μ β t ht (p,B) ∂vectorBrownianMeasure n) ≤
        Real.exp (16*β^2*n*(1-t)) := by
  let W := vectorBrownianMeasure n
  let w := oldWeight (β*Real.sqrt t) p.1
  let X := fun B => vectorMeasureState μ β t ht 1 (p,B)
  let F := fun (σ τ : Config n) (B : VectorBrownianSample n) =>
    Real.exp (2*(fieldDot (X B) σ - fieldDot (X B) τ))
  let K := Real.exp (16*β^2*n*(1-t))
  let c := fun (σ : Config n) (B : VectorBrownianSample n) =>
    terminalProb μ β t ht σ (p,B)^2 / w σ
  have hw (σ : Config n) : 0 < w σ := oldWeight_pos _ _ σ
  have hsum : ∑ σ, w σ = 1 := oldWeight_sum _ _
  have hf (σ τ : Config n) : Integrable (F σ τ) W ∧ (∫ B, F σ τ B ∂W) ≤ K :=
    terminalField_exp_bound μ β t ht p σ τ
  have hcost (σ : Config n) : Integrable (c σ) W ∧ (∫ B, c σ B ∂W) ≤ w σ*K := by
    let U := fun B => ∑ τ, w τ * F σ τ B
    have hU (τ : Config n) : Integrable (fun B => w τ * F σ τ B) W :=
      (hf σ τ).1.const_mul _
    have hu : Integrable (fun B => w σ * U B) W :=
      (integrable_finsetSum _ (fun τ _ => hU τ)).const_mul _
    have h₀ (B : VectorBrownianSample n) : 0 ≤ c σ B := div_nonneg (sq_nonneg _) (hw σ).le
    have h₁ (B : VectorBrownianSample n) : c σ B ≤ w σ * U B :=
      terminalProb_sq_div_oldWeight_le μ β t ht σ (p,B)
    have hm : Measurable (terminalProb μ β t ht σ) :=
      measurable_vectorMeasureTerminalObservable _ _ _ _ _
    have hi : Integrable (c σ) W := by
      refine hu.mono' (((hm.comp (measurable_const.prodMk measurable_id)).pow_const
        (2:ℕ)).div_const (w σ)).aestronglyMeasurable ?_
      filter_upwards with B
      rw [Real.norm_of_nonneg (h₀ B)]
      exact h₁ B
    refine ⟨hi,(integral_mono hi hu h₁).trans ?_⟩
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hw σ).le
    unfold U
    rw [integral_finsetSum _ (fun τ _ => hU τ)]
    refine le_trans (b := ∑ τ, w τ*K) ?_ (by rw [← Finset.sum_mul,hsum,one_mul])
    exact Finset.sum_le_sum fun τ _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hf σ τ).2 (hw τ).le
  change Integrable (fun B => ∑ σ, c σ B) W ∧ (∫ B, ∑ σ, c σ B ∂W) ≤ K
  refine ⟨integrable_finsetSum _ (fun σ _ => (hcost σ).1),?_⟩
  rw [integral_finsetSum _ (fun σ _ => (hcost σ).1)]
  refine (Finset.sum_le_sum (fun σ _ => (hcost σ).2)).trans_eq ?_
  rw [← Finset.sum_mul,hsum,one_mul]

theorem posteriorCost_bound (n : ℕ) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) :
    Integrable (posteriorCost (n := n) μ β t a ht q) (vectorMeasureDisorderTilt μ β t a) ∧
      (∫ ω, posteriorCost μ β t a ht q ω ∂vectorMeasureDisorderTilt (n := n) μ β t a) ≤
        Real.exp (16*β^2*n*(1-t)) := by
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let w := fun (σ : Config n) (g : Couplings n) => (oldWeight (β*Real.sqrt t) g σ)⁻¹
  let c := fun (σ : Config n) (ω : VectorDisorderBrownianSample n) =>
    terminalProb μ β t ht σ ω ^ 2 * w σ ω.1.1
  let d := fun (σ : Config n) (ω : VectorDisorderBrownianSample n) =>
    posterior μ β t a ht q σ ω ^ 2 * w σ ω.1.1
  have hwm (σ : Config n) : Measurable (w σ) := (oldWeight_meas _ σ).inv
  have hw (σ : Config n) (g : Couplings n) : 0 ≤ w σ g :=
    inv_nonneg.mpr (oldWeight_pos _ _ _).le
  have hm (σ : Config n) : Measurable (c σ) := by
    have h : Measurable (terminalProb μ β t ht σ) :=
      measurable_vectorMeasureTerminalObservable _ _ _ _ _
    exact (h.pow_const 2).mul ((hwm σ).comp measurable_fst.fst)
  have hc (σ : Config n) (ω : VectorDisorderBrownianSample n) : 0 ≤ c σ ω :=
    mul_nonneg (sq_nonneg _) (hw _ _)
  have h₀ : terminalCost (n := n) μ β t ht = fun ω => ∑ σ, c σ ω := by
    funext ω
    simp only [terminalCost,c,w,div_eq_mul_inv]
  have h₁ : posteriorCost (n := n) μ β t a ht q = fun ω => ∑ σ, d σ ω := by
    funext ω
    simp only [posteriorCost,d,w,div_eq_mul_inv]
  have hbound := integrateTilt (n := n) μ β t a ht (F := terminalCost μ β t ht)
    (by rw [h₀]; exact Finset.measurable_sum _ (fun σ _ => hm σ))
    (fun ω => by rw [h₀]; exact Finset.sum_nonneg fun σ _ => hc σ ω)
    (fun p => (terminalSection μ β t ht p).1) (fun p => (terminalSection μ β t ht p).2)
  rw [h₀] at hbound
  have hi (σ : Config n) : Integrable (c σ) P := by
    refine hbound.1.mono' (hm σ).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hc σ ω)]
    exact Finset.single_le_sum (f := fun τ => c τ ω) (fun τ _ => hc τ ω) (Finset.mem_univ σ)
  have hj (σ : Config n) : Integrable (d σ) P ∧
      (∫ ω, d σ ω ∂P) ≤ ∫ ω, c σ ω ∂P :=
    posterior_weighted_sq μ β t a ht q σ (w σ) (hwm σ) (hw σ) (hi σ)
  rw [h₁]
  refine ⟨integrable_finsetSum _ (fun σ _ => (hj σ).1),le_trans ?_ hbound.2⟩
  rw [integral_finsetSum _ (fun σ _ => (hj σ).1),integral_finsetSum _ (fun σ _ => hi σ)]
  exact Finset.sum_le_sum fun σ _ => (hj σ).2

end
end SKSharp.TwoCopy
