module
public import HeatGaussianCoords
public import HeatParameter
public import OverlapPaper.CavityGaussianIBP

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon OverlapPaper

variable {S I : Type*} [Fintype S] [Fintype I]

theorem continuous_member {f : ℝ × FiniteStateField S → ℝ} {U : Set ℝ}
    (hf : ContinuousOn f (U ×ˢ univ)) {t : ℝ} (ht : t ∈ U) : Continuous (fun H => f (t,H)) := by
  apply continuousOn_univ.mp
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun H _ => ⟨ht,mem_univ H⟩)

theorem shifted_exp_bound {f : FiniteStateField S → ℝ} {B R A : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hf : ∀ H, |f H| ≤ B*Real.exp (R*‖H‖))
    (H : FiniteStateField S) {L : FiniteStateGaussianInput I →L[ℝ]FiniteStateField S}
    (hL : ‖L‖ ≤ A) (z : FiniteStateGaussianInput I) :
    |f (H+L z)| ≤ (B*Real.exp (R*‖H‖))*Real.exp ((R*A)*‖z‖) := by
  apply (hf _).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  have hh := (norm_add_le H (L z)).trans
    (add_le_add le_rfl ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg z))))
  nlinarith only [mul_le_mul_of_nonneg_left hh hR]

private theorem abs_coordinate_le (z : FiniteStateGaussianInput I) (i : I) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private theorem coordinate_curves (K : I → FiniteStateField S) (b b' : I → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hb : ∀ i q, q ∈ U → HasDerivAt (b i) (b' i q) q)
    (hbc : ∀ i, ContinuousOn (b' i) U) (F : FiniteStateField S → ℝ)
    (D : I → FiniteStateField S → ℝ) (hc : ∀ i, Continuous (D i))
    (hline : ∀ i H q, HasDerivAt (fun t : ℝ => F (H+t • K i)) (D i (H+q • K i)) q)
    (H : FiniteStateField S) (z : FiniteStateGaussianInput I) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun q => F (H+coordinateMap K (fun i => b i q) z))
      (∑ i, (b' i t*z i)*D i (H+coordinateMap K (fun j => b j t) z)) t := by
  simp only [coordinateMap_apply]
  exact hasDerivAt_finset_shifts Finset.univ F K D (fun i q => b i q*z i)
    (fun i q => b' i q*z i) U hU hline hc (fun i q hq => (hb i q hq).mul_const (z i))
    (fun i => (hbc i).mul continuousOn_const) H ht

theorem moving_average_raw (K : I → FiniteStateField S) (b b' : I → ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hb : ∀ i q, q ∈ U → HasDerivAt (b i) (b' i q) q)
    (hbc : ∀ i, ContinuousOn (b' i) U) (F G : ℝ × FiniteStateField S → ℝ)
    (D : I → ℝ × FiniteStateField S → ℝ) (hF : ContinuousOn F (U ×ˢ univ))
    (hG : ContinuousOn G (U ×ˢ univ)) (hD : ∀ i, ContinuousOn (D i) (U ×ˢ univ))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hFb : ∀ q ∈ U, ∀ H, |F (q,H)| ≤ B*Real.exp (R*‖H‖))
    (hGb : ∀ q ∈ U, ∀ H, |G (q,H)| ≤ B*Real.exp (R*‖H‖))
    (hDb : ∀ i q, q ∈ U → ∀ H, |D i (q,H)| ≤ B*Real.exp (R*‖H‖))
    (hpart : ∀ q ∈ U, ∀ H, HasDerivAt (fun t => F (t,H)) (G (q,H)) q)
    (hline : ∀ i q, q ∈ U → ∀ H r,
      HasDerivAt (fun t : ℝ => F (q,H+t • K i)) (D i (q,H+r • K i)) r)
    (H : FiniteStateField S) {t : ℝ} (ht : t ∈ U) :
    let L := fun q => coordinateMap K (fun i => b i q)
    HasDerivAt (fun q => average (L q) (fun y => F (q,y)) H)
      (∫ z, G (t,H+L t z) + ∑ i, (b' i t*z i)*D i (t,H+L t z)
        ∂stdGaussian (FiniteStateGaussianInput I)) t := by
  intro L
  let μ := stdGaussian (FiniteStateGaussianInput I)
  let X (q : ℝ) (z : FiniteStateGaussianInput I) := H+L q z
  let F₀ (q : ℝ) (z : FiniteStateGaussianInput I) := F (q,X q z)
  let F₁ (q : ℝ) (z : FiniteStateGaussianInput I) :=
    G (q,X q z) + ∑ i, (b' i q*z i)*D i (q,X q z)
  have hbcont (i) : ContinuousOn (b i) U := fun q hq => (hb i q hq).continuousAt.continuousWithinAt
  have hLc : ContinuousOn L U := continuous_coordinateMap K hbcont
  have hcurve (q) (hq : q ∈ U) (z : FiniteStateGaussianInput I) :
      HasDerivAt (fun w => F₀ w z) (F₁ q z) q := by
    have hX : ContinuousAt (fun w => X w z) q :=
      ((hLc.continuousAt (hU.mem_nhds hq)).clm_apply continuousAt_const).const_add H
    exact hasDerivAt_moving hU hq hX hpart
      (hG.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩))
      (coordinate_curves K b b' hU hb hbc (fun Y => F (q,Y)) (fun i Y => D i (q,Y))
        (fun i => continuous_member (hD i) hq) (fun i y r => hline i q hq y r) H z hq)
  let C₀ := ‖L t‖+1
  let C₁ := (∑ i, |b' i t|)+1
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let J := U ∩ {q | ‖L q‖ < C₀} ∩ {q | (∑ i, |b' i q|) < C₁}
  have hJ : J ∈ 𝓝 t := by
    refine inter_mem (inter_mem (hU.mem_nhds ht) ?_) ?_
    · exact (hLc.continuousAt (hU.mem_nhds ht)).norm.tendsto
        (eventually_lt_nhds (by dsimp only [C₀]; linarith))
    · have hsum : Tendsto (fun q => ∑ i, |b' i q|) (𝓝 t) (𝓝 (∑ i, |b' i t|)) :=
        tendsto_finsetSum _ (fun i _ => ((hbc i).continuousAt (hU.mem_nhds ht)).abs.tendsto)
      exact hsum (eventually_lt_nhds (by dsimp only [C₁]; linarith))
  have hf_meas (q : ℝ) (hq : q ∈ U) : AEStronglyMeasurable (F₀ q) μ :=
    ((continuous_member hF hq).comp (by fun_prop)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (F₁ t) μ := by
    apply Continuous.aestronglyMeasurable
    apply ((continuous_member hG ht).comp (by fun_prop)).add
    apply continuous_finsetSum
    intro i _
    exact (((EuclideanSpace.proj i : FiniteStateGaussianInput I →L[ℝ] ℝ).continuous).const_mul _).mul
      ((continuous_member (hD i) ht).comp (by fun_prop))
  let M := B*Real.exp (R*‖H‖)
  have shifted (q : ℝ) (hq : q ∈ U) (hqL : ‖L q‖ ≤ C₀)
      (f : FiniteStateField S → ℝ) (hf : ∀ y, |f y| ≤ B*Real.exp (R*‖y‖))
      (z : FiniteStateGaussianInput I) : |f (X q z)| ≤ M*Real.exp ((R*C₀)*‖z‖) :=
    shifted_exp_bound hB hR hf H hqL z
  have hdom (q : ℝ) (hq : q ∈ J) (z : FiniteStateGaussianInput I) :
      ‖F₁ q z‖ ≤ ((1+C₁)*M)*Real.exp ((R*C₀+1)*‖z‖) := by
    have hqU : q ∈ U := hq.1.1
    have hqL : ‖L q‖ ≤ C₀ := le_of_lt hq.1.2
    have hqB : (∑ i, |b' i q|) ≤ C₁ := le_of_lt hq.2
    let V := M*Real.exp ((R*C₀)*‖z‖)
    have hV : 0 ≤ V := by dsimp only [V,M]; positivity
    have hi (i : I) : |(b' i q*z i)*D i (q,X q z)| ≤ (|b' i q| * ‖z‖)*V := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_coordinate_le z i) (abs_nonneg _))
        (shifted q hqU hqL _ (hDb i q hqU) z) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |G (q,X q z)| + ∑ i, |(b' i q*z i)*D i (q,X q z)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ V + ∑ i, (|b' i q| * ‖z‖)*V :=
        add_le_add (shifted q hqU hqL _ (hGb q hqU) z) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (1+(∑ i, |b' i q|)*‖z‖)*V := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ ((1+C₁)*Real.exp ‖z‖)*V := by
        apply mul_le_mul_of_nonneg_right _ hV
        have ha := Real.add_one_le_exp ‖z‖
        have he : 1 ≤ Real.exp ‖z‖ := (le_add_of_nonneg_left (norm_nonneg z)).trans ha
        have h₁ := mul_le_mul_of_nonneg_right hqB (norm_nonneg z)
        have h₂ := mul_le_mul_of_nonneg_left ha hC₁
        nlinarith only [h₁,h₂,he,hC₁]
      _ = _ := by
        dsimp only [V]
        rw [show (R*C₀+1)*‖z‖ = R*C₀*‖z‖+‖z‖ by ring, Real.exp_add]
        ring
  have hFt : Integrable (F₀ t) μ := by
    have hm : Measurable (F₀ t) := (continuous_member hF ht).measurable.comp (by fun_prop)
    refine integrable_gaussian_exponential_bound μ (F₀ t) hm M (R*C₀) (by dsimp only [M]; positivity)
      (fun z => ?_)
    rw [Real.norm_eq_abs]
    exact shifted t ht (by dsimp only [C₀]; linarith) _ (hFb t ht) z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F₀) (F' := F₁)
    hJ (by filter_upwards [hU.mem_nhds ht] with q hq; exact hf_meas q hq) hFt hg_meas
    (.of_forall fun z q hq => hdom q hq z)
    ((integrable_exp_mul_norm_gaussian μ (R*C₀+1)).const_mul ((1+C₁)*M))
    (.of_forall fun z q hq => hcurve q hq.1.1 z)).2

end
end SKSharp.Heat
