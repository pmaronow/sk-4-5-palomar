module
public import KShortTransition

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology ContDiff

namespace SKSharp.Scalar
noncomputable section

def transitionCovarianceAverage (β : ℝ) (μ : Paper.ParisiMeasure)
    (F F₁ F₂ G G₁ G₂ : ℝ → ℝ) (a b : Paper.Overlap) (x : ℝ) : ℝ :=
  let hF := transitionAverageSource β μ F₁ F₂ a b x
  let hG := transitionAverageSource β μ G₁ G₂ a b x
  transitionAverageSource β μ (fun x => F₁ x*G x+F x*G₁ x)
    (fun x => F₂ x*G x+2*F₁ x*G₁ x+F x*G₂ x) a b x -
    F x*hG-G x*hF-((b:ℝ)-a)*hF*hG

theorem transitionCovarianceAverage_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (F F₁ F₂ G G₁ G₂ : ℝ → ℝ) (a b : Paper.Overlap) (x : ℝ)
    {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hA₀ : ∀ x, ‖F x‖ ≤ A₀) (hA₁ : ∀ x, ‖F₁ x‖ ≤ A₁) (hA₂ : ∀ x, ‖F₂ x‖ ≤ A₂)
    (hB₀ : ∀ x, ‖G x‖ ≤ B₀) (hB₁ : ∀ x, ‖G₁ x‖ ≤ B₁) (hB₂ : ∀ x, ‖G₂ x‖ ≤ B₂) :
    let P := β^2/2*A₂+β^2*A₁
    let Q := β^2/2*B₂+β^2*B₁
    ‖transitionCovarianceAverage β μ F F₁ F₂ G G₁ G₂ a b x‖ ≤
      β^2/2*(A₂*B₀+2*A₁*B₁+A₀*B₂)+β^2*(A₁*B₀+A₀*B₁)+A₀*Q+B₀*P+P*Q := by
  let P := β^2/2*A₂+β^2*A₁
  let Q := β^2/2*B₂+β^2*B₁
  have A₀0 := (norm_nonneg (F 0)).trans (hA₀ 0)
  have A₁0 := (norm_nonneg (F₁ 0)).trans (hA₁ 0)
  have A₂0 := (norm_nonneg (F₂ 0)).trans (hA₂ 0)
  have hP := transitionAverageSource_bound β μ hA₁ hA₂ a b x
  have hQ := transitionAverageSource_bound β μ hB₁ hB₂ a b x
  have h₁ (y : ℝ) : ‖F₁ y*G y+F y*G₁ y‖ ≤ A₁*B₀+A₀*B₁ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hA₁ _) (hB₀ _) (norm_nonneg _) A₁0)
      (mul_le_mul (hA₀ _) (hB₁ _) (norm_nonneg _) A₀0)
  have h₂ (y : ℝ) : ‖F₂ y*G y+2*F₁ y*G₁ y+F y*G₂ y‖ ≤ A₂*B₀+2*A₁*B₁+A₀*B₂ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add (mul_le_mul (hA₂ _) (hB₀ _) (norm_nonneg _) A₂0)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hA₁ _) (by norm_num)) (hB₁ _) (norm_nonneg _) (by positivity))
    · rw [norm_mul]
      exact mul_le_mul (hA₀ _) (hB₂ _) (norm_nonneg _) A₀0
  have hδ : ‖(b:ℝ)-a‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]
  unfold transitionCovarianceAverage
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add
      (transitionAverageSource_bound β μ h₁ h₂ a b x) ?_)) ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul (hA₀ _) hQ (norm_nonneg _) A₀0
  · rw [norm_mul]
    exact mul_le_mul (hB₀ _) hP (norm_nonneg _) ((norm_nonneg (G 0)).trans (hB₀ 0))
  · rw [norm_mul,norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hδ).trans hP) hQ (norm_nonneg _) ((norm_nonneg _).trans hP)

theorem continuous_transitionCovarianceAverage_field (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (F F₁ F₂ G G₁ G₂ : ℝ → ℝ)
    (hF : Continuous F) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hG : Continuous G) (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hA₀ : ∀ x, ‖F x‖ ≤ A₀) (hA₁ : ∀ x, ‖F₁ x‖ ≤ A₁) (hA₂ : ∀ x, ‖F₂ x‖ ≤ A₂)
    (hB₀ : ∀ x, ‖G x‖ ≤ B₀) (hB₁ : ∀ x, ‖G₁ x‖ ≤ B₁) (hB₂ : ∀ x, ‖G₂ x‖ ≤ B₂) :
    Continuous (transitionCovarianceAverage β μ F F₁ F₂ G G₁ G₂ a b) := by
  let H₁ (x : ℝ) := F₁ x*G x+F x*G₁ x
  let H₂ (x : ℝ) := F₂ x*G x+2*F₁ x*G₁ x+F x*G₂ x
  have hH₁ : Continuous H₁ := (hF₁.mul hG).add (hF.mul hG₁)
  have hH₂ : Continuous H₂ := (hF₂.mul hG).add ((hF₁.const_mul 2).mul hG₁) |>.add (hF.mul hG₂)
  have A₀0 := (norm_nonneg (F 0)).trans (hA₀ 0)
  have A₁0 := (norm_nonneg (F₁ 0)).trans (hA₁ 0)
  have A₂0 := (norm_nonneg (F₂ 0)).trans (hA₂ 0)
  have hf := continuous_transitionAverageSource_field β μ hF₁ hF₂ hA₁ hA₂ a b
  have hg := continuous_transitionAverageSource_field β μ hG₁ hG₂ hB₁ hB₂ a b
  have h₁ (y : ℝ) : ‖H₁ y‖ ≤ A₁*B₀+A₀*B₁ := by
    unfold H₁
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hA₁ _) (hB₀ _) (norm_nonneg _) A₁0)
      (mul_le_mul (hA₀ _) (hB₁ _) (norm_nonneg _) A₀0)
  have h₂ (y : ℝ) : ‖H₂ y‖ ≤ A₂*B₀+2*A₁*B₁+A₀*B₂ := by
    unfold H₂
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add (mul_le_mul (hA₂ _) (hB₀ _) (norm_nonneg _) A₂0)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hA₁ _) (by norm_num)) (hB₁ _) (norm_nonneg _) (by positivity))
    · rw [norm_mul]
      exact mul_le_mul (hA₀ _) (hB₂ _) (norm_nonneg _) A₀0
  have hh := continuous_transitionAverageSource_field β μ hH₁ hH₂ h₁ h₂ a b
  exact (((hh.sub (hF.mul hg)).sub (hG.mul hf)).sub ((hf.const_mul ((b:ℝ)-a)).mul hg))

private theorem iteratedDeriv_two_mul {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    iteratedDeriv 2 (F*G) = fun x => iteratedDeriv 2 F x*G x+2*deriv F x*deriv G x+F x*iteratedDeriv 2 G x := by
  have hFd := hF.differentiable (by norm_num)
  have hGd := hG.differentiable (by norm_num)
  have hF₁d : Differentiable ℝ (deriv F) := by
    have hh : ContDiff ℝ 1 (deriv F) := (show ContDiff ℝ (1+1) F by
      rw [←show (2:ℕ∞ω) = 1+1 by norm_num]
      exact hF).deriv'
    exact hh.differentiable (by norm_num)
  have hG₁d : Differentiable ℝ (deriv G) := by
    have hh : ContDiff ℝ 1 (deriv G) := (show ContDiff ℝ (1+1) G by
      rw [←show (2:ℕ∞ω) = 1+1 by norm_num]
      exact hG).deriv'
    exact hh.differentiable (by norm_num)
  have he : deriv (F*G) = deriv F*G+F*deriv G := by
    funext x
    exact ((hFd x).hasDerivAt.mul (hGd x).hasDerivAt).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,he]
  funext x
  have hh := (((hF₁d x).hasDerivAt.mul (hGd x).hasDerivAt).add
    ((hFd x).hasDerivAt.mul (hG₁d x).hasDerivAt)).deriv
  rw [hh]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  ring

theorem transition_covariance_eq_average (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (F G : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hA₀ : ∀ x, ‖F x‖ ≤ A₀) (hA₁ : ∀ x, ‖deriv F x‖ ≤ A₁) (hA₂ : ∀ x, ‖iteratedDeriv 2 F x‖ ≤ A₂)
    (hB₀ : ∀ x, ‖G x‖ ≤ B₀) (hB₁ : ∀ x, ‖deriv G x‖ ≤ B₁) (hB₂ : ∀ x, ‖iteratedDeriv 2 G x‖ ≤ B₂)
    (x : ℝ) :
    scalarTransitionExpectation β μ a b hab (F*G) x -
        scalarTransitionExpectation β μ a b hab F x*scalarTransitionExpectation β μ a b hab G x =
      ((b:ℝ)-a)*transitionCovarianceAverage β μ F (deriv F) (iteratedDeriv 2 F)
        G (deriv G) (iteratedDeriv 2 G) a b x := by
  have hF' := hF.differentiable (by norm_num)
  have hG' := hG.differentiable (by norm_num)
  have he₁ : deriv (F*G) = fun x => deriv F x*G x+F x*deriv G x := by
    funext x
    exact ((hF' x).hasDerivAt.mul (hG' x).hasDerivAt).deriv
  have he₂ := iteratedDeriv_two_mul hF hG
  have A₀0 := (norm_nonneg (F 0)).trans (hA₀ 0)
  have A₁0 := (norm_nonneg (deriv F 0)).trans (hA₁ 0)
  have A₂0 := (norm_nonneg (iteratedDeriv 2 F 0)).trans (hA₂ 0)
  have h₀ (x : ℝ) : ‖(F*G) x‖ ≤ A₀*B₀ := by
    simp only [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hA₀ _) (hB₀ _) (norm_nonneg _) A₀0
  have h₁ (x : ℝ) : ‖deriv (F*G) x‖ ≤ A₁*B₀+A₀*B₁ := by
    rw [he₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hA₁ _) (hB₀ _) (norm_nonneg _) A₁0)
      (mul_le_mul (hA₀ _) (hB₁ _) (norm_nonneg _) A₀0)
  have h₂ (x : ℝ) : ‖iteratedDeriv 2 (F*G) x‖ ≤ A₂*B₀+2*A₁*B₁+A₀*B₂ := by
    rw [he₂]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add (mul_le_mul (hA₂ _) (hB₀ _) (norm_nonneg _) A₂0)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hA₁ _) (by norm_num)) (hB₁ _) (norm_nonneg _) (by positivity))
    · rw [norm_mul]
      exact mul_le_mul (hA₀ _) (hB₂ _) (norm_nonneg _) A₀0
  have hx := scalarTransition_sub_eq_averageSource β hβ μ a b hab F hF hA₀ hA₁ hA₂ x
  have hy := scalarTransition_sub_eq_averageSource β hβ μ a b hab G hG hB₀ hB₁ hB₂ x
  have hxy := scalarTransition_sub_eq_averageSource β hβ μ a b hab (F*G) (hF.mul hG) h₀ h₁ h₂ x
  rw [he₁,he₂] at hxy
  unfold transitionCovarianceAverage
  rw [sub_eq_iff_eq_add.mp hx,sub_eq_iff_eq_add.mp hy,sub_eq_iff_eq_add.mp hxy]
  simp only [Pi.mul_apply]
  ring

theorem continuousAt_transitionCovarianceAverage_of_tie {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    (β : ℝ) (μ : Paper.ParisiMeasure) (F F₁ F₂ G G₁ G₂ : A → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (hF₁ : Continuous (Function.uncurry F₁))
    (hF₂ : Continuous (Function.uncurry F₂)) (hG : Continuous (Function.uncurry G))
    (hG₁ : Continuous (Function.uncurry G₁)) (hG₂ : Continuous (Function.uncurry G₂))
    {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hA₀ : ∀ p x, ‖F p x‖ ≤ A₀) (hA₁ : ∀ p x, ‖F₁ p x‖ ≤ A₁) (hA₂ : ∀ p x, ‖F₂ p x‖ ≤ A₂)
    (hB₀ : ∀ p x, ‖G p x‖ ≤ B₀) (hB₁ : ∀ p x, ‖G₁ p x‖ ≤ B₁) (hB₂ : ∀ p x, ‖G₂ p x‖ ≤ B₂)
    (a b : A → Paper.Overlap) (x : A → ℝ) (ha : Continuous a) (hb : Continuous b) (hx : Continuous x)
    {p : A} (htie : a p = b p) (hCDF : ContinuousAt (parisiCDF μ) (a p:ℝ)) :
    ContinuousAt (fun p => transitionCovarianceAverage β μ (F p) (F₁ p) (F₂ p) (G p) (G₁ p) (G₂ p)
      (a p) (b p) (x p)) p ∧
    transitionCovarianceAverage β μ (F p) (F₁ p) (F₂ p) (G p) (G₁ p) (G₂ p) (a p) (b p) (x p) =
      β^2*F₁ p (x p)*G₁ p (x p) := by
  let H₁ (p : A) (x : ℝ) := F₁ p x*G p x+F p x*G₁ p x
  let H₂ (p : A) (x : ℝ) := F₂ p x*G p x+2*F₁ p x*G₁ p x+F p x*G₂ p x
  have hH₁ : Continuous (Function.uncurry H₁) := (hF₁.mul hG).add (hF.mul hG₁)
  have hH₂ : Continuous (Function.uncurry H₂) := (hF₂.mul hG).add ((hF₁.const_mul 2).mul hG₁) |>.add (hF.mul hG₂)
  have A₀0 := (norm_nonneg (F p 0)).trans (hA₀ p 0)
  have A₁0 := (norm_nonneg (F₁ p 0)).trans (hA₁ p 0)
  have A₂0 := (norm_nonneg (F₂ p 0)).trans (hA₂ p 0)
  have hH₁B (p : A) (x : ℝ) : ‖H₁ p x‖ ≤ A₁*B₀+A₀*B₁ := by
    unfold H₁
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hA₁ _ _) (hB₀ _ _) (norm_nonneg _) A₁0)
      (mul_le_mul (hA₀ _ _) (hB₁ _ _) (norm_nonneg _) A₀0)
  have hH₂B (p : A) (x : ℝ) : ‖H₂ p x‖ ≤ A₂*B₀+2*A₁*B₁+A₀*B₂ := by
    unfold H₂
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add (mul_le_mul (hA₂ _ _) (hB₀ _ _) (norm_nonneg _) A₂0)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hA₁ _ _) (by norm_num)) (hB₁ _ _) (norm_nonneg _) (by positivity))
    · rw [norm_mul]
      exact mul_le_mul (hA₀ _ _) (hB₂ _ _) (norm_nonneg _) A₀0
  obtain ⟨hf,hf'⟩ := continuousAt_transitionAverageSource_of_tie β μ F₁ F₂ hF₁ hF₂ hA₁ hA₂ a b x ha hb hx htie hCDF
  obtain ⟨hg,hg'⟩ := continuousAt_transitionAverageSource_of_tie β μ G₁ G₂ hG₁ hG₂ hB₁ hB₂ a b x ha hb hx htie hCDF
  obtain ⟨hh,hh'⟩ := continuousAt_transitionAverageSource_of_tie β μ H₁ H₂ hH₁ hH₂ hH₁B hH₂B a b x ha hb hx htie hCDF
  constructor
  · have hxf : Continuous (fun p => F p (x p)) := hF.comp (continuous_id.prodMk hx)
    have hxg : Continuous (fun p => G p (x p)) := hG.comp (continuous_id.prodMk hx)
    have hab : Continuous (fun p => ((b p:ℝ)-(a p:ℝ))) :=
      (continuous_subtype_val.comp hb).sub (continuous_subtype_val.comp ha)
    exact (((hh.sub (hxf.continuousAt.mul hg)).sub (hxg.continuousAt.mul hf)).sub
      ((hab.continuousAt.mul hf).mul hg))
  · unfold transitionCovarianceAverage
    change transitionAverageSource β μ (H₁ p) (H₂ p) (a p) (b p) (x p)-_ -_ -_ = _
    rw [hf',hg',hh',←htie,sub_self]
    unfold H₁ H₂
    ring

end
end SKSharp.Scalar
