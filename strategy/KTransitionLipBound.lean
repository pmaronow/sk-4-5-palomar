module
public import KContinuation
public import FRSB.BrownianCrossVariance
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

namespace SKSharp.Scalar
noncomputable section

private theorem abs_covariance_le_average_variance {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {F G : Ω → ℝ}
    (hF : MemLp F 2 ν) (hG : MemLp G 2 ν) :
    |covariance F G ν| ≤ (variance F ν+variance G ν)/2 := by
  let F₀ (ω : Ω) := F ω-∫ z, F z ∂ν
  let G₀ (ω : Ω) := G ω-∫ z, G z ∂ν
  have hf : MemLp F₀ 2 ν := hF.sub (memLp_const _)
  have hg : MemLp G₀ 2 ν := hG.sub (memLp_const _)
  have hfi : Integrable (fun ω => (F₀ ω)^2) ν := hf.integrable_sq
  have hgi : Integrable (fun ω => (G₀ ω)^2) ν := hg.integrable_sq
  have hi : Integrable (fun ω => |F₀ ω*G₀ ω|) ν := (hf.integrable_mul hg).abs
  have hb (ω : Ω) : |F₀ ω*G₀ ω| ≤ (F₀ ω)^2/2+(G₀ ω)^2/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|F₀ ω|-|G₀ ω|),sq_abs (F₀ ω),sq_abs (G₀ ω)]
  have h := integral_mono hi ((hfi.div_const 2).add (hgi.div_const 2)) hb
  change (∫ ω, |F₀ ω*G₀ ω| ∂ν) ≤ (∫ ω, (F₀ ω)^2/2+(G₀ ω)^2/2 ∂ν) at h
  rw [integral_add (hfi.div_const 2) (hgi.div_const 2),integral_div,integral_div] at h
  rw [variance_eq_integral hF.aemeasurable,variance_eq_integral hG.aemeasurable]
  change |∫ ω, F₀ ω*G₀ ω ∂ν| ≤ ((∫ ω, (F₀ ω)^2 ∂ν)+(∫ ω, (G₀ ω)^2 ∂ν))/2
  have hn : |∫ ω, F₀ ω*G₀ ω ∂ν| ≤ ∫ ω, |F₀ ω*G₀ ω| ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun ω => F₀ ω*G₀ ω)
  exact hn.trans (by linarith only [h])

private theorem variance_comp_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} (x : ℝ) (hYi : Integrable (fun ω => (Y ω-x)^2) ν)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hFi : MemLp (fun ω => F (Y ω)) 2 ν) :
    variance (fun ω => F (Y ω)) ν ≤ (L:ℝ)^2*(∫ ω, (Y ω-x)^2 ∂ν) := by
  let A (ω : Ω) := F (Y ω)-F x
  have hAi : MemLp A 2 ν := hFi.sub (memLp_const _)
  have hv : variance A ν = variance (fun ω => F (Y ω)) ν :=
    variance_add_const hFi.aestronglyMeasurable (-F x)
  have hquad (ω : Ω) : (A ω)^2 ≤ (L:ℝ)^2*(Y ω-x)^2 := by
    have h := hF.dist_le_mul (Y ω) x
    rw [Real.dist_eq,Real.dist_eq] at h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [A,mul_pow,sq_abs] using hh
  rw [←hv,variance_eq_sub hAi]
  have h := integral_mono hAi.integrable_sq (hYi.const_mul ((L:ℝ)^2)) hquad
  rw [integral_const_mul] at h
  exact (sub_le_self _ (sq_nonneg _)).trans h

theorem canonicalRestart_second_displacement (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    let δ := (b:ℝ)-a
    let Y := canonicalParisiRestartState β x μ a a.property.1 δ.toNNReal
    Integrable (fun ω => (Y ω-x)^2) canonicalBrownianMeasure ∧
      (∫ ω, (Y ω-x)^2 ∂canonicalBrownianMeasure) ≤ (2*β^2+2*β^4)*δ := by
  dsimp only
  let D := β^2
  let δ := (b:ℝ)-a
  let t := δ.toNNReal
  let Y := canonicalParisiRestartState β x μ a a.property.1 t
  let N (ω : Paper.BrownianSample) := β*(canonicalBrownian t ω-canonicalBrownian 0 ω)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have hδ₁ : δ ≤ 1 := by unfold δ; linarith only [b.property.2,a.property.1]
  have ht : (t:ℝ) = δ := Real.coe_toNNReal _ hδ
  have hY : Measurable Y := (stronglyAdapted_canonicalParisiRestartState β x μ a a.property.1 t).measurable.mono
    (canonicalBrownianFiltration.le _) le_rfl
  have hN := hasLaw_scaledBrownian_increment β 0 t zero_le
  have hNi : Integrable (fun ω => (N ω)^2) canonicalBrownianMeasure := hN.hasGaussianLaw.memLp_two.integrable_sq
  have hN₂ : (∫ ω, (N ω)^2 ∂canonicalBrownianMeasure) = D*δ := by
    simpa only [ht,NNReal.coe_zero,sub_zero,D,N] using integral_square_scaledBrownian_increment β 0 t zero_le
  have hdisp (ω : Paper.BrownianSample) : |Y ω-x-N ω| ≤ D*δ := by
    let g (s : ℝ) := parisiCDF μ (a+s)*parisiGradient β μ
      (a+s,canonicalParisiRestartState β x μ a a.property.1 s.toNNReal ω)
    have h : Y ω = x+N ω+D*(∫ s in (0:ℝ)..δ, g s) := by
      simpa only [N,canonicalBrownian_zero,sub_zero,ht,D,g,Y] using
        canonicalParisiRestartState_integral_equation β x μ a a.property.1 t (ht ▸ hδ₁) ω
    rw [h,show x+N ω+D*(∫ s in (0:ℝ)..δ, g s)-x-N ω =
      D*(∫ s in (0:ℝ)..δ, g s) by ring,abs_mul,abs_of_nonneg (sq_nonneg β),←Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by
      rw [sub_zero,abs_of_nonneg hδ,one_mul])
    intro s _
    dsimp only [g]
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one _ _)).trans
      (norm_parisiGradient_le_one _ _ _)
  have hsq (ω : Paper.BrownianSample) : (Y ω-x)^2 ≤ 2*(N ω)^2+2*D^2*δ := by
    have h := (abs_add_le (N ω) (Y ω-x-N ω)).trans (add_le_add_right (hdisp ω) _)
    rw [show N ω+(Y ω-x-N ω)=Y ω-x by ring] at h
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hpow
    have hδsq : δ^2 ≤ δ := pow_le_of_le_one hδ hδ₁ (by norm_num)
    nlinarith only [hpow,sq_nonneg (|N ω|-D*δ),sq_abs (N ω),
      mul_le_mul_of_nonneg_left hδsq (sq_nonneg D)]
  have h₁ : Integrable (fun ω => 2*(N ω)^2+2*D^2*δ) canonicalBrownianMeasure :=
    (hNi.const_mul 2).add (integrable_const _)
  have h₂ : Integrable (fun ω => (Y ω-x)^2) canonicalBrownianMeasure :=
    h₁.mono' ((hY.sub_const x).pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq ω)
  change Integrable (fun ω => (Y ω-x)^2) canonicalBrownianMeasure ∧
    (∫ ω, (Y ω-x)^2 ∂canonicalBrownianMeasure) ≤ (2*β^2+2*β^4)*δ
  refine ⟨h₂,(integral_mono h₂ h₁ hsq).trans_eq ?_⟩
  rw [integral_add (hNi.const_mul 2) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul,hN₂]
  unfold D
  ring

theorem compactTransition_covariance_lip_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) {F G : ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hG : LipschitzWith L G)
    {B₁ B₂ : ℝ} (hFb : ∀ x, ‖F x‖ ≤ B₁) (hGb : ∀ x, ‖G x‖ ≤ B₂) (x : ℝ) :
    |compactTransition β μ a b (F*G) x-compactTransition β μ a b F x*compactTransition β μ a b G x| ≤
      (L:ℝ)^2*(2*β^2+2*β^4)*((b:ℝ)-a) := by
  let δ := (b:ℝ)-a
  let Y := canonicalParisiRestartState β x μ a a.property.1 δ.toNNReal
  let U (ω : Paper.BrownianSample) := F (Y ω)
  let V (ω : Paper.BrownianSample) := G (Y ω)
  have hY : Measurable Y := (stronglyAdapted_canonicalParisiRestartState β x μ a a.property.1 δ.toNNReal).measurable.mono
    (canonicalBrownianFiltration.le _) le_rfl
  have hUi : MemLp U 2 canonicalBrownianMeasure := MemLp.of_bound
    (hF.continuous.measurable.comp hY).aestronglyMeasurable B₁ (.of_forall fun ω => hFb (Y ω))
  have hVi : MemLp V 2 canonicalBrownianMeasure := MemLp.of_bound
    (hG.continuous.measurable.comp hY).aestronglyMeasurable B₂ (.of_forall fun ω => hGb (Y ω))
  obtain ⟨hYi,hYb⟩ := canonicalRestart_second_displacement β μ a b hab x
  have hUb := variance_comp_le canonicalBrownianMeasure x hYi hF hUi
  have hVb := variance_comp_le canonicalBrownianMeasure x hYi hG hVi
  have h := (abs_covariance_le_average_variance canonicalBrownianMeasure hUi hVi).trans
    (show (variance U canonicalBrownianMeasure+variance V canonicalBrownianMeasure)/2 ≤
      (L:ℝ)^2*(2*β^2+2*β^4)*δ by
      have hh := mul_le_mul_of_nonneg_left hYb (sq_nonneg (L:ℝ))
      linarith only [hUb,hVb,hh])
  rw [covariance_eq_sub hUi hVi] at h
  rw [compactTransition_of_le β μ hab,compactTransition_of_le β μ hab,compactTransition_of_le β μ hab,
    scalarTransition_eq_canonical β hβ μ a b hab _ (hF.continuous.mul hG.continuous).measurable x,
    scalarTransition_eq_canonical β hβ μ a b hab F hF.continuous.measurable x,
    scalarTransition_eq_canonical β hβ μ a b hab G hG.continuous.measurable x]
  exact h

end
end SKSharp.Scalar
