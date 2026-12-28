module
public import UShortPairVariance
public import UShortSmoothUnary

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper SKUpper
open scoped ContDiff Topology

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1600000 in
theorem physical_pair_variance_lipschitz
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ]
    (h₁ : χ.map Prod.fst ≤ freeMeasure D) (h₂ : χ.map Prod.snd ≤ freeMeasure D)
    {w : Level×Level → ℝ} (hw : Measurable w) (hW : ∀ p, |w p| ≤ 1)
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    {H : ℝ} (hH : 0 ≤ H) (hB : ∀ x, |φ x| ≤ H) :
    variance (fun z => ∫ q, w q*φ (rawPlanted D q.1 z)*rawPlanted D q.2 z ∂χ) (physicalLaw D) ≤
      ∫ z, 8*(∫ q, (rawPlanted D q.2 z)^2*rawInnovation D q.1 z+
        H^2*rawInnovation D q.2 z ∂χ) ∂physicalLaw D := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg hgB hgD hgC using fun n => smooth_unary_approx hφ hB (hδ n)
  let Y := rawPlanted D
  let T (f : ℝ → ℝ) (z : Sample D) := ∫ q,w q*f (Y q.1 z)*Y q.2 z ∂χ
  have hFm {f : ℝ → ℝ} (hf : Measurable f) :
      Measurable (fun p : (Level × Level) × Sample D => w p.1*f (Y p.1.1 p.2)*Y p.1.2 p.2) :=
    pairTest_joint D (rawPlanted_joint D) hw hf
  have hTm {f : ℝ → ℝ} (hf : Measurable f) : Measurable (T f) :=
    (hFm hf).stronglyMeasurable.integral_prod_left'.measurable
  have hTerm {f : ℝ → ℝ} (hF : ∀ x, |f x| ≤ H) (q : Level×Level) (z : Sample D) :
      ‖w q*f (Y q.1 z)*Y q.2 z‖ ≤ 4*H := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (hW q) (hF _) (abs_nonneg _) zero_le_one)
      (rawPlanted_bound D _ _) (abs_nonneg _) (mul_nonneg zero_le_one hH)).trans_eq (by ring)
  have hTb {f : ℝ → ℝ} (hF : ∀ x, |f x| ≤ H) (z : Sample D) :
      ‖T f z‖ ≤ (4*H)*χ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun q => hTerm hF q z)
  have hG (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (φ x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hgC n x) hδlim
  have hTlim (z : Sample D) : Tendsto (fun n => T (g n) z) atTop (𝓝 (T φ z)) := by
    unfold T
    apply tendsto_integral_of_dominated_convergence (fun _ => 4*H)
    · intro n
      exact ((hFm (hg n).continuous.measurable).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun q => hTerm (hgB n) q z
    · exact .of_forall fun q => ((hG (Y q.1 z)).const_mul (w q)).mul_const (Y q.2 z)
  have hV := FourPapersCommon.tendsto_variance_of_uniform_bound P
    (fun n => T (g n)) (T φ) (fun n => hTm (hg n).continuous.measurable)
    (hTm hφ.continuous.measurable) (4*H*χ.real univ) (by positivity)
    (fun n => hTb (hgB n)) (hTb hB) (.of_forall hTlim)
  exact le_of_tendsto_of_tendsto' hV tendsto_const_nhds fun n =>
    physical_pair_variance_smooth D hN ht χ h₁ h₂ hw hW (hg n) (hgD n) hH (hgB n)

theorem physical_clipped_pair_variance
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ]
    (h₁ : χ.map Prod.fst ≤ freeMeasure D) (h₂ : χ.map Prod.snd ≤ freeMeasure D)
    {w : Level×Level → ℝ} (hw : Measurable w) (hW : ∀ p, |w p| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) :
    variance (fun z => ∫ q, w q*SKUpper.clip H (rawPlanted D q.1 z)*rawPlanted D q.2 z ∂χ) (physicalLaw D) ≤
      ∫ z, 8*(∫ q, (rawPlanted D q.2 z)^2*rawInnovation D q.1 z+
        H^2*rawInnovation D q.2 z ∂χ) ∂physicalLaw D := by
  have hL : LipschitzWith 1 (SKUpper.clip H) := (LipschitzWith.id.const_min H).const_max (-H)
  refine physical_pair_variance_lipschitz D hN ht χ h₁ h₂ hw hW hL hH ?_
  intro x
  rw [SKUpper.clip,abs_le]
  exact ⟨le_max_left _ _,max_le (neg_nonpos.mpr hH |>.trans hH) (min_le_left _ _)⟩

end
end SKSharp.UpperFlank
