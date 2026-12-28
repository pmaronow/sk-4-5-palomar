module
public import UShortProductVariance
public import UShortSmoothRate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper SKUpper
open scoped ContDiff Topology NNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 2200000 in
theorem physical_product_variance_lipschitz {T J : Type*} [MeasurableSpace T] [Fintype J] [DecidableEq J]
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (χ : Measure T) [IsFiniteMeasure χ] (q : J → T → Level)
    (hq : ∀ j, Measurable (q j)) (hDom : ∀ j, χ.map (q j) ≤ freeMeasure D)
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1)
    {φ : J → ℝ → ℝ} {b : J → ℝ≥0} (hφ : ∀ j, LipschitzWith (b j) (φ j))
    {B : J → ℝ} (hB : ∀ j x, |φ j x| ≤ B j) :
    variance (fun p => ∫ z,markedProductTest D q w φ (rawPlanted D) (z,p) ∂χ) (physicalLaw D) ≤
      ∫ p, (4*(Fintype.card J:ℝ))*(∫ z,
        markedProductEnergy D q φ (fun j => (b j:ℝ)) (rawPlanted D) (rawInnovation D) (z,p) ∂χ) ∂physicalLaw D := by
  let P : Measure (Sample D) := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha haB haD haC using fun (n : ℕ) (j : J) => smooth_unary_approx_rate (hφ j) (hB j) (hδ n)
  let b₀ := fun j => (b j:ℝ)
  let d : ℝ := 4*(Fintype.card J:ℝ)
  let CF := ∏ j,B j
  let CG := markedEnergyBound b₀ B
  have hd : 0 ≤ d := by unfold d; positivity
  have hCF : 0 ≤ CF := Finset.prod_nonneg fun j _ => (abs_nonneg _).trans (hB j 0)
  have hCG : 0 ≤ CG := Finset.sum_nonneg fun j _ => by positivity
  let F (f : J → ℝ → ℝ) (p : Sample D) := ∫ z,markedProductTest D q w f (rawPlanted D) (z,p) ∂χ
  let G (f : J → ℝ → ℝ) (p : Sample D) :=
    d*(∫ z,markedProductEnergy D q f b₀ (rawPlanted D) (rawInnovation D) (z,p) ∂χ)
  have hFm {f : J → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) : Measurable (F f) :=
    (markedProductTest_joint D hq hw hf (rawPlanted_joint D)).stronglyMeasurable.integral_prod_left'.measurable
  have hGm {f : J → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) : Measurable (G f) :=
    ((markedProductEnergy_joint D hq hf b₀ (rawPlanted_joint D) (rawInnovation_joint D)).stronglyMeasurable.integral_prod_left'.measurable).const_mul _
  have hFb {f : J → ℝ → ℝ} (hf : ∀ j x, |f j x| ≤ B j) (p : Sample D) :
      ‖F f p‖ ≤ CF*χ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun z =>
      markedProductTest_bound D q hW (fun j x _ => hf j x) (rawPlanted_bound D) (z,p))
  have hGb {f : J → ℝ → ℝ} (hf : ∀ j x, |f j x| ≤ B j) (p : Sample D) :
      ‖G f p‖ ≤ d*(CG*χ.real univ) := by
    unfold G
    rw [norm_mul,Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
      (.of_forall fun z => markedProductEnergy_bound D q (fun j x _ => hf j x) b₀
        (rawPlanted_bound D) (rawInnovation_bound D) (z,p))) hd
  have hA (j : J) (x : ℝ) : Tendsto (fun n => a n j x) atTop (𝓝 (φ j x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using haC n j x)
      (by simpa only [mul_zero] using hδlim.const_mul (b j:ℝ))
  have hFlim (p : Sample D) : Tendsto (fun n => F (a n) p) atTop (𝓝 (F φ p)) := by
    unfold F
    apply tendsto_integral_of_dominated_convergence (fun _ => CF)
    · intro n
      exact ((markedProductTest_joint D hq hw (fun j => (ha n j).continuous.measurable)
        (rawPlanted_joint D)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun z => markedProductTest_bound D q hW (fun j x _ => haB n j x)
        (rawPlanted_bound D) (z,p)
    · refine .of_forall fun z => ?_
      unfold markedProductTest
      exact (tendsto_finsetProd _ fun j _ => hA j _).const_mul _
  have hGlim (p : Sample D) : Tendsto (fun n => G (a n) p) atTop (𝓝 (G φ p)) := by
    unfold G
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence (fun _ => CG)
    · intro n
      exact ((markedProductEnergy_joint D hq (fun j => (ha n j).continuous.measurable) b₀
        (rawPlanted_joint D) (rawInnovation_joint D)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => .of_forall fun z => markedProductEnergy_bound D q (fun j x _ => haB n j x) b₀
        (rawPlanted_bound D) (rawInnovation_bound D) (z,p)
    · refine .of_forall fun z => ?_
      unfold markedProductEnergy
      exact tendsto_finsetSum _ fun j _ =>
        (((tendsto_finsetProd _ fun k _ => hA k _).const_mul _).pow 2).mul_const _
  have hv := FourPapersCommon.tendsto_variance_of_uniform_bound P (fun n => F (a n)) (F φ)
    (fun n => hFm fun j => (ha n j).continuous.measurable) (hFm fun j => (hφ j).continuous.measurable)
    (CF*χ.real univ) (by positivity) (fun n => hFb (haB n)) (hFb hB) (.of_forall hFlim)
  have hi := tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => d*(CG*χ.real univ))
    (F:=fun n => G (a n)) (f:=G φ)
    (fun n => (hGm fun j => (ha n j).continuous.measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (hGb (haB n))) (.of_forall hGlim)
  exact le_of_tendsto_of_tendsto' hv hi fun n =>
    physical_product_variance_smooth D hN ht χ q hq hDom hw hW (ha n) (haD n) (fun j x _ => haB n j x)

end
end SKSharp.UpperFlank
