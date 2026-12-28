module
public import UShortGridLimit
public import SKUpper.Proofs.II.RestartInnovationNative
import SKUpper.Assemblies.II.FinitePinnedPosterior
import SKUpper.W.K_II_8_1_a7afa4c3e4aa.Main
import SKUpper.W.K_II_8_2_bfa8dbbce1f9.Main

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper SKUpper
open scoped ContDiff Topology

namespace SKSharp.UpperFlank
noncomputable section

private theorem finitePin_native : FinitePinnedPosteriorStatement :=
  let h := finitePinnedPosteriorLiftedFinitePosterior_of_deps
  finitePinnedPosterior_of_deps h (finitePinnedPosteriorBlockHessianCutoff_of_deps h)

theorem pairTest_joint (D : Trial) {x : Level → Sample D → ℝ}
    (hx : Measurable (Function.uncurry x)) {w : Level×Level → ℝ} (hw : Measurable w)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun u : (Level×Level)×Sample D => w u.1*φ (x u.1.1 u.2)*x u.1.2 u.2) :=
  ((hw.comp measurable_fst).mul
    (hφ.comp (hx.comp (measurable_fst.fst.prodMk measurable_snd)))).mul
    (hx.comp (measurable_fst.snd.prodMk measurable_snd))

private theorem pairEnergy_joint (D : Trial) {x e : Level → Sample D → ℝ}
    (hx : Measurable (Function.uncurry x)) (he : Measurable (Function.uncurry e)) (H : ℝ) :
    Measurable (fun u : (Level×Level)×Sample D => (x u.1.2 u.2)^2*e u.1.1 u.2+H^2*e u.1.2 u.2) :=
  (((hx.comp (measurable_fst.snd.prodMk measurable_snd)).pow_const _).mul
    (he.comp (measurable_fst.fst.prodMk measurable_snd))).add
    (measurable_const.mul (he.comp (measurable_fst.snd.prodMk measurable_snd)))

set_option maxHeartbeats 2200000 in
theorem physical_pair_variance_smooth
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ]
    (h₁ : χ.map Prod.fst ≤ freeMeasure D) (h₂ : χ.map Prod.snd ≤ freeMeasure D)
    {w : Level×Level → ℝ} (hw : Measurable w) (hW : ∀ p, |w p| ≤ 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ x, |deriv φ x| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (hB : ∀ x, |φ x| ≤ H) :
    variance (fun z => ∫ q, w q*φ (rawPlanted D q.1 z)*rawPlanted D q.2 z ∂χ) (physicalLaw D) ≤
      ∫ z, 8*(∫ q, (rawPlanted D q.2 z)^2*rawInnovation D q.1 z+
        H^2*rawInnovation D q.2 z ∂χ) ∂physicalLaw D := by
  let J (x : Level → Sample D → ℝ) (q : Level×Level) (z : Sample D) := w q*φ (x q.1 z)*x q.2 z
  let E (x e : Level → Sample D → ℝ) (q : Level×Level) (z : Sample D) :=
    (x q.2 z)^2*e q.1 z+H^2*e q.2 z
  let F (x : Level → Sample D → ℝ) (z : Sample D) := ∫ q,J x q z ∂χ
  let G (x e : Level → Sample D → ℝ) (z : Sample D) := 8*(∫ q,E x e q z ∂χ)
  let Fj (j : ℕ) := F (roundedPlanted D j)
  let Gj (j : ℕ) := G (roundedPlanted D j) (roundedInnovation D j)
  let F₀ := F (rawPlanted D)
  let G₀ := G (rawPlanted D) (rawInnovation D)
  have hJm {x : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x)) :
      Measurable (Function.uncurry (J x)) := pairTest_joint D hx hw hφ.continuous.measurable
  have hEm {x e : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x))
      (he : Measurable (Function.uncurry e)) :
      Measurable (Function.uncurry (E x e)) := pairEnergy_joint D hx he H
  have hFm {x : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x)) : Measurable (F x) :=
    (hJm hx).stronglyMeasurable.integral_prod_left'.measurable
  have hGm {x e : Level → Sample D → ℝ} (hx : Measurable (Function.uncurry x))
      (he : Measurable (Function.uncurry e)) : Measurable (G x e) :=
    ((hEm hx he).stronglyMeasurable.integral_prod_left'.measurable).const_mul 8
  have hJB {x : Level → Sample D → ℝ} (hx : ∀ q z, |x q z| ≤ 4) (q : Level×Level) (z : Sample D) :
      ‖J x q z‖ ≤ 4*H := by
    unfold J
    simp only [Real.norm_eq_abs,abs_mul]
    simpa only [one_mul,mul_comm H] using
      mul_le_mul (mul_le_mul (hW q) (hB _) (abs_nonneg _) zero_le_one) (hx _ _) (abs_nonneg _)
        (mul_nonneg zero_le_one hH)
  have hEB {x e : Level → Sample D → ℝ} (hx : ∀ q z, |x q z| ≤ 4) (he : ∀ q z, |e q z| ≤ 4)
      (q : Level×Level) (z : Sample D) :
      ‖E x e q z‖ ≤ 64+4*H^2 := by
    unfold E
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_pow]
    have hL := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx q.2 z) 2) (he q.1 z)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4^2)
    have hR := mul_le_mul_of_nonneg_left (he q.2 z) (sq_nonneg |H|)
    rw [abs_of_nonneg hH] at hR ⊢
    linarith only [hL,hR]
  have hFb {x : Level → Sample D → ℝ} (hx : ∀ q z, |x q z| ≤ 4) (z : Sample D) :
      ‖F x z‖ ≤ (4*H)*χ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun q => hJB hx q z)
  have hGb {x e : Level → Sample D → ℝ} (hx : ∀ q z, |x q z| ≤ 4) (he : ∀ q z, |e q z| ≤ 4) (z : Sample D) :
      ‖G x e z‖ ≤ 8*((64+4*H^2)*χ.real univ) := by
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (8:ℝ) by norm_num)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall fun q => hEB hx he q z)) (by norm_num)
  have hFlim (z : Sample D) : Tendsto (fun j => Fj j z) atTop (𝓝 (F₀ z)) := by
    unfold Fj F₀ F
    apply tendsto_integral_of_dominated_convergence (fun _ => 4*H)
    · intro j
      exact ((hJm (roundedPlanted_joint D j)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => .of_forall fun q => hJB (roundedPlanted_bound D j) q z
    · exact .of_forall fun q => ((tendsto_const_nhds.mul
        ((hφ.continuous.tendsto _).comp (roundedPlanted_limit D q.1 z))).mul
        (roundedPlanted_limit D q.2 z))
  have hGlim (z : Sample D) : Tendsto (fun j => Gj j z) atTop (𝓝 (G₀ z)) := by
    unfold Gj G₀ G
    apply Tendsto.const_mul
    apply tendsto_integral_of_dominated_convergence (fun _ => 64+4*H^2)
    · intro j
      exact ((hEm (roundedPlanted_joint D j) (roundedInnovation_joint D j)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => .of_forall fun q => hEB (roundedPlanted_bound D j) (roundedInnovation_bound D j) q z
    · exact .of_forall fun q =>
        (((roundedPlanted_limit D q.2 z).pow 2).mul (roundedInnovation_limit D q.1 z)).add
          ((roundedInnovation_limit D q.2 z).const_mul _)
  have hv := tendsto_variance_vectorDyadicSpinPathLaw_bounded D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) Fj F₀ ((4*H)*χ.real univ) (by positivity)
    (fun j => hFm (roundedPlanted_joint D j)) (hFm (rawPlanted_joint D))
    (fun j => hFb (roundedPlanted_bound D j)) (hFb (rawPlanted_bound D))
    (fun sample σ => hFlim (sample,σ))
  have hi := tendsto_integral_vectorDyadicSpinPathLaw_bounded D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) Gj G₀ (8*((64+4*H^2)*χ.real univ)) (by positivity)
    (fun j => hGm (roundedPlanted_joint D j) (roundedInnovation_joint D j))
    (hGm (rawPlanted_joint D) (rawInnovation_joint D))
    (fun j => hGb (roundedPlanted_bound D j) (roundedInnovation_bound D j))
    (hGb (rawPlanted_bound D) (rawInnovation_bound D))
    (fun sample σ => hGlim (sample,σ))
  refine le_of_tendsto_of_tendsto hv hi (.of_forall fun j => ?_)
  have h := physical_dyadic_pair_variance finitePin_native markedLimitNative D hN ht j χ h₁ h₂ hw hW hφ hφ' hH hB
  dsimp only at h
  rwa [shortDyadic_law D j] at h

end
end SKSharp.UpperFlank
