module
public import SKUpper.W.K_II_10_2_ceb111db07fc.Main
import all SKUpper.W.K_II_10_2_ceb111db07fc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private finitePinArgument boundedJets_finitePinArgument finitePin_inverseEnergy_le
  finitePinArgument_bound finitePinArgument_gauge pinResidualEnergy pinResidualEnergy_eq
  pinResidualEnergy_nonneg finitePinGrid_freeMass_nonneg liftedPinState
  finitePinMean liftedPinState_apply
  continuous_liftedPinState_parameter continuous_finitePinArgument_parameter
  from SKUpper.W.K_II_10_2_ceb111db07fc.Main

def finiteArgument {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (σ : Configuration N)
    (i : Fin (k+2)) (c : ℝ) (z : VectorGaussianSpace N k) : ℝ :=
  2 * normalizedSpinScore (vectorMagnetization G.scheme G.β (1-G.ρ)
    (vectorEuclideanCoordinates N k z).1 (k+1-i.val) (G.field ε i z)) σ - c

def finiteResidual {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (i : Fin (k+2))
    (σ : Configuration N) (z : VectorGaussianSpace N k) : ℝ :=
  vectorSpinHessianEnergy G.scheme G.β (1-G.ρ) (k+1-i.val) σ
    ((vectorEuclideanCoordinates N k z).1,G.field ε i z)

private theorem finiteArgument_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (i : Fin (k+2)) (c : ℝ) (z : VectorGaussianSpace N k) :
    finiteArgument G ε σ i c z = finitePinArgument G ε σ i c z := by
  simp only [finiteArgument,finitePinArgument,finitePinMean,liftedPinState_apply]

private theorem finiteResidual_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (σ : Configuration N) (z : VectorGaussianSpace N k) :
    finiteResidual G ε i σ z = pinResidualEnergy G ε i σ z := by
  rw [pinResidualEnergy_eq,liftedPinState_apply]
  rfl

set_option maxHeartbeats 1000000 in
private theorem finitePin_inverseEnergy_at {N k : ℕ}
    (h : FinitePinnedPosteriorBlockHessianCutoffStatement) (hN : 0 < N)
    (G : FinitePinGrid N k) (ε : ℝ) (hε : 0 < ε) (σ : Configuration N)
    (c ρ : Fin (k+2) → ℝ) (a : ℝ≥0) (hρ : ∀ i, 0 ≤ ρ i)
    (Φ : (Fin (k+2) → ℝ) → ℝ) (hΦ : Differentiable ℝ Φ)
    (z : VectorGaussianSpace N k)
    (hpartial : ∀ i, |fderiv ℝ Φ (fun i => finitePinArgument G ε σ i (c i) z) (Pi.single i 1)|
      ≤ G.freeMass i * (a : ℝ) * ρ i) :
    G.inverseEnergy ε σ (fun u => Φ (fun i => finitePinArgument G ε σ i (c i) u)) z ≤
      (4 * (a : ℝ)^2 / (N : ℝ)^2) *
        ∑ i, G.freeMass i * (ρ i)^2 * pinResidualEnergy G ε i σ z := by
  let A (u : VectorGaussianSpace N k) (i : Fin (k+2)) := finitePinArgument G ε σ i (c i) u
  let L := fderiv ℝ Φ (A z)
  have hA : DifferentiableAt ℝ A z :=
    differentiableAt_pi.mpr fun i =>
      ((boundedJets_finitePinArgument G ε σ i (c i)).1.differentiable (by simp)) z
  have hL : Differentiable ℝ (fun x => L x) := L.differentiable
  have hd : fderiv ℝ (Φ ∘ A) z = fderiv ℝ ((fun x => L x) ∘ A) z := by
    rw [fderiv_comp z (hΦ _) hA,fderiv_comp z (hL _) hA,L.fderiv]
  have he : G.inverseEnergy ε σ (Φ ∘ A) z =
      G.inverseEnergy ε σ (fun u => L (A u)) z := by
    unfold FinitePinGrid.inverseEnergy gradient
    rw [hd]
    rfl
  change G.inverseEnergy ε σ (Φ ∘ A) z ≤ _
  rw [he]
  exact finitePin_inverseEnergy_le h hN G ε hε σ c ρ a hρ (fun x => L x) hL
    (fun x i => by rw [L.fderiv]; exact hpartial i) z

set_option maxHeartbeats 1800000 in
theorem finitePin_variance_variable {N k : ℕ}
    (h : FinitePinnedPosteriorStatement) (hN : 0 < N) (G : FinitePinGrid N k)
    (c : Fin (k+2) → ℝ) (ρ : (Fin (k+2) → ℝ) → Fin (k+2) → ℝ)
    (a : ℝ≥0) (hρ : ∀ x i, 0 ≤ ρ x i) (hρc : ∀ i, Continuous (fun x => ρ x i))
    (Φ : (Fin (k+2) → ℝ) → ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (hpartial : ∀ x i, |fderiv ℝ Φ x (Pi.single i 1)| ≤ G.freeMass i * (a : ℝ) * ρ x i) :
    variance (fun p => Φ (fun i => finiteArgument G 0 p.2 i (c i) p.1)) (G.markedLaw 0) ≤
      ∫ p, (4 * (a : ℝ)^2 / (N : ℝ)^2) *
        ∑ i, G.freeMass i * (ρ (fun j => finiteArgument G 0 p.2 j (c j) p.1) i)^2 *
          finiteResidual G 0 i p.2 p.1 ∂G.markedLaw 0 := by
  classical
  simp_rw [finiteArgument_eq, finiteResidual_eq]
  let A (ε : ℝ) (σ : Configuration N) (z : VectorGaussianSpace N k) (i : Fin (k+2)) :=
    finitePinArgument G ε σ i (c i) z
  let F (ε : ℝ) (p : VectorGaussianSpace N k × Configuration N) := Φ (A ε p.2 p.1)
  let E (ε : ℝ) (p : VectorGaussianSpace N k × Configuration N) :=
    (4 * (a : ℝ)^2 / (N : ℝ)^2) * ∑ i, G.freeMass i * (ρ (A ε p.2 p.1) i)^2 * pinResidualEnergy G ε i p.2 p.1
  let P := G.markedLaw
  have hA (ε : ℝ) (σ : Configuration N) : ContDiff ℝ ∞ (A ε σ) :=
    contDiff_pi.2 fun i => (boundedJets_finitePinArgument G ε σ i (c i)).1
  have hF (ε : ℝ) (σ : Configuration N) : ContDiff ℝ ∞ (fun z => F ε (z,σ)) :=
    hΦ.comp (hA ε σ)
  have hFm (ε : ℝ) : Measurable (F ε) :=
    measurable_from_prod_countable_left fun σ => (hF ε σ).continuous.measurable
  let K := Set.pi Set.univ (fun i : Fin (k+2) => Icc (-(3+|c i|)) (3+|c i|))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hAK ε σ z : A ε σ z ∈ K :=
    fun i _ => abs_le.mp (finitePinArgument_bound G ε σ i (c i) z)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  have hFB ε p : |F ε p| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB (A ε p.2 p.1) (hAK ε p.2 p.1)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (hΦ.fderiv_right (m := 0) (by simp)).continuous.continuousOn
  have hSmooth (ε : ℝ) : BoundedSmoothPinTest (fun z σ => F ε (z,σ)) := by
    choose b hb hb' using fun (σ : Configuration N) (i : Fin (k+2)) =>
      (boundedJets_finitePinArgument G ε σ i (c i)).2 1
    let C := ∑ σ, ∑ i, b σ i
    have hC : 0 ≤ C := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => hb σ i
    have hAb σ z : ‖fderiv ℝ (A ε σ) z‖ ≤ C := by
      have hd (i : Fin (k+2)) : DifferentiableAt ℝ (fun w => A ε σ w i) z :=
        ((boundedJets_finitePinArgument G ε σ i (c i)).1.differentiable (by simp)) z
      rw [fderiv_pi hd]
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro u
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      change ‖fderiv ℝ (fun w => A ε σ w i) z u‖ ≤ C * ‖u‖
      have hbi : ‖fderiv ℝ (fun w => A ε σ w i) z‖ ≤ b σ i := by
        rw [← norm_iteratedFDeriv_one]
        exact hb' σ i z
      have hle : b σ i ≤ C :=
        (Finset.single_le_sum (fun j _ => hb σ j) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun τ _ => Finset.sum_nonneg fun j _ => hb τ j) (Finset.mem_univ σ))
      exact ((fderiv ℝ (fun w => A ε σ w i) z).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hbi.trans hle) (norm_nonneg _))
    refine ⟨hF ε, max B (D*C), fun z σ => ⟨(hFB ε _).trans (le_max_left _ _), ?_⟩⟩
    change ‖fderiv ℝ (Φ ∘ A ε σ) z‖ ≤ _
    rw [fderiv_comp z (hΦ.differentiable (by simp) _) ((hA ε σ).differentiable (by simp) z)]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD _ (hAK ε σ z)) (hAb σ z) (norm_nonneg _)
        ((norm_nonneg _).trans (hD _ (hAK ε σ z))))).trans (le_max_right _ _)
  have hGauge ε : PinGaugeInvariant (fun z σ => F ε (z,σ)) := by
    intro η σ z
    change Φ (A ε σ (vectorGaussianGauge η z)) = Φ (A ε (spinGauge η σ) z)
    congr 1
    exact funext fun i => finitePinArgument_gauge G ε η σ i (c i) z
  have hR ε i σ : Continuous (pinResidualEnergy G ε i σ) := by
    change Continuous (fun z => pinResidualEnergy G ε i σ z)
    simp_rw [pinResidualEnergy_eq]
    exact (continuous_vectorSpinHessianEnergy _ _ _ _ _).comp (liftedPinState G ε i).continuous
  choose b hb hRb using fun i : Fin (k+2) =>
    exists_vectorSpinHessianEnergy_bound (n := N) G.scheme G.β (1-G.ρ) (k+1-i.val)
  choose Bρ hBρ using fun i => hK.exists_bound_of_continuousOn (hρc i).continuousOn
  have hE₀ ε p : 0 ≤ E ε p := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (finitePinGrid_freeMass_nonneg G i) (sq_nonneg _))
      (pinResidualEnergy_nonneg G ε i p.2 p.1)
  have hEb ε p : |E ε p| ≤ (4 * (a : ℝ)^2 / (N : ℝ)^2) *
      ∑ i, G.freeMass i * (Bρ i)^2 * b i := by
    rw [abs_of_nonneg (hE₀ ε p)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hρB : |ρ (A ε p.2 p.1) i| ≤ Bρ i := by
      simpa only [Real.norm_eq_abs] using hBρ i _ (hAK ε p.2 p.1)
    have hρ2 : (ρ (A ε p.2 p.1) i)^2 ≤ (Bρ i)^2 := by
      rw [← sq_abs (ρ (A ε p.2 p.1) i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hρB 2
    apply mul_le_mul (mul_le_mul_of_nonneg_left hρ2 (finitePinGrid_freeMass_nonneg G i))
      _ (pinResidualEnergy_nonneg G ε i p.2 p.1)
      (mul_nonneg (finitePinGrid_freeMass_nonneg G i) (sq_nonneg _))
    rw [pinResidualEnergy_eq]
    exact (le_abs_self _).trans (hRb i _ _)
  have hEm ε : Measurable (E ε) := by
    apply measurable_from_prod_countable_left
    exact fun σ => (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (((hρc i).comp (hA ε σ).continuous).pow 2)).mul (hR ε i σ))).measurable
  have hAc (p : VectorGaussianSpace N k × Configuration N) : Continuous (fun ε => A ε p.2 p.1) :=
    continuous_pi fun i => continuous_finitePinArgument_parameter G i p.1 p.2 (c i)
  have hFc (p : VectorGaussianSpace N k × Configuration N) : Continuous (fun ε => F ε p) :=
    hΦ.continuous.comp (hAc p)
  have hEc (p : VectorGaussianSpace N k × Configuration N) : Continuous (fun ε => E ε p) := by
    simp only [E, pinResidualEnergy_eq]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (((hρc i).comp (hAc p)).pow 2)).mul
      ((continuous_vectorSpinHessianEnergy _ _ _ _ _).comp (continuous_liftedPinState_parameter G i p.1)))
  have hP ε (hε : 0 ≤ ε) : IsProbabilityMeasure (P ε) := (h.1 N k G hN ε hε).2.1
  have hLp ε (hε : 0 ≤ ε) : MemLp (F ε) 2 (P ε) := by
    let := hP ε hε
    exact MemLp.of_bound (hFm ε).aestronglyMeasurable B
      (.of_forall fun p => by simpa only [Real.norm_eq_abs] using hFB ε p)
  have hlim (j : ℕ) :
      Tendsto (fun ε => ∫ p, (F ε p)^j ∂P ε) (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, (F 0 p)^j ∂P 0)) :=
    (h.2 N k G hN).2.2 (fun ε p => (F ε p)^j) (fun ε => (hFm ε).pow_const _) ⟨B^j,
      fun ε _ p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hFB ε p) _⟩
      (fun p => ((hFc p).continuousAt.tendsto.pow j).mono_left nhdsWithin_le_nhds)
  have hlimV : Tendsto (fun ε => variance (F ε) (P ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (variance (F 0) (P 0))) := by
    let := hP 0 le_rfl
    simp only [variance_eq_sub (hLp 0 le_rfl), Pi.pow_apply]
    have hlim' := (hlim 2).sub ((hlim 1).pow 2)
    simp only [pow_one] at hlim'
    apply hlim'.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε he
    have hε : 0 ≤ ε := le_of_lt (mem_Ioi.mp he)
    let := hP ε hε
    simp only [variance_eq_sub (hLp ε hε), Pi.pow_apply]
  have hlimE : Tendsto (fun ε => ∫ p, E ε p ∂P ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, E 0 p ∂P 0)) :=
    (h.2 N k G hN).2.2 E hEm ⟨_, fun ε _ p => hEb ε p⟩
      (fun p => (hEc p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  change variance (F 0) (P 0) ≤ ∫ p, E 0 p ∂P 0
  have hV : variance (F 0) (P 0) ≤ ∫ p, E 0 p ∂P 0 := by
    apply le_of_tendsto_of_tendsto hlimV hlimE
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε he
    have hε : 0 < ε := mem_Ioi.mp he
    let := hP ε hε.le
    apply (((h.2 N k G hN).1 ε hε.le _ (hSmooth ε)).2 (hGauge ε)).trans
    by_cases hi : Integrable (fun p : VectorGaussianSpace N k × Configuration N =>
        G.inverseEnergy ε p.2 (fun z => F ε (z,p.2)) p.1) (P ε)
    · apply integral_mono hi
      · apply Integrable.of_bound (hEm ε).aestronglyMeasurable
        exact .of_forall fun p => by rw [Real.norm_eq_abs]; exact hEb ε p
      · exact fun p => finitePin_inverseEnergy_at h.2 hN G ε hε p.2 c (ρ (A ε p.2 p.1)) a
          (hρ _) Φ (hΦ.differentiable (by simp)) p.1 (hpartial _)
    · rw [integral_undef hi]
      exact integral_nonneg (hE₀ ε)
  exact hV

end
end SKSharp.UpperFlank
