module
public import EnergyScoreDerivative

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

private theorem aestronglyMeasurable_tailExponentialScalarJet (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (j r : ℕ) (x : Field n) (d : Configuration n → ℝ) :
    AEStronglyMeasurable (fun z : (Fin j → Field n) × Configuration n =>
      iteratedFDeriv ℝ r
        (fun y => Real.exp (vectorTailPosteriorLogDensity s β t p y j z) • d z.2) x)
      (vectorTailGaussianBase n j) := by
  let : MeasurableSpace (Field n [×r]→L[ℝ] ℝ) := borel _
  have : BorelSpace (Field n [×r]→L[ℝ] ℝ) := ⟨rfl⟩
  let f := fun z : (Fin j → Field n) × Configuration n => iteratedFDeriv ℝ r
    (fun y => Real.exp (vectorTailPosteriorLogDensity s β t p y j z) • d z.2) x
  have hc (σ : Configuration n) : Continuous (fun z : Fin j → Field n => f (z,σ)) := by
    let F := fun z : (Fin j → Field n) × Field n =>
      Real.exp (vectorTailPosteriorLogDensity s β t p z.2 j (z.1,σ)) • d σ
    have hF : ContDiff ℝ ∞ F :=
      ((contDiff_vectorTailPosteriorLogDensity_initial_noise s β t p j σ).comp
        (contDiff_snd.prodMk contDiff_fst)).exp.smul_const _
    have hcF := continuous_fieldSlice_iteratedFDeriv F hF r
    change Continuous ((fun z : (Fin j → Field n) × Field n => iteratedFDeriv ℝ r
      (fun y => F (z.1,y)) z.2) ∘ (fun z : Fin j → Field n => (z,x)))
    exact hcF.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hm : Measurable f := measurable_from_prod_countable_left fun σ => (hc σ).measurable
  have hs : TopologicalSpace.IsSeparable (⋃ σ : Configuration n,range (fun z : Fin j → Field n => f (z,σ))) :=
    .iUnion fun σ => TopologicalSpace.isSeparable_range (hc σ)
  apply StronglyMeasurable.aestronglyMeasurable
  apply stronglyMeasurable_iff_measurable_separable.mpr
  refine ⟨hm,hs.mono ?_⟩
  rintro _ ⟨⟨z,σ⟩,rfl⟩
  exact mem_iUnion.mpr ⟨σ,mem_range.mpr ⟨z,rfl⟩⟩

theorem terminalObservable_spatial_jets (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (j : ℕ) (hj : j ≤ k+2)
    (d : Configuration n → ℝ) (R : ℝ) (hd : ∀ σ, |d σ| ≤ R) :
    let F := vectorConditionalMean s β t p (fun _ => 0) d j 0
    ContDiff ℝ 2 F ∧ ∀ r : ℕ, r ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ r F x‖ ≤ R*(r.factorial : ℝ)*(2*Real.sqrt (n:ℝ))^r := by
  let L := fun x z => vectorTailPosteriorLogDensity s β t p x j z
  let K := 2*Real.sqrt (n:ℝ)
  have hK : 0 ≤ K := by positivity
  have hSmooth (z : (Fin j → Field n) × Configuration n) : ContDiff ℝ 2 (L · z) :=
    ((contDiff_vectorTailPosteriorLogDensity_initial_noise s β t p j z.2).comp
      (contDiff_id.prodMk (contDiff_const (c := z.1)))).of_le (by simp)
  have hB (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) (x : Field n)
      (z : (Fin j → Field n) × Configuration n) :
      ‖iteratedFDeriv ℝ r (L · z) x‖ ≤ K^r := by
    rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · simpa only [pow_one] using norm_vectorTailLogDensity_firstJet_le s β t p j hj x z
    · exact (norm_vectorTailLogDensity_secondJet_le s β t p j hj x z).trans (by
        unfold K
        rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
        nlinarith only [Nat.cast_nonneg (α := ℝ) n])
  have h := normalizedExponentialExpectation_jets 2 (vectorTailGaussianBase n j) L
    (fun z => d z.2) K R hK hSmooth
    ⟨K.toNNReal,vectorTailPosteriorLogDensity_lipschitz s β t p j hj⟩ hB
    (fun z => by simpa only [Real.norm_eq_abs] using hd z.2)
    (fun r _ x => aestronglyMeasurable_tailExponentialScalarJet s β t p j r x d)
    (integrable_vectorTailPosterior_exp s β t p · j hj)
    (integral_vectorTailPosterior_exp s β t p · j hj)
  have he : (fun x => ∫ z, Real.exp (L x z) • d z.2 ∂vectorTailGaussianBase n j) =
      vectorConditionalMean s β t p (fun _ => 0) d j 0 := by
    funext x
    exact integral_vectorTailPosterior_exp_spin s β t p x j hj d
  rwa [he] at h

end
end SKSharp.Energy
