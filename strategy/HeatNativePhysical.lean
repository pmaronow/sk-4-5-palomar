module
public import HeatNativeRoot
public import HeatMarkedActual
public import QuantitativeFollowup.StandardSKAnisotropicLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper QuantitativeFollowup SpinGlass.Targets

variable {n k : ℕ}

theorem anisotropicEdge_onBasis (D : AnisotropicSpinModel n) (s : RSBScheme k) (j : ℕ)
    (i : Fin n) (σ : Configuration n) :
    anisotropicEdge D s j (EuclideanSpace.single i 1) σ =
      Real.sqrt (s.q (k+2-j)-s.q (k+1-j)) * Real.sqrt (D.variance i) * Paper.spinSign (σ i) := by
  rw [ContinuousLinearMap.comp_apply,anisotropicSchemeInput_apply,anisotropicFieldInjection_apply,
    anisotropicEnergyMap_apply,anisotropicTerminalLinear_apply]
  unfold anisotropicHamiltonian fieldDot
  simp only [PiLp.smul_apply,smul_eq_mul,anisotropicNoiseMap_apply,PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem anisotropicEdge_uniform_covariance (D : AnisotropicSpinModel n) (s : RSBScheme k) (j : ℕ)
    (c : ℝ) (hc : ∀ i, D.variance i = c) (hc₀ : 0 ≤ c) (hj : j < k+1) (σ τ : Configuration n) :
    finiteStateSpectralCovariance (anisotropicEdge D s j) σ τ =
      (c*(s.q (k+2-j)-s.q (k+1-j)))*∑ i : Fin n, Paper.spinSign (σ i)*Paper.spinSign (τ i) := by
  have hΔ : 0 ≤ s.q (k+2-j)-s.q (k+1-j) := sub_nonneg.mpr (s.q_mono' _ (by omega) _ (by omega))
  unfold finiteStateSpectralCovariance
  simp_rw [anisotropicEdge_onBasis,hc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (Real.sqrt c)^2 * (Real.sqrt (s.q (k+2-j)-s.q (k+1-j)))^2 *
        (Paper.spinSign (σ i)*Paper.spinSign (τ i)) := by ring
    _ = _ := by rw [Real.sq_sqrt hc₀,Real.sq_sqrt hΔ]

namespace SKRow.Schedule

variable (P : Schedule n k) {X : Type}

abbrev nativeFull (hβ : P.beta ≠ 0) (ht : P.oldTime < 1) : AnisotropicSpinModel (n+1) :=
  standardSKAnisotropicModel (n+1) P.beta P.oldTime hβ ht

theorem nativeFullScheme (obs : X → Configuration (n+1) → ℝ) (hβ : P.beta ≠ 0) (ht : P.oldTime < 1) :
    NativeScheme (P.actualCascade obs 1) (P.nativeFull hβ ht) P.scheme where
  first_zero := P.first_zero
  energy_zero := rfl
  virtual_edge := P.endpoint_zeroEdge obs 1
  mass_eq j hj := by
    change vectorRootInterpolationMass P.scheme P.floor j = anisotropicSchemeMass P.scheme j
    rw [vectorRootInterpolationMass,ite_eq_left hj]
    rfl
  field_covariance j hj σ τ := by
    have he : (P.actualCascade obs 1).edge (j+1) = vectorRootInterpolationScaledDirection P.scheme P.beta P.oldTime j :=
      P.endpoint_edge obs j hj.le
    let Δ := P.scheme.q (k+2-j)-P.scheme.q (k+1-j)
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr (P.scheme.q_mono' _ (by omega) _ (by omega))
    rw [he,vectorRootInterpolationScaledDirection_field _ _ _ ht.le _ hj]
    have hv : 0 ≤ (1-P.oldTime)*(P.beta^2*Δ) := mul_nonneg (sub_nonneg.mpr ht.le) (mul_nonneg (sq_nonneg _) hΔ)
    calc
      _ = ((1-P.oldTime)*(P.beta^2*Δ))*∑ i : Fin (n+1), Paper.spinSign (σ i)*Paper.spinSign (τ i) := by
        convert vectorInterpolationFieldDirection_spectral _ _ hv σ τ using 1
        congr 1
      _ = (P.fieldRate*Δ)*∑ i : Fin (n+1), Paper.spinSign (σ i)*Paper.spinSign (τ i) := by unfold fieldRate; ring
      _ = _ := by
        symm
        convert anisotropicEdge_uniform_covariance (P.nativeFull hβ ht) P.scheme j P.fieldRate
          (fun _ => rfl) P.fieldRate_nonneg hj σ τ using 1

theorem nativeFull_root_raw (obs : X → Configuration (n+1) → ℝ) (hβ : P.beta ≠ 0) (ht : P.oldTime < 1) :
    finiteStateGaussianRawKernel (anisotropicRootEnergyMap (P.nativeFull hβ ht)) 0 =
      finiteStateGaussianRawKernel ((P.actualCascade obs 1).edge (k+2)) 0 := by
  let F : Couplings (n+1) × ℝ → FiniteStateField (Configuration (n+1)) :=
    Real.sqrt P.oldTime • vectorDisorderFieldEmbedding (n+1) P.beta
  have hF : Measurable F := ((Real.sqrt P.oldTime) • vectorDisorderFieldEmbedding (n+1) P.beta).measurable
  have hA : (anisotropicRootEnergyMap (P.nativeFull hβ ht) : AnisotropicDisorder (n+1) → FiniteStateField (Configuration (n+1))) =
      F ∘ standardSKDisorderCompression := by
    funext ω
    ext σ
    rw [anisotropicRootEnergyMap,ContinuousLinearMap.comp_apply,anisotropicDisorderInjection_apply,
      anisotropicEnergyMap_apply, anisotropicTerminalLinear_apply,standardSKAnisotropicHamiltonian]
    simp only [vectorTerminalExponent,fieldDot,PiLp.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    change _ = Real.sqrt P.oldTime * (P.beta * (energyLinear (n+1) σ (standardSKDisorderCompression ω).1 +
      (standardSKDisorderCompression ω).2))
    rw [energyLinear_apply]
    ring
  have hE : (P.actualCascade obs 1).edge (k+2) = vectorRootInterpolationScaledDirection P.scheme P.beta P.oldTime (k+1) :=
    P.endpoint_edge obs (k+1) le_rfl
  rw [hE,finiteStateGaussianRawKernel_apply,finiteStateGaussianRawKernel_apply]
  simp only [zero_add,vectorRootInterpolationScaledDirection,vectorRootInterpolationIncreasing,le_refl,decide_true,
    finiteStateScheduleScale,ite_true,vectorRootInterpolationDirection,lt_self_iff_false,ite_false]
  change (anisotropicDisorderLaw (n+1)).map (anisotropicRootEnergyMap (P.nativeFull hβ ht)) =
    (stdGaussian (VectorInterpolationInput (n+1))).map (F ∘ vectorInterpolationDisorder (n+1))
  rw [hA,← Measure.map_map hF measurable_standardSKDisorderCompression,
    anisotropicDisorderLaw_standardSKDisorderCompression (n+1) (by omega),
    ← Measure.map_map hF (measurable_vectorInterpolationDisorder (n+1)),stdGaussian_map_vectorInterpolationDisorder]

end SKRow.Schedule
end
end SKSharp.Heat
