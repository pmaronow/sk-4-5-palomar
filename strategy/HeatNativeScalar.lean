module
public import HeatScalarScheme
public import HeatNativePhysical

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open FourPapersCommon QuantitativePaper QuantitativeFollowup

variable {n k : ℕ} (P : Schedule n k) {X : Type}

def oneSpin : Bool ≃ Configuration 1 where
  toFun b _ := b
  invFun σ := σ 0
  left_inv _ := rfl
  right_inv σ := funext (fun i => congrArg σ (Fin.eq_zero i).symm)

@[simp] theorem oneSpin_symm_apply (σ : Configuration 1) : oneSpin.symm σ = σ 0 := rfl

def nativeScalar (hc : 0 < P.scalarRate) : AnisotropicSpinModel 1 where
  variance _ := P.scalarRate
  variance_pos _ := hc
  coupling _ := 0

abbrev scalarAsConfig (obs : X → Bool → ℝ) : Cascade (Configuration 1) Unit X :=
  (P.scalarCascade obs).restate oneSpin

theorem scalar_edge_zero (obs : X → Bool → ℝ) (i : ℕ)
    (h : P.variance false i (.inl (Fin.last n)) = 0) : (P.scalarAsConfig obs).edge i = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp [Cascade.restate,scalarCascade,scalarAmplitude,coordinateMap_apply,h]

theorem scalar_covariance (obs : X → Bool → ℝ) (i : ℕ) (σ τ : Configuration 1) :
    finiteStateSpectralCovariance ((P.scalarAsConfig obs).edge i) σ τ =
      P.variance false i (.inl (Fin.last n)) * Paper.spinSign (σ 0) * Paper.spinSign (τ 0) := by
  change finiteStateSpectralCovariance ((fieldIsoMap oneSpin).comp ((P.scalarCascade obs).edge i)) σ τ = _
  rw [fieldIso_covariance]
  change finiteStateSpectralCovariance (coordinateMap scalarFeature (fun _ => P.scalarAmplitude i)) (oneSpin.symm σ) (oneSpin.symm τ) = _
  rw [coordinate_covariance]
  simp only [Finset.univ_unique,Finset.sum_singleton,oneSpin_symm_apply,scalarFeature,scalarAmplitude]
  rw [Real.sq_sqrt (P.variance_nonneg false i (.inl (Fin.last n)))]

theorem nativeScalarScheme (obs : X → Bool → ℝ) (hc : 0 < P.scalarRate) :
    NativeScheme (P.scalarAsConfig obs) (P.nativeScalar hc) P.scalarScheme where
  first_zero := P.scalarScheme_first_zero
  energy_zero := rfl
  virtual_edge := P.scalar_edge_zero obs 0 (by simp [variance,P.level_one])
  mass_eq j hj := by
    change vectorRootInterpolationMass P.scheme P.floor j = anisotropicSchemeMass P.scalarScheme j
    rw [vectorRootInterpolationMass,ite_eq_left hj]
    rfl
  field_covariance j hj σ τ := by
    have hΔ : P.variance false (j+1) (.inl (Fin.last n)) =
        P.scalarRate * (P.scalarScheme.q (k+2-j)-P.scalarScheme.q (k+1-j)) := by
      have hj' : j+1 < P.rootIndex := by change j+1 < k+2; omega
      simp only [variance,hj',ite_true,and_self,level,scalarScheme]
      rw [show k+2-(j+1)=k+1-j by omega]
    calc
      _ = P.variance false (j+1) (.inl (Fin.last n))*Paper.spinSign (σ 0)*Paper.spinSign (τ 0) := by
        convert P.scalar_covariance obs (j+1) σ τ using 1
        congr 1
      _ = (P.scalarRate*(P.scalarScheme.q (k+2-j)-P.scalarScheme.q (k+1-j)))*
          (∑ i : Fin 1, Paper.spinSign (σ i)*Paper.spinSign (τ i)) := by rw [hΔ,Fin.sum_univ_one]; ring
      _ = _ := by
        symm
        convert anisotropicEdge_uniform_covariance (P.nativeScalar hc) P.scalarScheme j P.scalarRate
          (fun _ => rfl) hc.le hj σ τ using 1

theorem nativeScalar_root_raw (obs : X → Bool → ℝ) (hc : 0 < P.scalarRate) :
    finiteStateGaussianRawKernel (anisotropicRootEnergyMap (P.nativeScalar hc)) 0 =
      finiteStateGaussianRawKernel ((P.scalarAsConfig obs).edge (k+2)) 0 := by
  have hz : anisotropicRootEnergyMap (P.nativeScalar hc) = 0 := by
    ext z σ
    simp [anisotropicRootEnergyMap,anisotropicDisorderInjection_apply,anisotropicEnergyMap_apply,
      anisotropicTerminalLinear_apply,anisotropicHamiltonian,fieldDot,nativeScalar]
  rw [hz,P.scalar_edge_zero obs _ (by simp [variance]),finiteStateGaussianRawKernel_zero_input,
    finiteStateGaussianRawKernel_zero_input]

end
end SKSharp.Heat.SKRow.Schedule
