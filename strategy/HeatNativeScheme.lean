module
public import HeatGridTreeLaw
public import HeatStateIso
public import QuantitativeFollowup.AnisotropicRecordedProfileFiniteTree

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon SpinGlass.AT SpinGlass.Targets QuantitativePaper QuantitativeFollowup

variable {n k : ℕ}

def schemeClock (s : RSBScheme k) : ℕ → ClockLevel
  | 0 => 1
  | j+1 => anisotropicFiniteMeshNode s (k+2-j)

theorem schemeClock_antitone (s : RSBScheme k) : Antitone (schemeClock s) := by
  intro i j hij
  cases i with
  | zero => exact (schemeClock s j).property.2
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      change anisotropicFiniteMeshNode s (k+2-j) ≤ anisotropicFiniteMeshNode s (k+2-i)
      change (anisotropicFiniteMeshNode s (k+2-j) : ℝ) ≤ (anisotropicFiniteMeshNode s (k+2-i) : ℝ)
      rw [anisotropicFiniteMeshNode_coe _ _ (by omega),anisotropicFiniteMeshNode_coe _ _ (by omega)]
      exact s.q_mono' _ (by omega) _ (by omega)

theorem schemeClock_one (s : RSBScheme k) : schemeClock s 1 = 1 :=
  Subtype.ext ((anisotropicFiniteMeshNode_coe s (k+2) le_rfl).trans s.q_top)

theorem schemeClock_root (s : RSBScheme k) (h0 : s.q 1 = 0) : schemeClock s (k+2) = 0 := by
  apply Subtype.ext
  change (anisotropicFiniteMeshNode s (k+2-(k+1)) : ℝ) = 0
  rw [show k+2-(k+1)=1 by omega,anisotropicFiniteMeshNode_coe s 1 (by omega),h0]

abbrev anisotropicEdge (D : AnisotropicSpinModel n) (s : RSBScheme k) (j : ℕ) :=
  (anisotropicEnergyMap D).comp (anisotropicSchemeInput D s j)

abbrev anisotropicEnergyPotential (D : AnisotropicSpinModel n) (s : RSBScheme k) :=
  finiteStateGaussianTerminalCascade (fun _ : Configuration n => 0) (anisotropicSchemeMass s) (anisotropicEdge D s)

variable {I X : Type} [Fintype I]

structure NativeScheme (d : Cascade (Configuration n) I X) (D : AnisotropicSpinModel n) (s : RSBScheme k) where
  first_zero : s.q 1 = 0
  energy_zero : d.energy = 0
  virtual_edge : d.edge 0 = 0
  mass_eq : ∀ j, j < k+1 → d.mass (j+1) = anisotropicSchemeMass s j
  field_covariance : ∀ j, j < k+1 → ∀ σ τ,
    finiteStateSpectralCovariance (d.edge (j+1)) σ τ =
      finiteStateSpectralCovariance (anisotropicEdge D s j) σ τ

namespace NativeScheme

variable {d : Cascade (Configuration n) I X} {D : AnisotropicSpinModel n} {s : RSBScheme k} (M : NativeScheme d D s)

include M

theorem potential {j : ℕ} (hj : j ≤ k+1) :
    d.potential (j+1) = anisotropicEnergyPotential D s j := by
  induction j with
  | zero =>
    have he : d.potential (0+1) = d.potential 0 :=
      finiteStateGaussianTerminalCascade_zero_step _ _ _ 0 M.virtual_edge
    rw [he]
    change gtStateLogPartition d.energy = gtStateLogPartition (fun _ : Configuration n => 0)
    rw [M.energy_zero]
    rfl
  | succ j ih =>
    rw [show d.potential (j+1+1) =
        finiteStateGaussianStep (d.mass (j+1)) (d.edge (j+1)) (d.potential (j+1)) from rfl,ih (by omega),M.mass_eq j (by omega)]
    change finiteStateGaussianStep _ _ _ = finiteStateGaussianStep _ _ _
    funext H
    let a := anisotropicSchemeMass s j
    let F := anisotropicEnergyPotential D s j
    have ha : 0 < a := by
      change 0 < anisotropicSchemeMass s j
      rw [← M.mass_eq j (by omega)]
      exact d.mass_pos (j+1)
    have hF : Measurable F := (contDiff_one_finiteStateGaussianTerminalCascade _ _
      (anisotropicSchemeMass_nonneg s) _ j).continuous.measurable
    have he := average_eq_of_covariance (d.edge (j+1)) (anisotropicEdge D s j)
      (M.field_covariance j (by omega)) (fun Y => Real.exp (a*F Y)) ((measurable_const.mul hF).exp) H
    change OverlapPaper.sourceLogAverage _ a (fun z => F (H+d.edge (j+1) z)) =
      OverlapPaper.sourceLogAverage _ a (fun z => F (H+anisotropicEdge D s j z))
    simp only [OverlapPaper.sourceLogAverage,ite_eq_right ha.ne']
    exact congrArg (fun r : ℝ => Real.log r / a) he

theorem potential_root :
    anisotropicEnergyPotential D s (k+2) = d.potential (k+2) := by
  have he : anisotropicEdge D s (k+1) = 0 := by
    unfold anisotropicEdge anisotropicSchemeInput
    rw [show k+2-(k+1)=1 by omega,Nat.sub_self,M.first_zero,s.q_zero,sub_self,Real.sqrt_zero]
    ext z σ
    simp
  change finiteStateGaussianTerminalCascade _ _ (anisotropicEdge D s) (k+1+1) = _
  rw [finiteStateGaussianTerminalCascade_zero_step _ _ _ (k+1) he]
  change anisotropicEnergyPotential D s (k+1) = _
  rw [← M.potential (j := k+1) le_rfl]

theorem step_eq {j : ℕ} (hj : j < k+1) :
    d.step (j+1) = finiteStateGaussianCascadeKernel (anisotropicSchemeMass s) (anisotropicEdge D s)
      (gtStateLogPartition (fun _ : Configuration n => 0)) j := by
  ext H : 1
  have hm : Measurable (anisotropicEnergyPotential D s j) := (contDiff_one_finiteStateGaussianTerminalCascade _ _
      (anisotropicSchemeMass_nonneg s) _ j).continuous.measurable
  rw [d.step_apply]
  change _ = finiteStateGaussianStepKernel (anisotropicSchemeMass s j) (anisotropicEdge D s j)
    (anisotropicEnergyPotential D s j) H
  rw [finiteStateGaussianStepKernel_apply _ _ _ hm,M.mass_eq j hj,M.potential hj.le]
  unfold finiteStateGaussianStepLaw
  rw [finiteStateGaussianRawKernel_eq_of_spectral_covariance _ _ (M.field_covariance j hj)]

def comparison : GridTree.NativeComparison d D (Paper.parisiSchemeMeasure s) (schemeClock s) (k+2) where
  state := anisotropicObservationEnergy D
  state_measurable := measurable_anisotropicObservationEnergy D
  top := rfl
  antitone := schemeClock_antitone s
  terminal := by rw [M.energy_zero]; rfl
  step j hj := by
    cases j with
    | zero =>
      change (anisotropicObservationTransition D (Paper.parisiSchemeMeasure s) (schemeClock s 1) 1).map _ = _
      have hz : d.step 0 = Kernel.id :=
        finiteStateGaussianCascadeKernel_zero_step _ _ (fun i => (d.mass_pos i).le) _ 0 M.virtual_edge
      rw [schemeClock_one,anisotropicObservationTransition_same_time,hz]
      ext z A hA
      rw [Kernel.map_apply _ (measurable_anisotropicObservationEnergy D),Kernel.comap_apply,Kernel.id_apply,Kernel.id_apply,
        Measure.map_dirac' (measurable_anisotropicObservationEnergy D)]
    | succ j =>
      have hJ : j < k+1 := by omega
      have h := anisotropicObservationTransition_scheme_energy D s (k+1-j) (by omega)
      rw [show k+1-j+1=k+2-j by omega,show k+1-(k+1-j)=j by omega] at h
      rw [M.step_eq hJ]
      change (anisotropicObservationTransition D (Paper.parisiSchemeMeasure s) (anisotropicFiniteMeshNode s (k+2-(j+1)))
        (anisotropicFiniteMeshNode s (k+2-j))).map _ = _
      rwa [show k+2-(j+1)=k+1-j by omega]

theorem initial_map_raw (a : ℝ)
    (h : finiteStateGaussianRawKernel (anisotropicRootEnergyMap D) 0 = finiteStateGaussianRawKernel (d.edge (k+2)) 0) :
    (anisotropicObservationInitialLaw D (Paper.parisiSchemeMeasure s) a).map (anisotropicObservationEnergy D) =
      (finiteStateGaussianRawKernel (d.edge (k+2)) 0).tilted (fun H => a*d.potential (k+2) H) := by
  rw [anisotropicObservationInitialLaw_scheme_energy,anisotropicFiniteInitialLaw_energy,h]
  change ((finiteStateGaussianRawKernel (d.edge (k+2)) 0).tilted
    (fun H => a*anisotropicEnergyPotential D s (k+2) H)) = _
  rw [M.potential_root]

theorem initial_map (a : ℝ)
    (h : ∀ σ τ, finiteStateSpectralCovariance (anisotropicRootEnergyMap D) σ τ =
      finiteStateSpectralCovariance (d.edge (k+2)) σ τ) :
    (anisotropicObservationInitialLaw D (Paper.parisiSchemeMeasure s) a).map (anisotropicObservationEnergy D) =
      (finiteStateGaussianRawKernel (d.edge (k+2)) 0).tilted (fun H => a*d.potential (k+2) H) :=
  M.initial_map_raw a (finiteStateGaussianRawKernel_eq_of_spectral_covariance _ _ h _)

end NativeScheme
end
end SKSharp.Heat
