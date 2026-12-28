module
public import SKUpper.Definitions.Local.IV.CutGeometry
public import SKUpper.Definitions.Local.IV.CompleteShellPrice

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SKUpper

def HardCutFamilyOn (D : Trial) (K : Constants D.β) (cuts : ℕ → CutData) : Prop :=
  ∀ i ∈ cutBandIndices D.s, ∃ S : BandCutSources, BandCutsOn D K i false (cuts i) S

def hardCutFamily (D : Trial) (μ : Profile D.s) (K : Constants D.β) : ℕ → CutData := by
  classical
  exact if HardTrialAgainst D μ then bandCutFamily D K false else fun _ => emptyBandCuts

def HardCutBandBounds (D : Trial) (K : Constants D.β) (cuts : ℕ → CutData) (B : ℝ) : Prop :=
  Continuous (fun q : Level => cdf D q) ∧ NullSingletonClass (freeMeasure D) ∧
  (∀ i, i ∈ cutBandIndices D.s ↔ bandValue D.s i ≤ 1) ∧
  ((cutBandIndices D.s).card : ℝ) ≤ B*logSize D.N ∧
  ∀ i ∈ cutBandIndices D.s,
    BandCutSurvivorsOn D K i false (cuts i) B ∧
    BandCutCounts D i (cuts i) B ∧
    (bandScale D.N D.ρ ≤ bandValue D.s i → BandCutHullsOn D i (cuts i) B)

def HardCutBudgetOn (D : Trial) (cuts : ℕ → CutData) (C k : ℝ) : Prop :=
  let M := clockMass D.N D.β D.ρ
  let T := endpointWidth D.N
  let Q := varianceBudget D.N D.β D.ρ
  (∀ i ∈ cutBandIndices D.s, Integrable
    (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) (cutOmitted D (cuts i))) ∧
  (∑ i ∈ cutBandIndices D.s, integratedVariance D (cutOmitted D (cuts i))) ≤
    C * (logSize D.N)^k * (Q + (M*D.s)⁻¹ + (M*T)⁻¹) ∧
  ∃ P : Level → ℝ, ScalarNearStationarityOn D P C k

end SKUpper
