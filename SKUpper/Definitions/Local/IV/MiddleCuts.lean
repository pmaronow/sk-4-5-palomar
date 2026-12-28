module
public import SKUpper.Definitions.Local.IV.CutGeometry
public import SKUpper.Definitions.Local.IV.CompleteShellPrice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical

namespace SKUpper

def middleCutFamily (D : Trial) (K : Constants D.β) : ℕ → CutData :=
  bandCutFamily D K true

def MiddleCutFamilyOn (D : Trial) (K : Constants D.β) (cuts : ℕ → CutData) : Prop :=
  ∀ i ∈ cutBandIndices D.s, ∃ S : BandCutSources, BandCutsOn D K i true (cuts i) S

def MiddleCutBandBounds (D : Trial) (K : Constants D.β) (cuts : ℕ → CutData) (B : ℝ) : Prop :=
  Continuous (fun q : Level => cdf D q) ∧ NullSingletonClass (freeMeasure D) ∧
  (∀ i, i ∈ cutBandIndices D.s ↔ bandValue D.s i ≤ 1) ∧
  ((cutBandIndices D.s).card : ℝ) ≤ B*logSize D.N ∧
  (∀ i ∈ cutBandIndices D.s,
    BandCutSurvivorsOn D K i true (cuts i) B ∧ BandCutCounts D i (cuts i) B ∧
    BandCutHullsOn D i (cuts i) B)

def MiddlePhysicalStripOn (D : Trial) (K : Constants D.β) (i : ℕ) : Prop :=
  let v := bandValue D.s i
  let μ := (freeMeasure D).restrict (hardNear D i K.far \ middleNear D i K.far)
  let δ := fun q : Level => expectedSelfOverlap D q - (q : ℝ)
  Integrable (fun q => (δ q)^2) μ ∧
  D.ρ * integratedVariance D μ ≤ D.ρ * μ.real univ ∧
  D.ρ * μ.real univ ≤ (D.ρ/(K.far*v)^2) * (∫ q, (δ q)^2 ∂μ) ∧
  (D.ρ/(K.far*v)^2) * (∫ q, (δ q)^2 ∂μ) ≤ D.ρ*(rampWeight D.N)^2/(K.far*v)^2

def MiddleCutBudgetOn (D : Trial) (cuts : ℕ → CutData) (C k : ℝ) : Prop :=
  (∀ i ∈ cutBandIndices D.s, Integrable
    (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) (cutOmitted D (cuts i))) ∧
  D.ρ * (∑ i ∈ cutBandIndices D.s, integratedVariance D (cutOmitted D (cuts i))) ≤
    C * logSize D.N ^ k * pressureBudget D.N * (1+defectRatio D ^ (2/3 : ℝ)) ∧
  (∃ P : Level → ℝ, ScalarNearStationarityOn D P C k) ∧
  paddedDefect D ≤ C * logSize D.N ^ k * baseDefect D.N D.β D.ρ

end SKUpper
