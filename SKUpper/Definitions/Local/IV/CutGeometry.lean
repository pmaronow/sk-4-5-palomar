module
public import SKUpper.Definitions.Selection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

def cutHullWidth (s : Set ℝ) : ℝ :=
  if s = ∅ then 0 else sSup s - sInf s

def cutBandIndices (s : ℝ) : Finset ℕ :=
  Finset.range (⌊Real.logb 2 s⁻¹⌋₊ + 1)

def emptyBandCuts : CutData where
  domain := ∅
  retained := ∅
  retainedBorel := MeasurableSet.empty
  ambient := 0
  physicalHull := ∅
  meanHull := ∅
  nearPositions := ∅
  farPositions := ∅
  positions := ∅
  counted := ∅
  countedSubset := Finset.empty_subset _
  removed := []
  removedBorel := by simp
  nearGenerators := []
  farGenerators := []
  countedFarGenerators := []
  parts := []
  partsBorel := by simp
  rightAt := fun _ => true
  owner := fun _ => none

def bandCutFamily (D : Trial) (K : Constants D.β) (middle : Bool) : ℕ → CutData :=
  fun i =>
    if h : ∃ cuts S, BandCutsOn D K i middle cuts S then
      Classical.choose h
    else emptyBandCuts

def BandCutHullsOn (D : Trial) (i : ℕ) (cuts : CutData) (B : ℝ) : Prop :=
  let v := bandValue D.s i
  cutHullWidth cuts.physicalHull ≤ B*v ∧ cutHullWidth cuts.meanHull ≤ B*v

def BandCutCounts (D : Trial) (i : ℕ) (cuts : CutData) (B : ℝ) : Prop :=
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  (cuts.nearPositions.card : ℝ) ≤ B*(1+v/H+v/Real.sqrt D.ρ) ∧
  (cuts.farPositions.card : ℝ) ≤ B*logSize D.N

def BandCutSurvivorsOn (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (cuts : CutData) (B : ℝ) : Prop :=
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  let u := bandScale D.N D.ρ
  (v < u → cuts.retained = ∅) ∧
  ∀ q ∈ cuts.retained,
    q ∈ (if middle then middleNear D i K.far else hardNear D i K.far) ∧
    q ∈ freeSupport D ∧ q ∈ physicalInterior ∧ u ≤ v ∧
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ B*v ∧
    (q : ℝ) ≤ B*v ∧ (middle = false → v ≤ B*(q : ℝ)) ∧
    (varianceMap D q : ℝ) ≤ B*v ∧
    |rightCurvature D (varianceMap D q)| ≤ 2*H ∧
    |rightCurvature D (varianceMap D q)| ≤ B*v ∧
    3*D.ρ/4 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1

def BandCutSourceListsOn (D : Trial) (K : Constants D.β) (i : ℕ)
    (sources : BandCutSources) : Prop :=
  let I := scalarNearBand D i K.far
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  let u := bandScale D.N D.ρ
  sources.farIndices.Pairwise (fun m n => n < m) ∧
  sources.baseIndices.Nodup ∧ sources.higherIndices.Nodup ∧ sources.heightComponents.Nodup ∧
  (∀ m, m ∈ sources.farIndices ↔ farMeshShell D i m K.far ≠ ∅) ∧
  (∀ j, j ∈ sources.baseIndices ↔ u ≤ v ∧ variationCell D I H j ≠ ∅) ∧
  (∀ ij, ij ∈ sources.higherIndices ↔ u ≤ v ∧ 1 ≤ ij.1 ∧
    variationCell D I ((2:ℝ)^ij.1*H) ij.2 ≠ ∅ ∧
    testedVariationUnion D I ((2:ℝ)^ij.1*H) ≠ ∅) ∧
  (∀ G, G ∈ sources.heightComponents ↔ u ≤ v ∧ SelectedHeightComponent D I G) ∧
  (u ≤ v → ∀ p ∈ closure I, eVariationOn (rightCurvature D)
    {x : Level | sInf {y : ℝ | ∃ q ∈ I, (q : ℝ) = y} ≤ (x : ℝ) ∧ x ≤ p} < ⊤) ∧
  (∀ j ∈ sources.baseIndices, MeasurableSet (variationCell D I H j) ∧
    IsIntervalPart (variationCell D I H j)) ∧
  (∀ ij ∈ sources.higherIndices, MeasurableSet (variationCell D I ((2:ℝ)^ij.1*H) ij.2) ∧
    IsIntervalPart (variationCell D I ((2:ℝ)^ij.1*H) ij.2)) ∧
  ∀ G ∈ sources.heightComponents, MeasurableSet G ∧ IsIntervalPart G

end SKUpper
