module
public import SKUpper.Definitions.Local.IV.CompleteShellPrice

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def ScalarNearCurvatureOn (D : Trial) (I : Set Level) (C v : ℝ) : Prop :=
  Continuous (scalarFullCDF D) ∧ IsIntervalPart I ∧ MeasurableSet I ∧
  ContinuousOn (rightCurvature D) (closure I) ∧
  eVariationOn (rightCurvature D) (closure I) < ⊤ ∧
  (∀ p ∈ closure I, |rightCurvature D p| +
    (eVariationOn (rightCurvature D) (closure I)).toReal ≤ C*v) ∧
  ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
    imageMultiplier D (y : ℝ) - imageMultiplier D (x : ℝ) =
      (∫ p in (x : ℝ)..(y : ℝ), rightCurvature D (projIcc 0 1 (by norm_num) p)) ∧
    scalarDisplacement D y - scalarDisplacement D x =
      ∫ p in (x : ℝ)..(y : ℝ), imageMultiplier D p - 1

def ScalarNearBandOn (D : Trial) (i : ℕ) (far C : ℝ) : Prop :=
  let I := scalarNearBand D i far
  let v := bandValue D.s i
  ScalarNearCurvatureOn D I C v ∧
  StrictMono (varianceMap D) ∧ Continuous (varianceMap D) ∧
  (∀ q : Level, (freeMeasure D) {q} = 0) ∧
  ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2*v ∧
  ∀ x ∈ closure I, ∀ y ∈ closure I, |(x : ℝ) - (y : ℝ)| ≤ C*v

structure VariationMesh where
  indices : Finset ℕ
  positions : Finset Level

def VariationMeshOn (D : Trial) (I : Set Level) (b : ℝ) (A : VariationMesh) : Prop :=
  (∀ j, j ∈ A.indices ↔ (variationCell D I b j).Nonempty) ∧
  (∀ j ∈ A.indices, MeasurableSet (variationCell D I b j) ∧
    IsIntervalPart (variationCell D I b j) ∧
    (eVariationOn (rightCurvature D) (variationCell D I b j)).toReal ≤ b/4) ∧
  (∀ p ∈ I, ∃! j, j ∈ A.indices ∧ p ∈ variationCell D I b j) ∧
  (∀ p, p ∈ A.positions ↔ ∃ j ∈ A.indices,
    lowerEnd (variationCell D I b j) p ∨ upperEnd (variationCell D I b j) p) ∧
  (∀ p ∈ I, ∀ j : ℕ, nearVariation D I p = (j : ℝ)*(b/4) →
    p ∈ variationCell D I b j) ∧
  (I = ∅ → A.indices = ∅ ∧ A.positions = ∅) ∧
  ∀ p, I = {p} → A.indices = {0} ∧ A.positions = {p}

def variationCellHits (D : Trial) (I : Set Level) (b : ℝ) (j : ℕ) : Prop :=
  ∃ p ∈ variationCell D I b j, b ≤ |rightCurvature D p| ∧ |rightCurvature D p| ≤ 2*b

def variationLeg (D : Trial) (cell : Set Level) (positive : Bool) : Set Level :=
  cell ∩ {p | if positive then 0 ≤ imageMultiplier D (p : ℝ) - 1
                         else imageMultiplier D (p : ℝ) - 1 < 0}

def CurvatureLegOn (D : Trial) (cell : Set Level) (b : ℝ) : Prop :=
  let L := variationLeg D cell false
  let R := variationLeg D cell true
  L ∪ R = cell ∧ Disjoint L R ∧
  (∀ L' ∈ ({L,R} : Set (Set Level)), MeasurableSet L' ∧ IsIntervalPart L' ∧
    ∀ x ∈ L', ∀ y ∈ L', x ≤ y →
      (3*b/8)*((y : ℝ)-(x : ℝ))^2 ≤ |scalarDisplacement D y - scalarDisplacement D x|) ∧
  AntitoneOn (scalarDisplacement D) L ∧ MonotoneOn (scalarDisplacement D) R

def variationLegBalanceHull (D : Trial) (P : Level → ℝ) (leg : Set Level) (η : ℝ) : Set Level :=
  let A := {p ∈ leg | |scalarDisplacement D p - P p| ≤ η}
  if A = ∅ then ∅ else Icc (sInf A) (sSup A)

def scalarPrimitiveOscillation (P : Level → ℝ) (A : Set Level) : ℝ :=
  sSup ({0} ∪ {r | ∃ x ∈ A, ∃ y ∈ A, r = |P x - P y|})

structure CurvatureMesh where
  baseIndices : Finset ℕ
  activeHeights : Finset ℕ
  higherIndices : Finset (ℕ × ℕ)
  positions : Finset Level

def CurvatureMeshOn (D : Trial) (I : Set Level) (H v C : ℝ) (A : CurvatureMesh) : Prop :=
  let b := fun j : ℕ => (2 : ℝ)^j*H
  (∀ j, j ∈ A.baseIndices ↔ (variationCell D I H j).Nonempty) ∧
  (∀ j, j ∈ A.activeHeights ↔ (testedVariationUnion D I (b j)).Nonempty) ∧
  (∀ ij, ij ∈ A.higherIndices ↔ 1 ≤ ij.1 ∧ ij.1 ∈ A.activeHeights ∧
    (variationCell D I (b ij.1) ij.2).Nonempty) ∧
  (∀ p, p ∈ A.positions ↔
    (∃ j ∈ A.baseIndices, lowerEnd (variationCell D I H j) p ∨ upperEnd (variationCell D I H j) p) ∨
    (∃ ij ∈ A.higherIndices,
      lowerEnd (variationCell D I (b ij.1) ij.2) p ∨ upperEnd (variationCell D I (b ij.1) ij.2) p)) ∧
  (∀ p ∈ I, ∃! j, j ∈ A.baseIndices ∧ p ∈ variationCell D I H j) ∧
  (∀ h ∈ A.activeHeights, 1 ≤ h → ∀ p ∈ I,
    ∃! j, (h,j) ∈ A.higherIndices ∧ p ∈ variationCell D I (b h) j) ∧
  (∀ h ∈ A.activeHeights, b h ≤ C*v) ∧
  (A.positions.card : ℝ) ≤ C*(1+v/H) ∧
  (I = ∅ → A.baseIndices = ∅ ∧ A.activeHeights = ∅ ∧ A.higherIndices = ∅ ∧ A.positions = ∅) ∧
  ∀ p, I = {p} → A.baseIndices = {0} ∧ A.positions = {p}

def nearMismatchTolerance (D : Trial) (tag : TrialClass) : ℝ :=
  match tag with
  | .hard => hardRadius D.N D.ρ
  | _ => rampWeight D.N

end SKUpper
