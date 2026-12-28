module
public import SKUpper.Definitions.Local.IV.CutGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

def heightTestUnion (D : Trial) (I : Set Level) (H : ℝ) : Set Level :=
  {p ∈ I \ curvatureSelection D I H | ∃ G, SelectedHeightComponent D I G ∧ p ∈ G}

def HeightBandGeometryOn (D : Trial) (I : Set Level) (v C : ℝ) : Prop :=
  IsIntervalPart I ∧
  ContinuousOn (fun p : Level => imageMultiplier D p) (closure I) ∧
  cutHullWidth ((fun p : Level => (p : ℝ)) '' I) ≤ C*v ∧
  eVariationOn (rightCurvature D) (closure I) < ⊤ ∧
  (eVariationOn (rightCurvature D) (closure I)).toReal ≤ C*v ∧
  ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
    let w := fun p : ℝ => rightCurvature D (projIcc 0 1 (by norm_num) p)
    IntervalIntegrable w volume (x : ℝ) (y : ℝ) ∧
    imageMultiplier D y - imageMultiplier D x = ∫ p in (x : ℝ)..(y : ℝ), w p

def HeightComponentsOn (D : Trial) (I : Set Level) (v C : ℝ)
    (components : List (Set Level)) : Prop :=
  components.Nodup ∧ (∀ G, G ∈ components ↔ SelectedHeightComponent D I G) ∧
  (∀ G ∈ components, MeasurableSet G ∧ IsIntervalPart G ∧ G ⊆ I) ∧
  (∀ G ∈ components, ∀ G' ∈ components, G ≠ G' → Disjoint G G') ∧
  (∀ G ∈ components, ∀ G' ∈ components, ∀ p,
    (lowerEnd I p ∧ p ∈ closure G ∧ p ∈ closure G' ∨
      upperEnd I p ∧ p ∈ closure G ∧ p ∈ closure G') → G = G') ∧
  (components.length : ℝ) ≤ C*(1+v/Real.sqrt D.ρ)

def HeightBaseCellsOn (D : Trial) (I : Set Level) (H v C : ℝ)
    (base : List ℕ) : Prop :=
  base.Nodup ∧ (∀ j, j ∈ base ↔ variationCell D I H j ≠ ∅) ∧
  (∀ j ∈ base, MeasurableSet (variationCell D I H j) ∧
    IsIntervalPart (variationCell D I H j)) ∧
  listedParts (base.map (variationCell D I H)) = I ∧
  (base.length : ℝ) ≤ C*(1+v/H)

structure HeightOverlay where
  positions : Finset Level
  parts : List (Set Level)
  owner : Level → Option ℕ
  testedParts : List (Set Level)

def HeightOverlayOn (D : Trial) (I : Set Level) (H v C : ℝ) (base : List ℕ)
    (components : List (Set Level)) (overlay : HeightOverlay) : Prop :=
  let generators := (base.map (variationCell D I H)) ++ components
  (∀ p, p ∈ overlay.positions ↔ ∃ G ∈ generators, lowerEnd G p ∨ upperEnd G p) ∧
  OwnedRefinement I generators overlay.positions overlay.parts overlay.owner (fun _ => true) ∧
  (∀ A ∈ overlay.parts, MeasurableSet A ∧ (A ⊆ heightTestUnion D I H ∨ Disjoint A (heightTestUnion D I H))) ∧
  overlay.testedParts = overlay.parts.filter (fun A => decide (A ⊆ heightTestUnion D I H)) ∧
  listedParts overlay.testedParts = heightTestUnion D I H ∧
  (overlay.positions.card : ℝ) ≤ C*(1+v/H+v/Real.sqrt D.ρ) ∧
  (overlay.parts.length : ℝ) ≤ C*(1+v/H+v/Real.sqrt D.ρ) ∧
  ∀ p ∈ I \ (curvatureSelection D I H ∪ heightTestUnion D I H),
    imageMultiplier D p - 1 < D.ρ/4

end SKUpper
