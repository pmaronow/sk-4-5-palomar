module
public import SKUpper.Definitions.Local.IV.HeightCuts
public import SKUpper.Geometry.Ownership

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace SKUpper

def HeightOverlayOnV2 (D : Trial) (I : Set Level) (H v C : ℝ) (base : List ℕ)
    (components : List (Set Level)) (overlay : HeightOverlay) : Prop :=
  let generators := base.map (variationCell D I H) ++ components
  (∀ p, p ∈ overlay.positions ↔ ∃ G ∈ generators, lowerEnd G p ∨ upperEnd G p) ∧
  Geometry.OwnedRefinementV2 I generators overlay.positions overlay.parts overlay.owner
    (fun _ => true) ∧
  (∀ A ∈ overlay.parts, MeasurableSet A ∧
    (A ⊆ heightTestUnion D I H ∨ Disjoint A (heightTestUnion D I H))) ∧
  overlay.testedParts = overlay.parts.filter (fun A => decide (A ⊆ heightTestUnion D I H)) ∧
  listedParts overlay.testedParts = heightTestUnion D I H ∧
  (overlay.positions.card : ℝ) ≤ C * (1 + v / H + v / Real.sqrt D.ρ) ∧
  (overlay.parts.length : ℝ) ≤ C * (1 + v / H + v / Real.sqrt D.ρ) ∧
  ∀ p ∈ I \ (curvatureSelection D I H ∪ heightTestUnion D I H),
    imageMultiplier D p - 1 < D.ρ / 4

end SKUpper
