module
public import SKUpper.Statements.III.CompensatedSourceParts

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def PositiveFullOverlapMomentStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∀ (l r : ℕ), 0 < l → 1 ≤ r → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → sourceTestDomain D K tag →
  ∀ (H : HistoryTree l) (i j : Fin l) (color : Fin 2) (ζ : SourceParameters) (b : ℝ),
    let η := sourceAxis (fun _ => 0) color 1
    let rest := fun σ : Fin l → SourceSpin D => |sourceRestOverlap D (σ i) (σ j) - b|^r
    let full := fun σ : Fin l → SourceSpin D => |sourceFullOverlap D color (σ i) (σ j) - b|^r
    let u := originalTestValue D ζ H.original rest
    let v := originalTestValue D η H.original full
    u ≤ C * (v + (D.N : ℝ)⁻¹^r) ∧ v ≤ C * (u + (D.N : ℝ)⁻¹^r)

def RawPositiveComparisonStatement : Prop :=
  CompensatedSourcePositiveTreeComparisonStatement ∧ PositiveFullOverlapMomentStatement

end SKUpper
