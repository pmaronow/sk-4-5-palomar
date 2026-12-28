module
public import SKUpper.Statements.II.DepartureProjectionParts
public import SKUpper.Marked.ReceivingV2

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators

namespace SKUpper

def DepartureGrid.representative (G : DepartureGrid) (j : ℕ) : Level :=
  G.time ⟨min j G.last, Nat.lt_succ_of_le (min_le_right j G.last)⟩

def DepartureGridChronologyV2Statement : Prop :=
  ∀ (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Level m) (Z : Ω → ℝ) (G : DepartureGrid)
    (d : I → Level), Measurable d →
    let selector := fun i j => chronologicalBlock ((G.select (d i)).val + 1) j
    let f := fun x n => P[Z | F (G.representative n)] x
    (∀ i x, (∑ j ∈ Finset.range (Nat.log2 (G.last + 1) + 1),
       match selector i j with
       | none => 0
       | some b => chronologyIncrementV2 (f x) j b) =
      P[Z | F (G.time (G.select (d i)))] x) ∧
    ∀ j, (∀ b : ℕ, MeasurableSet {i | selector i j = some b}) ∧
      Pairwise (fun b c : ℕ => Disjoint {i | selector i j = some b} {i | selector i j = some c}) ∧
      ∀ i b, selector i j = some b → b * 2 ^ (j + 1) + 2 ^ j ≤ G.last + 1

def DepartureProjectionDepartureSquareSumV2Statement : Prop :=
  DepartureGridChronologyV2Statement →
  ∀ (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Level m), UsualProjectionFiltration P F →
    ∀ (A : I → Ω → ℝ) (R Amax : ℝ), Measurable (Function.uncurry A) →
    0 ≤ Amax → (∀ i, ∀ᵐ x ∂P, |A i x| ≤ Amax) → MaskedPinBound μ P A R →
    ∀ (Z : Ω → ℝ) (B ε : ℝ), Measurable Z →
    0 ≤ B → (∀ᵐ x ∂P, |Z x| ≤ B) → 0 < ε → ε ≤ 1 →
    ∀ (V : Level → Ω → ℝ),
      Measurable (Function.uncurry V) → (∀ q x, |V q x| ≤ B) →
      (∀ q, V q =ᵐ[P] P[Z | F q]) →
      ∃ G, DepartureGridOn P F Z ε B G ∧
        ∀ (d : I → Level), Measurable d →
          DepartureEstimateOn μ P A V d
            ((Nat.log2 (G.last + 1) + 1 : ℕ) * R * lpNorm Z 2 P +
              ε * Amax * B * μ.real univ)

def DepartureProjectionV2Statement : Prop :=
  DepartureProjectionJointTerminalVersionStatement ∧
    DepartureGridChronologyV2Statement ∧ DepartureProjectionDepartureSquareSumV2Statement

end SKUpper
