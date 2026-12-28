module
public import SKUpper.Statements.III.PhysicalColumnKernels

@[expose] public section
noncomputable section
open MeasureTheory Set Filter QuantitativePaper
namespace SKUpper

def columnDirectionWindow : Set ℝ := Metric.ball 0 1

structure ColumnBoundedDirectionalJet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u u₁ u₂ : ℝ → Ω → ℝ) : Prop where
  measurable_value : ∀ t ∈ columnDirectionWindow, AEStronglyMeasurable (u t) P
  measurable_first : ∀ t ∈ columnDirectionWindow, AEStronglyMeasurable (u₁ t) P
  measurable_second : ∀ t ∈ columnDirectionWindow, AEStronglyMeasurable (u₂ t) P
  first : ∀ t ∈ columnDirectionWindow, ∀ z, HasDerivAt (fun s => u s z) (u₁ t z) t
  second : ∀ t ∈ columnDirectionWindow, ∀ z, HasDerivAt (fun s => u₁ s z) (u₂ t z) t
  bounded : ∃ C ≥ 0, ∀ t ∈ columnDirectionWindow, ∀ z,
    ‖u t z‖ ≤ C ∧ ‖u₁ t z‖ ≤ C ∧ ‖u₂ t z‖ ≤ C

def columnStemActiveDirection (D : Trial) (p : Level) (i : Fin D.N)
    (t : ℝ) (z : ColumnStemSample D) : ℝ :=
  columnActiveConditional D p (columnDirection i t) z

def columnStemLogDirection (D : Trial) (p : Level) (i : Fin D.N)
    (t : ℝ) (z : ColumnStemSample D) : ℝ :=
  columnStemLogDensity D p (columnDirection i t) z

def columnStemProtectedZero (D : Trial) (q : Level) (z : ColumnStemSample D) : ℝ :=
  columnProtectedConditional D 0 z.1 q (edgeField (columnRow D 0) 0 0 z.2 q)

def ColumnCommonActiveJetV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p : Level, p ∈ physicalInterior → ∀ i : Fin D.N,
      let f := columnStemActiveDirection D p i
      let f₁ := fun t z => deriv (fun s => f s z) t
      let f₂ := fun t z => deriv (fun s => f₁ s z) t
      ColumnBoundedDirectionalJet (columnStemLaw D 0 p) f f₁ f₂

def ColumnCommonStemLogJetV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p : Level, p ∈ physicalInterior → ∀ i : Fin D.N,
      let P := columnStemLaw D 0 p
      let L := columnStemLogDirection D p i
      let A := fun t z => deriv (fun s => L s z) t
      let C := fun t z => deriv (fun s => A s z) t
      (∀ t ∈ columnDirectionWindow, AEStronglyMeasurable (A t) P ∧
        AEStronglyMeasurable (C t) P) ∧
      (∀ t ∈ columnDirectionWindow, ∀ z, HasDerivAt (fun s => L s z) (A t z) t ∧
        HasDerivAt (fun s => A s z) (C t z) t) ∧
      ∃ B ≥ 0, ∀ t ∈ columnDirectionWindow, ∀ z, ‖A t z‖ ≤ B ∧ ‖C t z‖ ≤ B

def ColumnCommonProtectedReflectionV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, p ∈ physicalInterior → q ∈ physicalInterior → q ≤ p →
      let H := columnStemProtectedZero D q
      AEStronglyMeasurable H (columnStemLaw D 0 p) ∧ (∃ B ≥ 0, ∀ z, ‖H z‖ ≤ B) ∧
      ∀ (i : Fin D.N) t, t ∈ columnDirectionWindow →
        (∫ z, H z ∂columnStemLaw D (columnDirection i (-t)) p) =
          ∫ z, H z ∂columnStemLaw D (columnDirection i t) p

end SKUpper
