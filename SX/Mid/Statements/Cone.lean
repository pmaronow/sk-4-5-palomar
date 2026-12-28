module
public import SX.Mid.Statements.Band

@[expose] public section

open MeasureTheory SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section
open UpperFlank

structure MidConeIntegrals (D : Trial) (b : ℝ) (π : Measure (Level × Level)) : Prop where
  inner : ∀ z : Level × Level, Integrable
    (fun x => (max (|centeredSelf D z.1 x| - 2*|centeredSelf D z.2 x| - b) 0)^2)
    (physicalLaw D)
  measurable : Measurable (actualConeAt D b)
  outer : Integrable (actualConeAt D b) π

def MidConeIntegralsStatement : Prop :=
  ∀ (D : Trial) (b : ℝ), 0 ≤ b → ∀ π : Measure (Level × Level),
    IsFiniteMeasure π → MidConeIntegrals D b π

def MidConeCostStatement : Prop :=
  ∀ β far : ℝ, 1 < β → 0 < far →
    let c := 512*(1+Real.log (1+β^2))*(5+4*(3*far))
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁, ∀ L : ℝ, 1 ≤ L →
      1 + Real.sqrt (2*c)*L ≤ R*L^R

structure MidConeData (D : Trial) (i : ℕ) (R : ℝ) (π : Measure (Level × Level)) : Prop where
  integrals : MidConeIntegrals D (nativeNearHeight D) π
  bound :
    let A := D.ρ/hardStart D.N
    let H := rankWidth (radius D.N) A
    let B := nativeNearHeight D
    let M := clockMass D.N D.β D.ρ
    B/M + H*Real.sqrt (bandValue D.s i * actualCone D B π/M) ≤
      R*logSize D.N^R*(pressureBudget D.N*A^(-(1/100:ℝ)))

def MidConeStatement : Prop :=
  ∀ β far : ℝ, 1 < β → 0 < far →
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁, ∀ (D : Trial) (i : ℕ) (Creg : ℝ),
      D.β = β → lateNativeTime D → bandValue D.s i ≤ 1 →
      MidPhysicalData D far Creg → MidBandData D i far Creg →
      ∀ π : Measure (Level × Level), IsFiniteMeasure π →
        π.map Prod.fst ≤ (2:ℝ≥0∞) • ((freeMeasure D).restrict (nativeLongKeep D i far)) →
        MidConeData D i R π

end
end SKSharp
