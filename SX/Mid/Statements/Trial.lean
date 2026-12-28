module
public import SX.Mid.Interface

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

structure MidPhysicalData (D : Trial) (far Creg : ℝ) : Prop where
  time : hardStart D.N ≤ D.ρ ∧ D.ρ ≤ stableStart D.N ∧ D.ρ ≤ 1/2
  floor_eq : D.s = scheduledFloor D.N D.β
  clock : VarianceClockGeometry D
  mass : VarianceClockMassTransport D
  moment : MomentTrial D
  regular : ∀ i : ℕ, ScalarNearBandOn D i far Creg

structure MidBudgetData (D : Trial) (C : ℝ) : Prop where
  defect : paddedDefect D ≤ C * clockMass D.N D.β D.ρ ^ (-(2/3:ℝ))
  width : comparisonWidth D .middle 1 1 ≤
    C * logSize D.N * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ))

structure MidCutData (D : Trial) (i : ℕ) (far : ℝ) : Prop where
  measurable : MeasurableSet (nativeNearDeleted D i far)
  retained : ∀ q ∈ nativeNearRetained D i far,
    |rightCurvature D (varianceMap D q)| ≤ 2*nativeNearHeight D ∧
    |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4

def MidPhysicalStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ Creg : ℝ, 0 < Creg ∧
    ∀ (D : Trial) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) .middle →
      MidPhysicalData D K.far Creg

def MidReleaseStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ C : ℝ, 1 ≤ C ∧
    (∀ (D : Trial) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) .middle →
      MidBudgetData D C) ∧
    ∀ᶠ n : ℕ in atTop, ∀ D : Trial, D.N = n → ∀ hDB : D.β = β,
      SectionFive D (hDB.symm ▸ K) .middle →
      ∀ i : ℕ, (D.ρ/hardStart n)^(-(501/500:ℝ)) ≤ bandValue D.s i →
        MidCutData D i K.far

def MidScalesStatement : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ D : Trial, D.N = n → lateNativeTime D →
    let A := D.ρ/hardStart n
    logSize n ≤ A ∧ ∀ i ∈ nativeHighBandIndices D A,
      A^(-(501/500:ℝ)) ≤ bandValue D.s i ∧ bandValue D.s i ≤ 1

structure MidNativeData (D : Trial) (far Creg C : ℝ) : Prop where
  physical : MidPhysicalData D far Creg
  budget : MidBudgetData D C
  log_le : logSize D.N ≤ D.ρ/hardStart D.N
  band : let A := D.ρ/hardStart D.N
         ∀ i ∈ nativeHighBandIndices D A,
           (A^(-(501/500:ℝ)) ≤ bandValue D.s i ∧ bandValue D.s i ≤ 1) ∧
           MidCutData D i far

def MidNativeStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ Creg C : ℝ, 0 < Creg ∧ 1 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∀ D : Trial, D.N = n → ∀ hDB : D.β = β,
      SectionFive D (hDB.symm ▸ K) .middle → lateNativeTime D →
        MidNativeData D K.far Creg C

end
end SKSharp
