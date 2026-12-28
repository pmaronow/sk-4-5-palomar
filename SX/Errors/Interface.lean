module
public import SX.Move.Interface
public import MovingBothLater
public import HeatTwoFullPrice
public import EnergyThermalSignedWord
public import EnergyThermalUpperWord
public import EnergyThermalSpineSlot
public import KRetainedDoubleRoot
public import ShortMixedDoubleBound
public import HeatCubicHistoryScreen

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.CompactShape Heat.Spine Heat.Placement Heat.Sites Heat.MarkedNames Cavity

def JointGrowthStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ,
    ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 → D.β = β →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (j : ℕ) (x : JointTimes j),
    let Q := CompactRow.ofTrial D hm ht hc
    let T := jointTree x
    let B := (2:ℝ)^(C*(j+1)^2)
    T.leafCount = 2*(j+1) ∧ T.size = 3*j+3 ∧
    expansionFactor (scalarSpeed D) k T.leafCount ≤ B ∧
    ∀ E : ℝ, 0 ≤ E → siteBudget Q (freeMeasure D) k T.size E ≤ B*E

def JointProductStatement : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ p : ℕ, ∃ C : ℕ, ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (j : ℕ) (u v : Fin j → X → ℝ) (ε : ℝ), ε ∈ Icc (0:ℝ) 1 →
    let m := 2*(j+1)
    let F := fun x => ∏ i, u i x
    let G := fun x => ∏ i, v i x
    let B := (2:ℝ)^(C*(j+1)^2)
    (∀ i, Measurable (u i) ∧ Measurable (v i) ∧
      Integrable (fun x => |u i x|^m) μ ∧ (∫ x, |u i x|^m ∂μ) ≤ (K*(m:ℝ)^p)^m) →
    (∀ᵐ x ∂μ, ∀ i, |u i x - v i x| ≤ ε) →
    Integrable (fun x => (F x)^2) μ ∧ (∫ x, (F x)^2 ∂μ) ≤ B ∧
    Integrable (fun x => (F x-G x)^2) μ ∧ (∫ x, (F x-G x)^2 ∂μ) ≤ B*ε^2

def JointSlotsStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· ≤ ·),
    let S := comb (jointPast x.1)
    (forestShapeLabels S.sideShape).Nodup ∧
    ∀ i : Fin j, ∃ c : SidePairSlot x.2 (x.1 i) S,
      c.leftName = .inl (some i,false) ∧ c.rightName = .inl (some i,true) ∧
      ∀ (w : ℝ) (z : SideOutcome D.N S),
      c.charge D w z =
        (overlap D.N (readSideName D S z (.inl (some i,false)))
          (readSideName D S z (.inl (some i,true))) - expectedSelfOverlap D (x.1 i))/w

def TwoCurrentEstimate (scope : ℕ → Prop) (gain : Trial → Level → ℝ) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℕ,
    ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 → D.β = β →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ, scope j → ∀ pool : Labels, 2 ≤ pool.card → ∀ x ∈ jointDomain D j (· < ·),
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let Q := CompactRow.ofTrial D hm ht hc
    let p := x.2
    let H := jointSideAverage D x G
    let F := jointSideAverage D x (fun z => |G z|)
    |combTwoCurrent D ht.1 Q (none,false) (none,true) G (jointTree x) p pool -
      (blend D)^2/2 * rightCurvature D (varianceMap D p) *
        (∫ ω, H ω * (centeredSelf D p ω)^2 ∂Path.law D)| ≤
      (2:ℝ)^(C*(j+1)^2) * gain D p *
        (∫ ω, F ω * (Energy.V D p ω + 2*Path.covarianceForm D p (Path.x D p ω) ω) ∂Path.law D)

def TwoCurrentStatement : Prop :=
  TwoCurrentEstimate (fun _ => True) (fun _ _ => 1)

def SeedParityStatement : Prop :=
  TwoCurrentEstimate (fun j => j ≤ 1) (fun D p => cdf D p + (varianceMap D p : ℝ))

def ResidualPairingStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (f u v : X → ℝ) (A B : ℝ),
    AEStronglyMeasurable f χ → Moving.Majorant χ u A → Moving.Majorant χ v B →
    (∀ᵐ z ∂χ, 0 ≤ u z ∧ 0 ≤ v z ∧ f z^2 ≤ u z*v z) →
    Integrable f χ ∧ (∫ z, |f z| ∂χ) ≤ Real.sqrt (A*B)

def JointErrorsStatement : Prop :=
  JointGrowthStatement ∧ JointProductStatement ∧ JointSlotsStatement ∧
    TwoCurrentStatement ∧ SeedParityStatement ∧ ResidualPairingStatement

theorem errors_of_parts (g : JointGrowthStatement) (p : JointProductStatement)
    (s : JointSlotsStatement) (t : TwoCurrentStatement) (a : SeedParityStatement)
    (r : ResidualPairingStatement) : JointErrorsStatement := ⟨g,p,s,t,a,r⟩

end
end SKSharp
