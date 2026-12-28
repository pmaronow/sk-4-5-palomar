module
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section

open Set MeasureTheory SKUpper
open scoped Classical

namespace SKSharp
noncomputable section

def WeakClock (D : Trial) : Prop :=
  VarianceMapDomain D ∧ 0 < incidentVariance D ∧ 0 < scalarSpeed D ∧
  (∃ e : Level ≃ₜ Level, ∀ q, e q = varianceMap D q) ∧
  StrictMono (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 ∧
  (∀ p q : Level, p < q →
    fieldSpeed D.β D.ρ / scalarSpeed D * ((q : ℝ) - (p : ℝ)) ≤
      (varianceMap D q : ℝ) - (varianceMap D p : ℝ)) ∧
  (∀ q : Level, (varianceMap D q : ℝ) =
    (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D) ∧
  (∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D,
    |expectedSelfOverlap D q - expectedSelfOverlap D p| ≤
      scalarSpeed D / incidentVariance D * |(varianceMap D q : ℝ) - (varianceMap D p : ℝ)|) ∧
  (∀ q ∈ freeSupport D,
    extendedMean D q = expectedSelfOverlap D q ∧
    expectedSelfOverlap D q ≤ scalarSpeed D / incidentVariance D * (varianceMap D q : ℝ) ∧
    (varianceMap D q : ℝ) - (q : ℝ) =
      (incidentVariance D / scalarSpeed D) * (expectedSelfOverlap D q - (q : ℝ))) ∧
  scalarSpeed D / incidentVariance D ≤ 4

theorem WeakClock.of_upper {D : Trial} (h : VarianceClockGeometry D) : WeakClock D := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := h
  exact ⟨a,b,c,d,e,f,g,fun p q hq => (h p q hq).1,i⟩

instance {D : Trial} : Coe (VarianceClockGeometry D) (WeakClock D) := ⟨WeakClock.of_upper⟩

end
end SKSharp
