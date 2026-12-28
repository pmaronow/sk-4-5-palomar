module
public import SX.Short.Tests.Ties
public import SX.Short.Statements.TwigTargets

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape

def ShortTieScalarBorelStatement : Prop :=
  ∀ (X : Type) (D : Trial), VarianceClockGeometry D →
  ∀ (q : Level) (keep : X → Bool) (z : ℝ),
    let S := fun U : CompactTree X =>
      maskedScalarTree (siteScalarBeta D) (imageProfile D) (varianceMap D q) keep
        (U.retimeClocks (varianceMap D)) z
    TreeTestMeasurable (fun (_ : Unit) => S) ∧ ∀ U, |S U| ≤ 1

def ShortTieFrozenStatement : Prop :=
  ∀ (X : Type) (D : Trial), (∀ q, freeMeasure D {q} = 0) →
  ∀ (q : Level) (old x y : X) (J : Set Level), MeasurableSet J →
  ∀ (S F : CompactTree X → ℝ) (f B G : ℝ), 0 ≤ B → 0 ≤ G →
    TreeTestMeasurable (fun (_ : Unit) => S) → (∀ U, |S U| ≤ 1) →
    (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y] S ∈ Icc 0 (cdf D q) →
    TreeTestMeasurable (fun (_ : Unit) => F) → (∀ U, |F U-f| ≤ B) →
    (∀ U, U.windowForks J = 0 → |F U-f| ≤ G) →
      |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
        (fun U => F U*S U)| ≤ 20000*B*(freeMeasure D).real J+10000*G+ |f| *cdf D q

def ShortTiePhysicalStatement : Prop :=
  ∀ (X : Type) (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (q p b : Level) (u v H L : ℝ), q ≤ p → q < b → 0 < u → 0 < v →
    u ≤ (b:ℝ)-(q:ℝ) → v ≤ cdf D q →
    expectedSelfOverlap D p - expectedSelfOverlap D q ≤ H → 0 ≤ L →
  ∀ (old x y : X),
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    let T := 8*physicalThermalSquare D q+2*R
    let F := sameChildPhysical D q p b old x y (clippedExteriorWeight D L q)
    let f := frozenExteriorPayoff D q p b (clippedExteriorWeight D L q)
    0 ≤ T ∧ TreeTestMeasurable (fun (_ : Unit) => F) ∧ |f| ≤ 2*L*T ∧
    (∀ U, |F U-f| ≤ 2*(2*L)*T) ∧
    (∀ U, U.windowForks (Ioc q b) = 0 → |F U-f| ≤ 2*(2*L)*Real.sqrt R*Real.sqrt T)

end
end SKSharp
