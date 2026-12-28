module
public import SX.Short.Tests.Fresh
public import HeatShiftPanelFixed
public import HeatCubicIntegratedBudget
public import UPhysicalRoot

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Cavity

abbrev shortFreeVariance (D : Trial) :=
  ∫ q, replicaVariance D q ∂freeMeasure D

def shortClippedFresh (D : Trial) (ht : 0 < D.ρ) {n j : ℕ} (Q : CompactRow n)
    (x : JointTimes j) (G : JointTest j D.N) (a : ℕ) (b : ℝ) : ℝ :=
  let L := pair (none,false) (none,true) (O := JointName j)
  let T := jointTree x
  let A := Finset.range a
  (Q.alpha/2)^a / (a.factorial : ℝ) *
    T.run (.ofFree D.s (freeMeasure D)) 0 (tags marks A) (fun U =>
      if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ (List.ofFn x.1 ++ [x.2])
      then scalarFactor Q D.profile.val L A U * truncatedProductMoment D ht b G A U else 0)

def shortFreshWindow {h : ℕ} (x : JointTimes h) (t lo hi : Level) : Prop :=
  (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
  (∀ q ∈ List.ofFn x.1 ++ [x.2], q ∈ Ioo (0:Level) 1 ∧ lo ≤ q) ∧
  x.2 ≤ t ∧ t ∈ Ioo (0:Level) 1 ∧ t ≤ hi

def ShortFreshVariationStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∃ k : ℕ, ∀ (D : Trial), D.β = β →
    VarianceClockGeometry D → VarianceClockMassTransport D →
    ∀ (n : ℕ) (hn : 0 < n), D.N = n+1 → ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    ∀ (Z : Type) [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ],
    ∀ (h a : ℕ), a ∈ Finset.Icc 2 4 → ∀ b C e : ℝ, 0 < b → b ≤ 2 → 0 ≤ C → 0 ≤ e →
    ∀ (x : Z → JointTimes h) (t lo hi : Z → Level) (G : Z → JointTest h D.N),
      Measurable x → Measurable t → Measurable lo → Measurable hi →
      (∀ y, Measurable fun z => G z y) →
      (∀ᵐ z ∂χ, shortFreshWindow (x z) (t z) (lo z) (hi z) ∧
        IgnoresMovingPair (D := D) (G z) (none,false) (none,true) ∧ ∀ y, |G z y| ≤ C) →
      (∀ q, χ.real {z | q ∈ Icc (lo z) (hi z)} ≤ e) →
      let Q := CompactRow.ofTrial D hn ht hc
      let F := fun z => shortClippedFresh D ht.1 Q ((x z).1,t z) (G z) a b -
        shortClippedFresh D ht.1 Q (x z) (G z) a b
      Integrable F χ ∧ listAbs χ F ≤
        (2:ℝ)^(k*(h+1)^2)*C*b^(a-2)*e*shortFreeVariance D

end
end SKSharp
