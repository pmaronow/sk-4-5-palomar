module
public import SpineCoefficient
public import EnergySpineFork
public import HeatPruneEndpoint

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Thermal

variable {n : ℕ} {X : Type}

namespace CompactShape

theorem readName_leftChild {S : Type} [Inhabited S] (t u : CompactShape X) (z : Outcome S (.fork (.cons t (.cons u .nil))))
    (x : X) (hx : x ∈ shapeLabels t)
    (hcount : (shapeLabels (.fork (.cons t (.cons u .nil)))).count x≤1) :
    readName (.fork (.cons t (.cons u .nil))) z x = readName t z.1 x := by
  obtain ⟨v,hv⟩ := occurs_exists x t z.1 hx
  have hc : (shapeLabels t).count x≤1 := by
    change ((shapeLabels t)+((shapeLabels u)+0)).count x≤1 at hcount
    simp only [count_add,add_zero] at hcount
    omega
  rw [readName_of_occurs _ _ _ hc hv]
  exact readName_of_occurs _ _ _ hcount (.inl hv)

theorem readName_rightChild {S : Type} [Inhabited S] (t u : CompactShape X) (z : Outcome S (.fork (.cons t (.cons u .nil))))
    (x : X) (hx : x ∈ shapeLabels u)
    (hcount : (shapeLabels (.fork (.cons t (.cons u .nil)))).count x≤1) :
    readName (.fork (.cons t (.cons u .nil))) z x = readName u z.2.1 x := by
  obtain ⟨v,hv⟩ := occurs_exists x u z.2.1 hx
  have hc : (shapeLabels u).count x≤1 := by
    change ((shapeLabels t)+((shapeLabels u)+0)).count x≤1 at hcount
    simp only [count_add,add_zero] at hcount
    omega
  rw [readName_of_occurs _ _ _ hc hv]
  exact readName_of_occurs _ _ _ hcount (.inr (.inl hv))

end CompactShape

namespace Spine

variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

def readSide (S : Spine X) {V : Type} [Inhabited V] (y : ForestOutcome V S.sideShape) (x : X) : V :=
  readName (.fork S.sideShape) y x

def readForkChild (P : CompactForest X) {V : Type} [Inhabited V] (y : ForestOutcome V (forestShapeOf P).1) (x : X) : V :=
  readName (.fork (forestShapeOf P).1) y x

set_option backward.isDefEq.respectTransparency false in
theorem readFork_side (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (M : Finset X) (x : X) (hx : x∈M) (hS : x∈S.labels)
    (hc : (S.plug (.fork p P)).labels.count x=1)
    (z : AnisotropicDisorderBrownianSample n × (SideOutcome n S × ForkOutcome n P)) :
    readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P z)) x = S.readSide z.2.1 x := by
  rw [read_mem _ hx]
  have hcnt : (shapeLabels (S.continuationShape (.fork p P))).count x≤1 := by rw [continuationShape_labels,hc]
  have hmem : x ∈ shapeLabels (.fork S.sideShape) := by simpa only [shapeLabels,sideShape_labels] using hS
  exact readName_leftChild _ _ _ x hmem hcnt

set_option backward.isDefEq.respectTransparency false in
theorem readFork_active (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (M : Finset X) (x : X) (hx : x∈M) (hS : x∈CompactTree.forestLabels P)
    (hc : (S.plug (.fork p P)).labels.count x=1)
    (z : AnisotropicDisorderBrownianSample n × (SideOutcome n S × ForkOutcome n P)) :
    readAssignment (readNames M (S.continuationShape (.fork p P)) (S.readFork p P z)) x = readForkChild P z.2.2 x := by
  rw [read_mem _ hx]
  have hcnt : (shapeLabels (S.continuationShape (.fork p P))).count x≤1 := by rw [continuationShape_labels,hc]
  have hmem : x ∈ shapeLabels (shapeOf (.fork p P)).1 := by
    rw [← labels_realize _ (shapeOf (.fork p P)).2, realize_shapeOf]
    exact hS
  exact readName_rightChild _ _ _ x hmem hcnt

theorem namedFork_detached (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0)
    {p : ClockLevel} (hp : S.cut 0 ≤ p) (P : CompactForest X)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x∈M, (S.plug (.fork p P)).labels.count x=1)
    (H : SideOutcome n S → ℝ) (R : ForkOutcome n P → ℝ)
    (hFactor : ∀ y, F (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y)) =
      H y.2.1*R y.2.2) :
    let T := shapeOf (S.plug (.fork p P))
    (∫ z, F (readNames M T.1 z) ∂spinLaw D μ s₀ T.1 T.2) =
      ∫ ω, (∫ y, H y ∂S.sideKernel D μ ω) *
        (∫ z, R z ∂forestKernel D μ p (forestShapeOf P).1 (forestShapeOf P).2
          (anisotropicNativeObservation D μ p ω)) ∂anisotropicMeasureSampleLaw D μ s₀ := by
  dsimp only
  rw [S.namedFork_integral D μ s₀ hS hp P M F hM]
  simp only [hFactor,forkLaw_factor]

end Spine

end
end SKSharp.Heat
