module
public import SX.Expand.Interface
public import ShortMixedRightRow

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites

def expMerge (I : List Level) (σ τ : Times) : Times :=
  fun p => if p ∈ I then τ p else σ p

def ExpMergeStatement : Prop :=
  ∀ (ν : Measure Level) [IsFiniteMeasure ν] (I : List Level) (σ : Times),
    (∀ F : Times → ℝ, Placement.Regular F →
      integrateSlots ν F I σ = integrateSlots ν (fun τ => F (expMerge I σ τ)) I id) ∧
    (∀ P : Times → Prop, SlotsAE ν P I σ →
      SlotsAE ν (fun τ => P (expMerge I σ τ)) I id)

def expRouteBound {X : Type} (s : ℝ) (ν : Measure Level) (T : CompactTree X)
    (xs : List (X × Level)) (C : ℝ) : ℝ :=
  (1 + (1 + ((T.size + 2*xs.length : ℕ) : ℝ)) * (‖s‖ + ν.real univ))^xs.length * C

def ExpPanelBoundStatement : Prop :=
  ∀ (X : Type) (s : ℝ) (ν : Measure Level) [IsFiniteMeasure ν],
    (∀ p, ν {p} = 0) →
    ∀ (a : Level) (T : CompactTree X) (xs : List (X × Level)),
    ∀ R ∈ routes a xs T, ∀ F : CompactTree X → ℝ, Admissible F →
    ∀ C : ℝ, 0 ≤ C → (∀ U, ‖F U‖ ≤ C) →
    let w := CompactWeights.ofFree s ν
    Placement.Regular (R.panel w F) ∧ ∀ σ : Times,
      Measurable (fun τ => R.panel w F (expMerge R.freeSlots σ τ)) ∧
      ∀ τ, ‖R.panel w F (expMerge R.freeSlots σ τ)‖ ≤ expRouteBound s ν T xs C

def ExpRetimeLimit {X : Type} (F : ℕ → CompactTree X → ℝ) (G : CompactTree X → ℝ) : Prop :=
  ∀ U : CompactTree X, ∀ (r : ℕ → Times) (v : Times),
    (∀ p, Tendsto (fun n => r n p) atTop (𝓝 (v p))) →
    Tendsto (fun n => F n (U.retimeClocks (r n))) atTop (𝓝 (G (U.retimeClocks v)))

def ExpPanelLimitStatement : Prop :=
  ∀ (X : Type) (s : ℝ) (ν : Measure Level) [IsFiniteMeasure ν],
    (∀ p, ν {p} = 0) →
    ∀ (a : Level) (T : CompactTree X) (xs : List (X × Level)), Unused a T xs →
    ∀ R ∈ routes a xs T, ∀ (σ : ℕ → Times) (τ : Times),
    (∀ p, Tendsto (fun n => σ n p) atTop (𝓝 (τ p))) →
    ∀ (F : ℕ → CompactTree X → ℝ) (G : CompactTree X → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n, Admissible (F n)) → Admissible G →
    (∀ n U, ‖F n U‖ ≤ C) → (∀ U, ‖G U‖ ≤ C) → ExpRetimeLimit F G →
    let w := CompactWeights.ofFree s ν
    Tendsto (fun n => integrateSlots ν (R.panel w (F n)) R.freeSlots (σ n)) atTop
      (𝓝 (integrateSlots ν (R.panel w G) R.freeSlots τ))

def ExpStampedLimitStatement : Prop :=
  ∀ (X : Type) (s : ℝ) (ν : Measure Level) [IsFiniteMeasure ν],
    (∀ p, ν {p} = 0) →
    ∀ (a u : Level) (T : CompactTree X) (xs : List (X × Level)), Unused a T xs →
    u ∈ T.forkNodes → ∀ (gs : List (ClockGate X)) (σ : ℕ → Times) (τ : Times),
    (∀ p, Tendsto (fun n => σ n p) atTop (𝓝 (τ p))) →
    ∀ (F : ℕ → CompactTree X → ℝ) (G : CompactTree X → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n, Admissible (F n)) → Admissible G →
    (∀ n U, ‖F n U‖ ≤ C) → (∀ U, ‖G U‖ ≤ C) → ExpRetimeLimit F G →
    Tendsto (fun n => stampedRun (.ofFree s ν) a xs T (σ n) u gs (F n)) atTop
      (𝓝 (stampedRun (.ofFree s ν) a xs T τ u gs G))

end
end SKSharp
