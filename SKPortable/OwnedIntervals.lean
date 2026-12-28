module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightLim

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace SKPortable

def OrderedIntervalPartition (D : Set ℝ) {n : ℕ} (part : Fin n → Set ℝ) : Prop :=
  (∀ i, (part i).Nonempty ∧ OrdConnected (part i) ∧ MeasurableSet (part i)) ∧
    Pairwise (fun i j => Disjoint (part i) (part j)) ∧
    (∀ i j, i < j → ∀ x ∈ part i, ∀ y ∈ part j, x ≤ y) ∧
    (⋃ i, part i) = D

def OwnedOverlayStatement : Prop :=
  ∀ (a b : ℝ) (cuts : Finset ℝ) (generators : Set (Set ℝ)) (preferRight : ℝ → Bool),
    (∀ G ∈ generators, frontier G ∩ Icc a b ⊆ (↑cuts : Set ℝ)) →
    ∃ (n : ℕ) (part : Fin n → Set ℝ),
      OrderedIntervalPartition (Icc a b) part ∧ n ≤ 2 * cuts.card + 1 ∧
      (∀ i G, G ∈ generators → part i ⊆ G ∨ Disjoint (part i) G) ∧
      ∀ x ∈ cuts, x ∈ Icc a b →
        let left := ∃ y ∈ Icc a b, y < x ∧
          Disjoint (Ico y x) (↑cuts : Set ℝ) ∧
          ∀ G ∈ generators, y ∈ G ↔ x ∈ G
        let right := ∃ y ∈ Icc a b, x < y ∧
          Disjoint (Ioc x y) (↑cuts : Set ℝ) ∧
          ∀ G ∈ generators, y ∈ G ↔ x ∈ G
        ∀ i, x ∈ part i →
          ((∃ y ∈ part i, y < x) ↔ left ∧ (¬right ∨ preferRight x = false)) ∧
          ((∃ y ∈ part i, x < y) ↔ right ∧ (¬left ∨ preferRight x = true))

def OwnedPhysicalGridStatement : Prop :=
  ∀ (a b origin step : ℝ), 0 < step →
    ∃ (n : ℕ) (left right : Fin n → ℝ),
      let part := fun i : Fin n =>
        if i.val + 1 = n then Icc (left i) (right i) else Ico (left i) (right i)
      OrderedIntervalPartition (Icc a b) part ∧
      (∀ i, left i ≤ right i ∧ right i - left i ≤ step) ∧
      (∀ x ∈ Ioo a b, (∃ i, left i = x) ↔ (∃ k : ℤ, x = origin + k * step)) ∧
      (n : ℝ) ≤ 2 + max 0 (b - a) / step

def FirstCoordinateThresholdStatement : Prop :=
  ∀ (μ : Measure ℝ) [NullSingletonClass μ] (a b h : ℝ) (m : ℝ → ℝ),
    a ≤ b → ContinuousOn m (Icc a b) → MonotoneOn m (Icc a b) →
    m a < h → h < m b →
    (∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      μ (Ioc x y) = ENNReal.ofReal (m y - m x)) →
    ∃ x ∈ Ioo a b, m x = h ∧
      (∀ y ∈ Icc a b, (h ≤ m y ↔ x ≤ y)) ∧ μ {y ∈ Icc a b | m y = h} = 0

def OwnedGuardSplitStatement : Prop :=
  ∀ (a b guard : ℝ) (parent : Set ℝ), a ≤ b → 0 ≤ guard →
    MeasurableSet parent → OrdConnected parent → parent ⊆ Icc a b →
    let m := (a + b) / 2
    let left := parent ∩ (if b - a ≤ 2 * guard then Iio m else Iio (a + guard))
    let right := parent ∩ (if b - a ≤ 2 * guard then Ici m else Ioi (b - guard))
    let core := if b - a ≤ 2 * guard then ∅ else parent ∩ Icc (a + guard) (b - guard)
    MeasurableSet left ∧ MeasurableSet right ∧ MeasurableSet core ∧
      Disjoint left right ∧ Disjoint left core ∧ Disjoint right core ∧
      left ∪ right ∪ core = parent ∧
      (∀ x ∈ left, x - a ≤ guard) ∧ (∀ x ∈ right, b - x ≤ guard)

def PartitionRestrictionSumStatement : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (part : Fin n → Set α) (mask : Set α),
    (∀ i, MeasurableSet (part i)) → MeasurableSet mask →
    Pairwise (fun i j => Disjoint (part i) (part j)) →
    (∑ i, μ.restrict (part i ∩ mask)) = μ.restrict ((⋃ i, part i) ∩ mask)

def SweepRestrictionConservationStatement : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (d : ℕ)
    (active : ℕ → Set α) (paid : ℕ → Set α),
    (∀ j ≤ d, MeasurableSet (active j)) → (∀ j < d, MeasurableSet (paid j)) →
    (∀ j < d, Disjoint (active (j + 1)) (paid j) ∧
      active j = active (j + 1) ∪ paid j) →
    μ.restrict (active 0) = μ.restrict (active d) + ∑ j ∈ Finset.range d, μ.restrict (paid j)

def OrderedRefinementCountStatement : Prop :=
  ∀ (n : ℕ) (parent : Fin n → Set ℝ) (cuts : Finset ℝ),
    (∀ i, (parent i).Nonempty ∧ OrdConnected (parent i)) →
    (∀ i j, i < j → ∀ x ∈ parent i, ∀ y ∈ parent j, x ≤ y) →
    let splits := fun i : Fin n => {x ∈ (↑cuts : Set ℝ) |
      ∃ y ∈ parent i, ∃ z ∈ parent i, y < x ∧ x < z}
    (∑ i, ((splits i).ncard + 1)) ≤ n + cuts.card

def FinePieceIntervalBoundsStatement : Prop :=
  ∀ (μ : Measure ℝ) [NullSingletonClass μ] (m : ℝ → ℝ) (D : Set ℝ) (T : ℝ),
    (∀ x y, x ∈ D → y ∈ D → x ≤ y →
      μ (Ioc x y) = ENNReal.ofReal (m y - m x)) →
    (∀ x y, x ∈ D → y ∈ D → x ≤ y → y - x ≤ T ∧ m y - m x ≤ T) →
    ∀ x y, x ∈ D → y ∈ D → x ≤ y → y - x ≤ T ∧ μ (Icc x y) ≤ ENNReal.ofReal T

def OwnedCoordinateBinsStatement : Prop :=
  ∀ (D : Set ℝ) (m : ℝ → ℝ) (step V : ℝ),
    OrdConnected D → MeasurableSet D → Measurable m → MonotoneOn m D →
    0 < step → 0 ≤ V → (∀ x ∈ D, m x ∈ Icc 0 V) →
    let part := fun i : ℕ => D ∩ m ⁻¹' Ico (i * step) ((i + 1) * step)
    ∃ indices : Finset ℕ,
      (∀ i, i ∈ indices ↔ (part i).Nonempty) ∧
      (indices.card : ℝ) ≤ 1 + V / step ∧
      (⋃ i ∈ indices, part i) = D ∧
      Pairwise (fun i j => Disjoint (part i) (part j)) ∧
      ∀ i, OrdConnected (part i) ∧ MeasurableSet (part i) ∧
        ∀ x ∈ part i, ∀ y ∈ part i, |m x - m y| < step

end SKPortable
