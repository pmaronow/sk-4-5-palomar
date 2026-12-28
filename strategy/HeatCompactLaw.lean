module
public import HeatCompact
public import QuantitativeFollowup.AnisotropicRecordedProfileTree

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup

mutual

  inductive CompactShape (X : Type) : Type
    | leaf (marks : Multiset X)
    | fork (children : CompactForestShape X)

  inductive CompactForestShape (X : Type) : Type
    | nil
    | cons (child : CompactShape X) (rest : CompactForestShape X)
end

namespace CompactShape

variable {X : Type}

mutual
  @[reducible] def clocks : CompactShape X → Type
    | .leaf _ => Unit
    | .fork cs => ClockLevel × forestClocks cs

  @[reducible] def forestClocks : CompactForestShape X → Type
    | .nil => Unit
    | .cons t ts => clocks t × forestClocks ts
end

mutual
  def realize : (t : CompactShape X) → clocks t → CompactTree X
    | .leaf A, _ => .leaf A
    | .fork cs, q => .fork q.1 (realizeForest cs q.2)

  def realizeForest : (t : CompactForestShape X) → forestClocks t → CompactForest X
    | .nil, _ => .nil
    | .cons t ts, q => .cons (realize t q.1) (realizeForest ts q.2)
end

mutual
  @[reducible] def Outcome (S : Type) : CompactShape X → Type
    | .leaf _ => S
    | .fork cs => ForestOutcome S cs

  @[reducible] def ForestOutcome (S : Type) : CompactForestShape X → Type
    | .nil => Unit
    | .cons t ts => Outcome S t × ForestOutcome S ts
end

mutual
  @[reducible] def outcomeMeasurable (S : Type) [MeasurableSpace S] : (t : CompactShape X) → MeasurableSpace (Outcome S t)
    | .leaf _ => inferInstanceAs (MeasurableSpace S)
    | .fork cs => forestOutcomeMeasurable S cs

  @[reducible] def forestOutcomeMeasurable (S : Type) [MeasurableSpace S] : (t : CompactForestShape X) → MeasurableSpace (ForestOutcome S t)
    | .nil => inferInstanceAs (MeasurableSpace Unit)
    | .cons t ts => @Prod.instMeasurableSpace _ _ (outcomeMeasurable S t) (forestOutcomeMeasurable S ts)
end

instance {S : Type} [MeasurableSpace S] (t : CompactShape X) : MeasurableSpace (Outcome S t) := outcomeMeasurable S t
instance {S : Type} [MeasurableSpace S] (t : CompactForestShape X) : MeasurableSpace (ForestOutcome S t) := forestOutcomeMeasurable S t

mutual
  @[instance_reducible] def outcomeFintype (S : Type) [Fintype S] : (t : CompactShape X) → Fintype (Outcome S t)
    | .leaf _ => inferInstanceAs (Fintype S)
    | .fork cs => forestOutcomeFintype S cs

  @[instance_reducible] def forestOutcomeFintype (S : Type) [Fintype S] : (t : CompactForestShape X) → Fintype (ForestOutcome S t)
    | .nil => inferInstanceAs (Fintype Unit)
    | .cons t ts => @instFintypeProd _ _ (outcomeFintype S t) (forestOutcomeFintype S ts)
end

instance {S : Type} [Fintype S] (t : CompactShape X) : Fintype (Outcome S t) := outcomeFintype S t
instance {S : Type} [Fintype S] (t : CompactForestShape X) : Fintype (ForestOutcome S t) := forestOutcomeFintype S t

mutual
  theorem outcomeSingleton {S : Type} [MeasurableSpace S] [MeasurableSingletonClass S] (t : CompactShape X) :
      MeasurableSingletonClass (Outcome S t) := by
    cases t with
    | leaf => exact inferInstanceAs (MeasurableSingletonClass S)
    | fork cs => exact forestOutcomeSingleton cs

  theorem forestOutcomeSingleton {S : Type} [MeasurableSpace S] [MeasurableSingletonClass S] (t : CompactForestShape X) :
      MeasurableSingletonClass (ForestOutcome S t) := by
    cases t with
    | nil => exact inferInstanceAs (MeasurableSingletonClass Unit)
    | cons t ts =>
      let _ : MeasurableSingletonClass (Outcome S t) := outcomeSingleton t
      let _ : MeasurableSingletonClass (ForestOutcome S ts) := forestOutcomeSingleton ts
      exact inferInstanceAs (MeasurableSingletonClass (Outcome S t × ForestOutcome S ts))
end

variable {n : ℕ}

abbrev terminal (D : AnisotropicSpinModel n) : Kernel (AnisotropicObservationState n) (Configuration n) :=
  (anisotropicTerminalSpinKernel D).comap (anisotropicObservationParameter D) (measurable_anisotropicObservationParameter D)

mutual

  def kernel (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (lower : ClockLevel) :
      (t : CompactShape X) → clocks t → Kernel (AnisotropicObservationState n) (Outcome (Configuration n) t)
    | .leaf _, _ => terminal D ∘ₖ anisotropicObservationTransition D μ lower 1
    | .fork cs, q => forestKernel D μ q.1 cs q.2 ∘ₖ anisotropicObservationTransition D μ lower q.1

  def forestKernel (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (lower : ClockLevel) :
      (t : CompactForestShape X) → forestClocks t → Kernel (AnisotropicObservationState n) (ForestOutcome (Configuration n) t)
    | .nil, _ => Kernel.const _ (Measure.dirac ())
    | .cons t ts, q => kernel D μ lower t q.1 ×ₖ forestKernel D μ lower ts q.2
end

mutual
  theorem kernel_markov (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (lower : ClockLevel)
      (t : CompactShape X) (q : clocks t) : IsMarkovKernel (kernel D μ lower t q) := by
    cases t with
    | leaf => exact inferInstanceAs (IsMarkovKernel (terminal D ∘ₖ anisotropicObservationTransition D μ lower 1))
    | fork cs =>
      let _ : IsMarkovKernel (forestKernel D μ q.1 cs q.2) := forestKernel_markov D μ q.1 cs q.2
      exact inferInstanceAs (IsMarkovKernel (forestKernel D μ q.1 cs q.2 ∘ₖ anisotropicObservationTransition D μ lower q.1))

  theorem forestKernel_markov (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (lower : ClockLevel)
      (t : CompactForestShape X) (q : forestClocks t) : IsMarkovKernel (forestKernel D μ lower t q) := by
    cases t with
    | nil => exact inferInstanceAs (IsMarkovKernel (Kernel.const (AnisotropicObservationState n) (Measure.dirac ())))
    | cons t ts =>
      let _ : IsMarkovKernel (kernel D μ lower t q.1) := kernel_markov D μ lower t q.1
      let _ : IsMarkovKernel (forestKernel D μ lower ts q.2) := forestKernel_markov D μ lower ts q.2
      exact inferInstanceAs (IsMarkovKernel (kernel D μ lower t q.1 ×ₖ forestKernel D μ lower ts q.2))
end

def spinLaw (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (t : CompactShape X) (q : clocks t) : Measure (Outcome (Configuration n) t) :=
  (kernel D μ 0 t q) ∘ₘ anisotropicObservationInitialLaw D μ s

theorem spinLaw_probability (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (t : CompactShape X) (q : clocks t) : IsProbabilityMeasure (spinLaw D μ s t q) := by
  let _ : IsMarkovKernel (kernel D μ 0 t q) := kernel_markov D μ 0 t q
  exact inferInstanceAs (IsProbabilityMeasure ((kernel D μ 0 t q) ∘ₘ anisotropicObservationInitialLaw D μ s))

end CompactShape
end
end SKSharp.Heat
