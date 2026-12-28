module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace SKMeanBias

abbrev Configuration (n : ℕ) := Fin n → Bool

abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

abbrev Couplings (n : ℕ) := Edge n → ℝ

@[expose] def spinSign (s : Bool) : ℝ := if s then 1 else -1

@[expose] def couplingLaw (n : ℕ) : Measure (Couplings n) :=
  Measure.pi (fun _ : Edge n => gaussianReal 0 1)

@[expose] def hamiltonian {n : ℕ} (β : ℝ) (g : Couplings n)
    (σ : Configuration n) : ℝ :=
  β / Real.sqrt (n : ℝ) *
    ∑ ij : Edge n, g ij * spinSign (σ ij.val.1) * spinSign (σ ij.val.2)

@[expose] def partitionFunction {n : ℕ} (β : ℝ) (g : Couplings n) : ℝ :=
  ∑ σ : Configuration n, Real.exp (hamiltonian β g σ)

@[expose] def logPartition (n : ℕ) (β : ℝ) (g : Couplings n) : ℝ :=
  Real.log (partitionFunction β g)

@[expose] def expectedLogPartition (n : ℕ) (β : ℝ) : ℝ :=
  ∫ g : Couplings n, logPartition n β g ∂couplingLaw n

@[expose] def pressure (n : ℕ) (β : ℝ) : ℝ :=
  expectedLogPartition n β / (n : ℝ)

@[expose] def parisiLimit (β : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => pressure n β)

@[expose] def finiteBias (n : ℕ) (β : ℝ) : ℝ :=
  parisiLimit β - pressure n β

end SKMeanBias

namespace SKSharp

theorem exactOrder (β : ℝ) (hβ : 1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ SKMeanBias.finiteBias n β ∧
      SKMeanBias.finiteBias n β ≤ C * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
  sorry

end SKSharp
