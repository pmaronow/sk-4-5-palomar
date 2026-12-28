module
public import HeatBirthIntegrated

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart

variable {ι : Type*} [Fintype ι]

theorem price_sum (ν : Measure ClockLevel) (E : ι → Option ClockLevel → ℝ)
    (h : ∀ i, Integrable (fun s => E i (some s)) ν) :
    price ν (fun z => ∑ i, E i z) = ∑ i, price ν (E i) := by
  unfold price
  rw [Finset.sum_add_distrib,integral_finsetSum _ (fun i _ => h i)]

theorem price_sum_data (ν : Measure ClockLevel) (E : ι → Option ClockLevel → Option ClockLevel → ℝ)
    (B : ι → ℝ)
    (h : ∀ i, (∀ z, Integrable (fun s => E i z (some s)) ν) ∧
      Integrable (fun z => price ν (E i (some z))) ν ∧ price ν (fun z => price ν (E i z)) = B i) :
    let F (z s : Option ClockLevel) := ∑ i, E i z s
    (∀ z, Integrable (fun s => F z (some s)) ν) ∧
      Integrable (fun z => price ν (F (some z))) ν ∧ price ν (fun z => price ν (F z)) = ∑ i, B i := by
  intro F
  have hP (z : Option ClockLevel) : price ν (F z) = ∑ i, price ν (E i z) :=
    price_sum ν (fun i => E i z) (fun i => (h i).1 z)
  refine ⟨fun z => integrable_finsetSum _ (fun i _ => (h i).1 z),?_,?_⟩
  · simp_rw [hP]
    exact integrable_finsetSum _ (fun i _ => (h i).2.1)
  · simp_rw [hP]
    exact (price_sum ν (fun i z => price ν (E i z)) (fun i => (h i).2.1)).trans
      (Finset.sum_congr rfl fun i _ => (h i).2.2)

end
end SKSharp.Heat.Spine
