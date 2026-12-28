module
public import HeatChoiceEnvelope

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

namespace ChoiceChart

def fits (S : Set ClockLevel) : Option ClockLevel → Prop
  | none => True
  | some p => p∈S

theorem price_congr (ν : Measure ClockLevel) {E F : Option ClockLevel → ℝ}
    (h₀ : E none=F none) (h₁ : ∀ᵐ p ∂ν, E (some p)=F (some p)) :
    price ν E=price ν F := by
  unfold price
  rw [h₀,integral_congr_ae h₁]

end ChoiceChart

namespace CompactTree

open ChoiceChart
variable {X : Type}

set_option maxHeartbeats 600000 in
theorem choosePositive_pair_price_ae (w : CompactWeights) [IsFiniteMeasure w.free]
    (hw : ∀ q, w.right q∈Icc (0:ℝ) 1)
    (x y : X) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
    (f : CompactTree X → ℝ) (hf : ∀ u, 0≤f u) {C : ℝ} (hC : 0≤C)
    (E : Option ClockLevel → Option ClockLevel → ℝ)
    (hE : ∀ q r, 0≤E q r) (hI : ∀ q, Integrable (fun r => E q (some r)) w.free)
    (hI' : Integrable (fun q => price w.free (E (some q))) w.free)
    (S : Set ClockLevel) (hS : ∀ᵐ q ∂w.free, q∈S)
    (bound : ∀ q U, ChoiceResult x a T q U → ∀ r V, ChoiceResult y a U r V → f V≤C)
    (h : ∀ q U, ChoiceResult x a T q U → ∀ r V, ChoiceResult y a U r V → fits S q → fits S r → f V≤E q r) :
    runPositive w a [x,y] T f ≤ (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2) *
      price w.free (fun q => price w.free (E q)) := by
  let E' (q r : Option ClockLevel) := if fits S q ∧ fits S r then E q r else C
  have hE₀ (q r) : 0≤E' q r := by unfold E'; split; exact hE q r; exact hC
  have hAE (q) (hq : fits S q) : (fun r => E' q (some r)) =ᵐ[w.free] fun r => E q (some r) :=
    hS.mono fun r hr => ite_eq_left ⟨hq,hr⟩
  have hI₀ (q) : Integrable (fun r => E' q (some r)) w.free := by
    by_cases hq : fits S q
    · exact (hI q).congr (hAE q hq).symm
    · exact (integrable_const C).congr (.of_forall fun r => (ite_eq_right (fun h => hq h.1)).symm)
  have hP (q) (hq : fits S q) : price w.free (E' q)=price w.free (E q) :=
    price_congr w.free (ite_eq_left ⟨hq,trivial⟩) (hAE q hq)
  have hAE₀ : (fun q => price w.free (E' (some q))) =ᵐ[w.free] fun q => price w.free (E (some q)) :=
    hS.mono fun q hq => hP (some q) hq
  have hB := choosePositive_pair_price w hw x y a T ho hL f hf E' hE₀ hI₀ (hI'.congr hAE₀.symm) ?_
  · have he := price_congr w.free (E := fun q => price w.free (E' q)) (F := fun q => price w.free (E q))
      (hP none trivial) hAE₀
    rwa [he] at hB
  · intro q U hU r V hV
    unfold E'
    split
    · next hFit => exact h q U hU r V hV hFit.1 hFit.2
    · exact bound q U hU r V hV

end CompactTree
end
end SKSharp.Heat
