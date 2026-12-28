module
public import MovingCost

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {F G H : T → Ω → ℝ} {A B C E d : ℝ}

namespace Cost

theorem zero : Cost P χ (fun _ _ => 0) 0 0 := by
  refine ⟨le_rfl,le_rfl,.of_forall fun _ => ⟨memLp_const _,.of_forall fun _ => le_rfl⟩,?_⟩
  intro Z M hz
  simp only [zero_mul,zero_add,integral_zero]
  exact ⟨fun _ => 0,integrable_const _,by simp,.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → T → Ω → ℝ} {c e : ι → ℝ}
    (h : ∀ i ∈ s, Cost P χ (f i) (c i) (e i)) :
    Cost P χ (fun z ω => ∑ i ∈ s, f i z ω) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (P := P) (χ := χ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_uniform {ι : Type*} {s : Finset ι} {f : ι → T → Ω → ℝ}
    (h : ∀ i ∈ s, Cost P χ (f i) C E) :
    Cost P χ (fun z ω => ∑ i ∈ s, f i z ω) (s.card*C) (s.card*E) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (sum (s := s) (f := f) (c := fun _ => C) (e := fun _ => E) h)

end Cost

end
end SKSharp.Moving
