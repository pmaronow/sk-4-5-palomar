module
public import HeatCubicPanelPiece

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Moving

variable {I Z : Type*} [MeasurableSpace Z]

theorem sum_majorant (χ : Measure Z) (A : Finset I) (F : I → Z → ℝ) (C : I → ℝ)
    (h : ∀ i∈A,Majorant χ (F i) (C i)) :
    Majorant χ (fun z => ∑ i ∈ A,F i z) (∑ i ∈ A,C i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (show Majorant χ (fun _ => 0) 0 from ⟨_,integrable_zero _ _ _,by simp, .of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩)
  | insert i A hi ih =>
    have e : (fun z => ∑ j ∈ insert i A,F j z)=F i+(fun z => ∑ j ∈ A,F j z) := by
      funext z
      simp only [Finset.sum_insert hi,Pi.add_apply]
    rw [e,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem abs_sum_majorant (χ : Measure Z) (A : Finset I) (F : I → Z → ℝ) (C : I → ℝ)
    (h : ∀ i∈A,Majorant χ (fun z => |F i z|) (C i)) (R : Z → ℝ)
    (hR : ∀ᵐ z ∂χ,R z=∑ i ∈ A,F i z) : Majorant χ (fun z => |R z|) (∑ i ∈ A,C i) := by
  refine (sum_majorant χ A _ C h).mono ?_
  filter_upwards [hR] with z hz
  rw [hz]
  exact Finset.abs_sum_le_sum_abs _ _

theorem exists_two_changes (J : Finset I) (hJ : 2≤J.card) :
    ∃ ij : I × I, ij.1∈J ∧ ij.2∈J ∧ ij.1≠ij.2 := by
  obtain ⟨i,hi,j,hj,h⟩ := Finset.one_lt_card.mp (show 1<J.card by omega)
  exact ⟨(i,j),hi,hj,h⟩

def twoChanges (J : Finset I) (hJ : 2≤J.card) : I × I :=
  (exists_two_changes J hJ).choose

theorem twoChanges_spec (J : Finset I) (hJ : 2≤J.card) :
    (twoChanges J hJ).1∈J ∧ (twoChanges J hJ).2∈J ∧ (twoChanges J hJ).1≠(twoChanges J hJ).2 :=
  (exists_two_changes J hJ).choose_spec

end
end SKSharp.Heat.Cubic
