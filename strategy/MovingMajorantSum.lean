module
public import MovingPrice

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace SKSharp.Moving
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {Z I : Type*} [MeasurableSpace Z] {χ : Measure Z}
    {K : ℝ} {F G : Z → ℝ}

theorem Majorant.of_abs (hF : Integrable F χ) (h : (∫ z, |F z| ∂χ)≤K) :
    Majorant χ (fun z => |F z|) K :=
  ⟨_,hF.abs,h,.of_forall fun _ => ⟨abs_nonneg _,le_rfl⟩⟩

theorem Majorant.of_zero (hF : ∀ᵐ x ∂χ,F x=0) (hK : 0≤K) : Majorant χ F K := by
  refine ⟨fun _ => 0,integrable_zero _ _ _,by rwa [integral_zero],?_⟩
  exact hF.mono fun _ h => ⟨le_rfl,h.le⟩

theorem Majorant.map_diff (l : List I) (V W : I → Z → ℝ)
    (h : ∀ i∈l, Majorant χ (fun z => |V i z-W i z|) K) :
    Majorant χ (fun z => |(l.map (fun i => V i z)).sum-(l.map (fun i => W i z)).sum|)
      (l.length*K) := by
  induction l with
  | nil => exact .of_zero (.of_forall fun _ => by simp) (by simp)
  | cons i l ih =>
    have hf := (h _ List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine (hf.enlarge (le_of_eq ?_)).mono (.of_forall fun x => ?_)
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,add_sub_add_comm]
    exact abs_add_le _ _

end
end SKSharp.Moving
