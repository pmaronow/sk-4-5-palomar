module
public import HeatCubicPanelClip

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

def goodAssignments (L : List ClockLevel) (B : Set ClockLevel) : Set Times :=
  {σ | ∀ q∈L,σ q∈B}

theorem goodAssignments_measurable (L : List ClockLevel) {B : Set ClockLevel} (hB : MeasurableSet B) :
    MeasurableSet (goodAssignments L B) := by
  change MeasurableSet {σ : Times | ∀ q∈L,σ q∈B}
  have e : {σ : Times | ∀ q∈L,σ q∈B} = ⋂ q∈L.toFinset, (fun σ : Times => σ q) ⁻¹' B := by
    ext σ
    simp only [mem_ofPred_eq,mem_iInter,List.mem_toFinset,mem_preimage]
  rw [e]
  exact Finset.measurableSet_biInter _ fun q _ => hB.preimage (measurable_pi_apply q)

theorem integrateSlots_congr_good (ν : Measure ClockLevel) (L : List ClockLevel)
    {B : Set ClockLevel} (hB : ∀ᵐ q ∂ν,q∈B) (F G : Times → ℝ)
    (e : ∀ σ∈goodAssignments L B,F σ=G σ) (σ : Times) :
    integrateSlots ν F L σ=integrateSlots ν G L σ := by
  suffices aux : ∀ (K : List ClockLevel) (σ : Times),σ∈goodAssignments K B →
      (∀ γ∈goodAssignments (K++L) B,F γ=G γ) →
      integrateSlots ν F L σ=integrateSlots ν G L σ from
    aux [] σ (by simp [goodAssignments]) e
  clear e σ
  induction L with
  | nil =>
    intro K σ hσ h
    simpa only [integrateSlots,List.append_nil] using h σ (by simpa only [List.append_nil] using hσ)
  | cons q L ih =>
    intro K σ hσ h
    simp only [integrateSlots]
    apply integral_congr_ae
    filter_upwards [hB] with r hr
    apply ih (q::K) (Function.update σ q r)
    · intro p hp
      by_cases he : p=q
      · subst p
        simpa only [Function.update_self] using hr
      · rw [Function.update_of_ne he]
        exact hσ p ((List.mem_cons.mp hp).resolve_left he)
    · intro γ hγ
      apply h γ
      intro p hp
      rcases List.mem_append.mp hp with hK|hL
      · exact hγ p (List.mem_append_left L (List.mem_cons_of_mem _ hK))
      · rcases List.mem_cons.mp hL with rfl|hpl
        · exact hγ p (List.mem_append_left L List.mem_cons_self)
        · exact hγ p (List.mem_append_right _ hpl)

end
end SKSharp.Heat.Placement
