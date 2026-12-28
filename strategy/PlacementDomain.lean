module
public import PlacementWindow

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open Deletion
variable {σ τ π : Times}

mutual
  theorem closed_ordered (T : CompactTree X) (f : ClockLevel → Times)
      (g : ClockLevel → ClockLevel) (hf : Continuous f) (hg : Continuous g) :
      IsClosed {r | Ordered (g r) (T.retimeClocks (f r))} := by
    cases T with
    | leaf _ => simp [CompactTree.retimeClocks,Ordered]
    | fork p cs =>
      have h : Continuous (fun r => f r p) := (continuous_apply p).comp hf
      exact (isClosed_le hg h).inter (closed_ordered_forest cs f _ hf h)
  termination_by structural T

  theorem closed_ordered_forest (cs : CompactForest X) (f : ClockLevel → Times)
      (g : ClockLevel → ClockLevel) (hf : Continuous f) (hg : Continuous g) :
      IsClosed {r | OrderedForest (g r) (cs.retimeClocks (f r))} := by
    cases cs with
    | nil => simp [CompactForest.retimeClocks,OrderedForest]
    | cons T cs =>
      exact (closed_ordered T f g hf hg).inter (closed_ordered_forest cs f g hf hg)
  termination_by structural cs
end

def Between (σ τ π : Times) := ∀ p q, σ p < σ q → τ p < τ q → π p < π q

mutual
  theorem between_strict (hb : Between σ τ π) (T : CompactTree X) (a b c : ClockLevel)
      (h : ∀ p, a < σ p → b < τ p → c < π p)
      (hT : StrictAt a (T.retimeClocks σ)) (hT' : StrictAt b (T.retimeClocks τ)) :
      StrictAt c (T.retimeClocks π) := by
    cases T with
    | leaf _ => exact strict_leaf ..
    | fork p cs =>
      rw [CompactTree.retimeClocks,strict_fork] at hT hT' ⊢
      exact ⟨h p hT.1 hT'.1,between_forest hb cs _ _ _ (hb p) hT.2 hT'.2⟩
  termination_by structural T

  theorem between_forest (hb : Between σ τ π) (cs : CompactForest X) (a b c : ClockLevel)
      (h : ∀ p, a < σ p → b < τ p → c < π p)
      (hT : orderedForest a (cs.retimeClocks σ)) (hT' : orderedForest b (cs.retimeClocks τ)) :
      orderedForest c (cs.retimeClocks π) := by
    cases cs with
    | nil => trivial
    | cons T cs =>
      rw [CompactForest.retimeClocks,ordered_cons] at hT hT' ⊢
      exact ⟨between_strict hb T a b c h hT.1 hT'.1,between_forest hb cs a b c h hT.2 hT'.2⟩
  termination_by structural cs
end

theorem update_mono (σ : Times) (u : ClockLevel) (hab : a≤b) :
    Function.update σ u a ≤ Function.update σ u b := by
  intro v
  by_cases hv : v=u
  · subst v; simpa using hab
  simp only [Function.update_of_ne hv,le_refl]

theorem between_update (σ : Times) (u : ClockLevel) (hq : q∈Icc a b) :
    Between (Function.update σ u a) (Function.update σ u b) (Function.update σ u q) := by
  intro v p h₁ h₂
  by_cases hv : v=u
  · have hp : p≠u := fun h => (ne_of_lt h₁) (congrArg (Function.update σ u a) (hv.trans h.symm))
    rw [Function.update_of_ne hp] at h₂ ⊢
    exact (update_mono σ u hq.2 v).trans_lt h₂
  rw [Function.update_of_ne hv] at h₁ ⊢
  exact h₁.trans_le (update_mono σ u hq.1 p)

def domain (a : ClockLevel) (T : CompactTree X) (σ : Times) (u : ClockLevel) : Set ClockLevel :=
  {r | StrictAt a (T.retimeClocks (Function.update σ u r))}

theorem interval_domain (a : ClockLevel) (T : CompactTree X) (σ : Times) (u : ClockLevel) :
    (domain a T σ u).OrdConnected := by
  refine Set.ordConnected_def.mpr (fun _ h₁ _ h₂ q hq => ?_)
  exact between_strict (between_update σ u hq) T a a a
    (fun p h _ => h.trans_le (update_mono σ u hq.1 p)) h₁ h₂

theorem closure_domain (hr : q∈closure (domain a T σ u)) :
    Ordered 0 (T.retimeClocks (Function.update σ u q)) := by
  have hc : Continuous (fun r => Function.update σ u r) := by
    apply continuous_pi
    intro v
    by_cases hv : v=u
    · subst v; simp only [Function.update_self]; exact continuous_id
    simp only [Function.update_of_ne hv,continuous_const]
  exact closure_minimal (fun _ h => from_strict (show StrictAt a _ from h).2)
    (closed_ordered T _ (fun _ => 0) hc continuous_const) hr

end
end SKSharp.Heat.Placement
