module
public import PlacementBoundsWindow
public import MovingEndpoint

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {σ τ : Times}

theorem slot_exact (hu : T.windowForks {u}=u::ₘ0) (he : (domain a T σ u).Nonempty) :
    Window (domain a T σ u) (slotLower T σ u a) (slotUpper T σ u) := by
  cases T with
  | leaf _ => simp [windowForks] at hu
  | fork q cs =>
    by_cases hqu : q=u
    · subst q
      have h : u∉forestForkNodes cs := by
        intro hm
        have h' := (cs.mem_windowForks {u} u).mpr ⟨rfl,hm⟩
        have hn : ((CompactTree.fork u cs).windowForks {u}).Nodup := by rw [hu]; simp
        simp only [windowForks,Set.mem_singleton_iff,ite_true,Multiset.nodup_cons] at hn
        exact hn.1 h'
      rw [slotLower,ite_eq_left (show ∃ c, CompactTree.fork u cs=.fork u c from ⟨_,rfl⟩)]
      exact root_window h he
    have ha : a<σ q := by
      obtain ⟨t,ht⟩ := he
      simp only [domain,mem_ofPred_eq,CompactTree.retimeClocks,strict_fork,Function.update_of_ne hqu] at ht
      exact ht.1
    have heq : domain a (.fork q cs) σ u = domain 0 (.fork q cs) σ u := by
      ext r
      simp only [domain,mem_ofPred_eq,CompactTree.retimeClocks,strict_fork,Function.update_of_ne hqu,
        ha,lt_of_le_of_lt (show (0 : ClockLevel) ≤ a from bot_le) ha]
    rw [slotLower,ite_eq_right (by simp [hqu]),heq]
    exact Window.of_connected (interval_domain ..) (heq ▸ he)

theorem slot_exact_fixed (hu : T.windowForks {u}=u::ₘ0) (he : (domain a T σ u).Nonempty)
    (h : ∀ q∈T.forkNodes, σ q=τ q) :
    Window (domain a T σ u) (slotLower T τ u a) (slotUpper T τ u) := by
  have hw := slot_exact hu he
  simpa only [slotLower,slotUpper,domain_congr (a:=0) h] using hw

theorem slotLower_endpoint {Z : Type*} [MeasurableSpace Z] {χ : Measure Z} {P : ℝ} {f : Z → ClockLevel}
    (hf : Moving.Endpoint χ f P) (T : CompactTree X) (σ : Times) (u : ClockLevel) :
    Moving.Endpoint χ (fun z => slotLower T σ u (f z)) P := by
  by_cases hr : ∃ cs, T=.fork u cs
  · simpa only [slotLower,hr,ite_true] using hf
  simp only [slotLower,hr,ite_false]
  exact Or.inl ⟨_,rfl⟩

end
end SKSharp.Heat.Placement
