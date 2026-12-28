module
public import PlacementDomain

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open Deletion
variable {σ : Times} {E : Set ClockLevel}

structure Window (E : Set ClockLevel) (a b : ClockLevel) : Prop where
  ordered : a ≤ b
  inside : Ioo a b ⊆ E
  outer : E ⊆ Icc a b
  close : Icc a b ⊆ closure E

theorem Window.of_connected (hc : E.OrdConnected) (he : E.Nonempty) :
    Window E (sInf E) (sSup E) := by
  have h : IsConnected E := ⟨he,hc.isPreconnected⟩
  obtain ⟨z,hz⟩ := he
  have hb : BddBelow E := ⟨0,fun q _ => q.property.1⟩
  have ha : BddAbove E := ⟨1,fun q _ => q.property.2⟩
  exact ⟨(csInf_le hb hz).trans (le_csSup ha hz),h.Ioo_csInf_csSup_subset hb ha,
    subset_Icc_csInf_csSup hb ha,h.closure.Icc_subset (csInf_mem_closure ⟨z,hz⟩ hb)
      (csSup_mem_closure ⟨z,hz⟩ ha)⟩

theorem Window.ae (h : Window E a b) {ν : Measure ClockLevel} (hν : ∀ p, ν {p} = 0) :
    E =ᵐ[ν] Ioc a b := by
  have hn (p : ClockLevel) : ∀ᵐ q ∂ν, q≠p := ae_iff.mpr (by simpa using hν p)
  filter_upwards [hn a,hn b] with q hqa hqb
  exact propext ⟨fun hq => ⟨(h.outer hq).1.lt_of_ne hqa.symm,(h.outer hq).2⟩,
    fun hq => h.inside ⟨hq.1,hq.2.lt_of_ne hqb⟩⟩

theorem slot_window (h : (domain a T σ u).Nonempty) :
    ∃ l r, Window (domain a T σ u) l r ∧
      ∀ q∈Icc l r, Ordered 0 (T.retimeClocks (Function.update σ u q)) := by
  have hw := Window.of_connected (interval_domain _ _ _ _) h
  exact ⟨_,_,hw,fun _ hq => closure_domain (hw.close hq)⟩

theorem Window.lower (h : Window E a b) (he : ∀ x∈E, p ≤ x) : p ≤ a :=
  show a ∈ Ici p from closure_minimal (fun x hx => he x hx) isClosed_Ici
    (h.close (left_mem_Icc.mpr h.ordered))

theorem Window.upper (h : Window E a b) (he : ∀ x∈E, x ≤ p) : b ≤ p :=
  show b ∈ Iic p from closure_minimal (fun x hx => he x hx) isClosed_Iic
    (h.close (right_mem_Icc.mpr h.ordered))

end
end SKSharp.Heat.Placement
