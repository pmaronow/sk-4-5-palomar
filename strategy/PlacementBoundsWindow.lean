module
public import PlacementPairIntegral

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {σ τ : Times}

def slotLower (T : CompactTree X) (σ : Times) (u a : ClockLevel) :=
  if ∃ cs, T=.fork u cs then a else sInf (domain 0 T σ u)

def slotUpper (T : CompactTree X) (σ : Times) (u : ClockLevel) := sSup (domain 0 T σ u)

theorem domain_congr (h : ∀ q∈T.forkNodes, σ q=τ q) :
    domain a T σ u=domain a T τ u := by
  ext z
  have e := T.retime_congr_forkNodes (Function.update σ u z) (Function.update τ u z) (by
    intro q hq
    by_cases he : q=u
    · subst q; simp
    simp only [Function.update_of_ne he,h _ hq])
  simp only [domain,mem_ofPred_eq,e]

theorem root_domain (hu : u∉forestForkNodes cs) (r : ClockLevel) :
    r∈domain a (.fork u cs) σ u ↔ a<r ∧ orderedForest r (cs.retimeClocks σ) := by
  simp only [domain,Set.mem_ofPred_eq,CompactTree.retimeClocks,Function.update_self,update_forest _ _ hu,
    strict_fork]

theorem root_window (hu : u∉forestForkNodes cs) (he : (domain a (.fork u cs) σ u).Nonempty) :
    Window (domain a (.fork u cs) σ u) a (slotUpper (.fork u cs) σ u) := by
  let b := slotUpper (.fork u cs) σ u
  let E := domain 0 (.fork u cs) σ u
  have hb {r} (hr : r ∈ E) : r≤b := le_csSup (show BddAbove E from ⟨1,fun _ _ => le_top⟩) hr
  have hi (r) (hr : r ∈ domain a (.fork u cs) σ u) : r∈Icc a b := by
    obtain ⟨har,h⟩ := (root_domain hu r).mp hr
    exact ⟨har.le,hb ((root_domain hu r).mpr ⟨lt_of_le_of_lt bot_le har,h⟩)⟩
  obtain ⟨t,ht⟩ := he
  have hab : a<b := ((root_domain hu t).mp ht).1.trans_le (hi t ht).2
  have hl : Ioo a b ⊆ domain a (.fork u cs) σ u := by
    intro r hr
    have he : E.Nonempty := by
      have h := (root_domain hu t).mp ht
      exact ⟨t,(root_domain hu t).mpr ⟨lt_of_le_of_lt bot_le h.1,h.2⟩⟩
    obtain ⟨w,hw,hw'⟩ := exists_lt_of_lt_csSup he hr.2
    exact (root_domain hu r).mpr ⟨hr.1,lower_forest hw'.le _ ((root_domain hu w).mp hw).2⟩
  refine ⟨hab.le,hl,fun r => hi r,?_⟩
  exact (closure_Ioo hab.ne) ▸ closure_mono hl

end
end SKSharp.Heat.Placement
