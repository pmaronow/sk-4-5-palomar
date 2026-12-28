module
public import HeatTrimSelected
public import HeatChoiceEnvelope

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

open CompactRow MarkedNames ChoiceChart QuantitativePaper QuantitativeFollowup SKUpper

variable {X : Type} {n : ℕ}

theorem ChoiceResult.retained_pair (Q : CompactRow n) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    {x a b : X} {o : ClockLevel} {T U : CompactTree X} {q : Option ClockLevel}
    (h : ChoiceResult x o T q U) (ho : T.orderedForks) (hd : T.labels.Nodup) (hd' : U.labels.Nodup)
    (hAx : a≠x) (hBx : b≠x) (ha : a∈T.labels) (hb : b∈T.labels) :
    (T.shareLeaf a b ↔ U.shareLeaf a b) ∧ T.sharedLevel a b=U.sharedLevel a b := by
  let M : Finset X := {a,b}
  let keep (z : X) := z∈M
  have hs (z : X) (hz : z∈M) : z∈T.labels := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hA : keep a := Finset.mem_insert_self ..
  have hB : keep b := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hX : ¬keep x := by simpa only [keep,M,Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro hAx.symm hBx.symm
  obtain ⟨V,hV,_,_,_,_⟩ := trim_selected ho hd M ⟨a,hA⟩ hs
  have hU : U.trimKeep keep=some V := (h.pruned keep hX).trans hV
  have hA' : a∈U.labels := by rw [h.labels]; exact Multiset.mem_cons_of_mem ha
  have hB' : b∈U.labels := by rw [h.labels]; exact Multiset.mem_cons_of_mem hb
  let decEq : DecidableEq X := fun a b => Classical.propDecidable (a=b)
  have counts {s : Multiset X} (hn : s.Nodup) {z : X} (h : z∈s) : @Multiset.count X decEq z s=1 :=
    @Multiset.count_eq_one_of_mem X decEq z s hn h
  have H := Q.trimmed_pair_geometry μ hμ hν keep T V ho hA hB (counts hd ha) (counts hd hb) hV
  have H' := Q.trimmed_pair_geometry μ hμ hν keep U V h.ordered hA hB (counts hd' hA') (counts hd' hB') hU
  exact ⟨H.1.trans H'.1.symm,H.2.trans H'.2.symm⟩

theorem ChoiceResult.empty_to_singleLabels {O : Type} [Fintype O]
    {a : ClockLevel} {T U V : CompactTree (Name O)} {i : ℕ} {q s : Option ClockLevel}
    (ht : T.labels=(active (O := O) ∅).val)
    (h₁ : ChoiceResult (mark i false) a T q U) (h₂ : ChoiceResult (mark i true) a U s V) :
    U.labels.Nodup ∧ V.labels=(active (O := O) {i}).val := by
  let _ : DecidableEq (Name O) := fun a b => Classical.propDecidable (a=b)
  have hX : mark (O := O) i false∉active ∅ := by simp only [active_mark,Finset.notMem_empty,not_false_eq_true]
  have hY : mark (O := O) i true∉active ∅ := by simp only [active_mark,Finset.notMem_empty,not_false_eq_true]
  have hXY : mark (O := O) i false∉insert (mark i true) (active ∅) := by
    rw [Finset.mem_insert,not_or]
    exact ⟨mark_distinct i,hX⟩
  have he := active_insert (O := O) ∅ i
  change active (O := O) {i} = _ at he
  constructor
  · rw [h₁.labels,Multiset.nodup_cons,ht]
    exact ⟨hX,(active ∅).nodup⟩
  · rw [h₂.labels,h₁.labels,ht,he,Finset.insert_val_of_notMem hXY,Finset.insert_val_of_notMem hY,Multiset.cons_swap]

end
end SKSharp.Heat.CompactTree
