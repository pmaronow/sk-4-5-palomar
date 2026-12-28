module
public import SKUpper.Assemblies.VI.ReservedScalarPaidForkBlockV1
import all SKUpper.Assemblies.VI.ReservedScalarOccupiedForkV1
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route

open ScalarOccupiedForkTree
open private mem_scalarLeftLeaves mem_scalarRightLeaves
  from SKUpper.Assemblies.VI.ReservedScalarOccupiedForkV1

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem mem_tiedFourLeft_iff {α β : Type} (L : List (α ⊕ β)) (x : α) :
    x ∈ reservedScalarLeftLeavesV5 L ↔ Sum.inl x ∈ L := by
  refine ⟨mem_scalarLeftLeaves,?_⟩
  intro hx
  exact List.mem_filterMap.mpr ⟨Sum.inl x,hx,rfl⟩

private theorem mem_tiedFourRight_iff {α β : Type} (L : List (α ⊕ β)) (x : β) :
    x ∈ reservedScalarRightLeavesV5 L ↔ Sum.inr x ∈ L := by
  refine ⟨mem_scalarRightLeaves,?_⟩
  intro hx
  exact List.mem_filterMap.mpr ⟨Sum.inr x,hx,rfl⟩

private theorem tiedFour_sumCard {α β : Type} (L : List (α ⊕ β)) :
    (@List.toFinset _ (Classical.decEq _) L).card = (reservedScalarLeftLeavesV5 L).toFinset.card +
      (reservedScalarRightLeavesV5 L).toFinset.card := by
  let al : α ↪ α ⊕ β := ⟨Sum.inl,Sum.inl_injective⟩
  let br : β ↪ α ⊕ β := ⟨Sum.inr,Sum.inr_injective⟩
  let A := (reservedScalarLeftLeavesV5 L).toFinset.map al
  let B := (reservedScalarRightLeavesV5 L).toFinset.map br
  have he : @List.toFinset _ (Classical.decEq _) L = A ∪ B := by
    ext z
    cases z with
    | inl a => simp [A,B,al,br,mem_tiedFourLeft_iff]
    | inr b => simp [A,B,al,br,mem_tiedFourRight_iff]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨b,_,he⟩ := Finset.mem_map.mp hz'
    change Sum.inr b = Sum.inl a at he
    cases he
  rw [he,Finset.card_union_of_disjoint hd]
  simp [A,B]

theorem tiedFour_occupiedTerminalBlocks_eq_card {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) :
    (scalarOccupiedForkTree T L).terminalBlocks = L.toFinset.card := by
  induction T with
  | leaf =>
    cases L with
    | nil => rfl
    | cons x L =>
      have h : @List.toFinset _ (Classical.decEq _) (x :: L) = {x} := by
        ext y
        have : y = x := Subsingleton.elim _ _
        simp [this]
      have hCard := congrArg Finset.card h
      simpa [scalarOccupiedForkTree,terminalBlocks] using hCard.symm
  | advance _ ih =>
    exact ih L
  | fork U V hu hv =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    have h := tiedFour_sumCard L
    change (@List.toFinset _ (Classical.decEq _) L).card = A.toFinset.card + B.toFinset.card at h
    simp only [scalarOccupiedForkTree]
    change (if A = [] then scalarOccupiedForkTree V B
      else if B = [] then scalarOccupiedForkTree U A
      else .fork _ (scalarOccupiedForkTree U A) (scalarOccupiedForkTree V B)).terminalBlocks = _
    split_ifs with hA hB
    · rw [hv]
      simpa only [hA,List.toFinset_nil,Finset.card_empty,zero_add] using h.symm
    · rw [hu]
      simpa only [hB,List.toFinset_nil,Finset.card_empty,add_zero] using h.symm
    · rw [terminalBlocks,hu,hv]
      exact h.symm

end SKUpper.Route
