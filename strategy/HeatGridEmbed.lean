module
public import HeatGridNodes
public import HeatGridLayout

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat.CompactTree
noncomputable section

variable {X : Type}

mutual

  def orderedForks : CompactTree X → Prop
    | .leaf _ => True
    | .fork q ts => orderedForest q ts
  def orderedForest (lower : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts =>
      (∀ q cs, t = .fork q cs → lower < q) ∧ orderedForks t ∧ orderedForest lower ts
end

mutual
  def forkNodes : CompactTree X → Finset ClockLevel
    | .leaf _ => ∅
    | .fork q ts => insert q (forestForkNodes ts)
  def forestForkNodes : CompactForest X → Finset ClockLevel
    | .nil => ∅
    | .cons t ts => forkNodes t ∪ forestForkNodes ts
end

namespace GridNodes

def fits (S : Heat.GridNodes) (h : ℕ) (t : CompactTree X) : Prop :=
  ∀ q cs, t = .fork q cs → ∃ j, 0 < j ∧ j ≤ h ∧ S.clock j = q

theorem fits_root (S : Heat.GridNodes) {t : CompactTree X} (ht : forkNodes t ⊆ S.nodes) :
    fits S S.height t := by
  intro q cs h
  apply S.exists_clock
  exact ht (by simp [h,forkNodes])

mutual
  theorem embed (S : Heat.GridNodes) : (t : CompactTree X) → (h : ℕ) →
      forkNodes t ⊆ S.nodes → orderedForks t → fits S h t →
      ∃ A : GridTree X h, GridTree.compact S.clock A = t
    | .leaf A, h, _, _, _ => by
      have he : ∃ B : GridTree X (0+h), GridTree.compact S.clock B = .leaf A :=
        ⟨.delay (.leaf A) h,rfl⟩
      exact Eq.mp (congrArg (fun j => ∃ B : GridTree X j, GridTree.compact S.clock B = .leaf A) (Nat.zero_add h)) he
    | .fork q ts, h, hS, ho, hf => by
      obtain ⟨j,hj,hjh,hq⟩ := hf q ts rfl
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hjh
      have hF : forestForkNodes ts ⊆ S.nodes := (Finset.subset_insert _ _).trans hS
      obtain ⟨A,hA⟩ := embedForest S ts j q hq hF ho
      exact ⟨.delay (.fork A) k,congrArg₂ CompactTree.fork hq hA⟩
  theorem embedForest (S : Heat.GridNodes) : (ts : CompactForest X) → (h : ℕ) → (q : ClockLevel) →
      S.clock (h+1) = q → forestForkNodes ts ⊆ S.nodes → orderedForest q ts →
      ∃ A : GridForest X h, GridTree.compactForest S.clock A = ts
    | .nil, _, _, _, _, _ => ⟨.nil,rfl⟩
    | .cons t ts, h, q, hq, hS, ho => by
      have hT : forkNodes t ⊆ S.nodes := Finset.Subset.trans Finset.subset_union_left hS
      have hf : fits S h t := by
        intro r cs hr
        have hrS : r ∈ S.nodes := hT (by simp [hr,forkNodes])
        have hrq : q < r := ho.1 r cs hr
        obtain ⟨i,hi,_,he⟩ := S.exists_clock hrS
        refine ⟨i,hi,le_of_not_gt (fun hh => hrq.not_ge ?_),he⟩
        rw [← hq,← he]
        exact S.clock_antitone (by omega)
      obtain ⟨A,hA⟩ := embed S t h hT ho.2.1 hf
      obtain ⟨B,hB⟩ := embedForest S ts h q hq (Finset.Subset.trans Finset.subset_union_right hS) ho.2.2
      exact ⟨.cons A B,congrArg₂ CompactForest.cons hA hB⟩
end

theorem embed_root (S : Heat.GridNodes) (t : CompactTree X) (ht : forkNodes t ⊆ S.nodes)
    (ho : orderedForks t) : ∃ A : GridTree X S.height, GridTree.compact S.clock A = t :=
  GridNodes.embed S t _ ht ho (GridNodes.fits_root S ht)

end GridNodes
end
end SKSharp.Heat.CompactTree
