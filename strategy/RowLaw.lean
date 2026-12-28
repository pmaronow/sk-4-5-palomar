module
public import RowKernel
public import RowCumulant

@[expose] public section

namespace SKSharp.Cavity
noncomputable section

open Finset Signed
open scoped Nat

structure Marked (T : Type) where
  K : Kernel T
  base : T
  valid : Labels → T → Prop
  m : T → ScalarMoment
  W : Bool → Labels → Labels → T → ℝ → ℝ
  start : valid ∅ base
  next : ∀ A t, valid A t → ∀ i ∉ A, Supported (K.add i t) fun u =>
    valid (insert i A) u ∧ ∀ b S, S ⊆ A → m u b S = m t b S
  norm : ∀ A t, valid A t → m t false ∅ = 1
  factor : ∀ A t, valid A t → ∀ b U, U ⊆ A →
    W b A U t 0 = m t b U * W false A ∅ t 0
  heat : ∀ A t, valid A t → ∀ b U, U ⊆ A → ∀ i ∉ A, ∀ x ∈ I,
    HasDerivWithinAt (W b A U t)
      (K.add i t (fun u => W b (insert i A) (insert i U) u x)) I x

namespace Marked

variable {T : Type} (D : Marked T)

def B (A : Labels) (x : ℝ) : ℝ := D.K.apply A D.base fun t => D.W true A A t x

def C (S V : Labels) (x : ℝ) : ℝ :=
  D.K.apply (S ∪ V) D.base fun t => cumulant (D.m t) S * D.W false (S ∪ V) V t x

lemma on_valid (A : Labels) : Supported (D.K.apply A D.base) (D.valid A) := by
  apply D.K.supported_apply D.start
  intro V u hu i hi f g h
  exact D.next V u hu i hi f g (fun y hy => h y hy.1)

lemma streamB : Streaming ∅ D.B := by
  intro A _ i hi x hx
  have ha : i ∉ A := fun h => hi (mem_union_right _ h)
  unfold B
  rw [D.K.apply_insert _ ha]
  exact (D.K.finite_apply A _).differentiate (D.on_valid A) _ _
    (fun t ht => D.heat A t ht true A (Subset.refl A) i ha x hx)

lemma streamC (S : Labels) : Streaming S (D.C S) := by
  intro V _ i hi x hx
  unfold C
  rw [union_insert, D.K.apply_insert _ hi]
  refine (D.K.finite_apply (S ∪ V) D.base).differentiate (D.on_valid (S ∪ V))
    (fun t z => cumulant (D.m t) S * D.W false (S ∪ V) V t z) _ ?_
  intro t ht
  have he := (D.heat _ t ht false V subset_union_right i hi x hx).const_mul
    (cumulant (D.m t) S)
  rw [← (D.K.fin i t).mul] at he
  have heq : D.K.add i t (fun u => cumulant (D.m t) S *
               D.W false (insert i (S ∪ V)) (insert i V) u x) =
      D.K.add i t (fun u => cumulant (D.m u) S *
               D.W false (insert i (S ∪ V)) (insert i V) u x) := by
    apply D.next _ t ht i hi
    intro u hu
    rw [cumulant_congr (A := S) (m := D.m u) (m' := D.m t)
      (fun b U hU => hu.2 b U (hU.trans subset_union_left))]
  rw [heq] at he
  exact he

lemma split (A : Labels) : D.B A 0 = ∑ S ∈ A.powerset, D.C S (A \ S) 0 := by
  calc
    _ = D.K.apply A D.base (fun t => ∑ S ∈ A.powerset,
        cumulant (D.m t) S * D.W false A (A \ S) t 0) := by
      apply D.on_valid A
      intro t ht
      rw [D.factor A t ht true _ (Subset.refl A), separate _ (D.norm A t ht),sum_mul]
      refine sum_congr rfl fun S _ => ?_
      rw [D.factor A t ht false _ sdiff_subset,mul_assoc]
    _ = _ := by
      rw [(D.K.finite_apply A D.base).sum A.powerset
        (fun S t => cumulant (D.m t) S * D.W false A (A \ S) t 0)]
      refine sum_congr rfl fun S hS => ?_
      rw [C,union_sdiff_of_subset (mem_powerset.mp hS)]

def flow : PairFlow where
  B := D.B
  C := D.C
  db := D.streamB
  dc := D.streamC
  atZero := D.split

theorem expansion (P : Labels) (k : ℕ) (hk : k+1 ≤ P.card) (b : ℝ) (r : ℕ → ℝ)
    (hb : ∀ A : Labels, A.card = k+1 → ∀ x ∈ I, |D.B A x| ≤ b)
    (hr : ∀ S V : Labels, Disjoint S V → S.card + V.card = k+1 →
      ∀ x ∈ I, |D.C S V x| ≤ r S.card) :
    |D.W true ∅ ∅ D.base 1 - ∑ j ∈ range (k+1),
         poolAverage P j (fun S => D.K.apply S D.base
          (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
      b / (k ! : ℝ) + ∑ j ∈ range (k+1), r j / ((k-j)! : ℝ) / (j ! : ℝ) := by
  simpa only [PairFlow.coeff, flow, B, C, Kernel.apply_empty, union_empty] using
    D.flow.expansion P k hk b r hb hr

end Marked
end
end SKSharp.Cavity
