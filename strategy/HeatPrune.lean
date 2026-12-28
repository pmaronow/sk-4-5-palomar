module
public import HeatTree
public import RowSupport

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat.Cascade
noncomputable section

open FourPapersCommon Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]

def observe (d : Cascade S I X) (f : X → S → ℝ) : Cascade S I X :=
  {d with observation := f}

theorem potential_observe (d : Cascade S I X) (f : X → S → ℝ) (n : ℕ) :
    (d.observe f).potential n = d.potential n := rfl

theorem value_observe_congr (d : Cascade S I X) (f g : X → S → ℝ)
    (n : ℕ) (u : ℝ) (T : Tree X n) (h : ∀ x ∈ labels n T, f x = g x) (H : FiniteStateField S) :
    (d.observe f).value n u T H = (d.observe g).value n u T H := by
  induction n generalizing u H with
  | zero =>
    rw [value_zero,value_zero]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hM : T.map (fun x => f x σ) = T.map (fun x => g x σ) :=
      Multiset.map_congr rfl (fun x hx => congrFun (h x hx) σ)
    exact congrArg (fun M : Multiset ℝ => Real.exp (H σ+d.energy σ)*M.prod) hM
  | succ n ih =>
    rw [value_succ,value_succ,potential_observe,potential_observe]
    change node (d.potential (n+1) H) _ (d.mass n) u T = node (d.potential (n+1) H) _ (d.mass n) u T
    unfold node
    congr 2
    apply Multiset.map_congr rfl
    intro child hchild
    apply congrArg (fun J => average (d.edge n) J H)
    funext Y
    apply ih _ _ _ Y
    intro x hx
    apply h x
    exact Multiset.mem_bind.mpr ⟨child,hchild,hx⟩

private theorem prod_filter_eq {T : Type} (f : T → ℝ) (keep : T → Prop)
    (hf : ∀ x, ¬keep x → f x = 1) (A : Multiset T) :
    (A.map f).prod = ((A.filter keep).map f).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    by_cases hx : keep x
    · rw [filter_cons_of_pos _ hx,map_cons,prod_cons,map_cons,prod_cons,ih]
    · rw [filter_cons_of_neg _ hx,map_cons,prod_cons,hf x hx,one_mul,ih]

private theorem node_shift {T : Type} (U : ℝ) (E : T → ℝ) (v u : ℝ) (A : Multiset T) :
    Real.exp (v*U)*node U E v (u-v) A = node U E v u A := by
  unfold node
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

variable [Nonempty S]

theorem value_prune (d : Cascade S I X) (keep : X → Prop)
    (hkeep : ∀ x, ¬keep x → ∀ σ, d.observation x σ = 1)
    (n : ℕ) (u : ℝ) (A : Tree X n) (H : FiniteStateField S) :
    d.value n u A H = d.value n u (prune keep n A) H := by
  induction n generalizing u H with
  | zero =>
    rw [value_zero,value_zero]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show prune keep 0 A = A.filter keep from rfl,
      prod_filter_eq (fun x => d.observation x σ) keep (fun x hx => hkeep x hx σ) A]
  | succ n ih =>
    let v := d.mass n
    let U := d.potential (n+1) H
    let E (B : Tree X n) := average (d.edge n) (d.value n v B) H
    let P := prune keep n
    have hC (B : Tree X n) : E B = E (P B) := by
      apply congrArg (fun f => average (d.edge n) f H)
      funext Y
      exact ih v B Y
    have h0 : E 0 = Real.exp (v*U) := by
      have h := funext (fun Y => d.value_empty n v Y (fun hn => by rw [show v = d.mass n from rfl,hn,d.mass_one]))
      change average (d.edge n) (d.value n v 0) H = _
      rw [h]
      exact d.edge_normalizer n H
    change node U E v u A = node U E v u (trim P A)
    induction A using Multiset.induction_on generalizing u with
    | empty => simp [trim]
    | cons B A ihA =>
      rw [trim_cons,node_cons,hC B,ihA (u-v)]
      by_cases hB : P B = 0
      · rw [graft,ite_eq_left hB,hB,h0,node_shift]
      · rw [graft,ite_eq_right hB,node_cons]

end
end SKSharp.Heat.Cascade
