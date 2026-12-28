module
public import RowJet
public import Node

@[expose] public section

namespace SKSharp.Signed
noncomputable section

variable {T : Type} {L : SumFn T}

lemma FiniteSum.compose (h : FiniteSum L) {M : T → SumFn T}
    (g : ∀ t, FiniteSum (M t)) : FiniteSum (fun f => L (fun t => M t f)) := by
  induction h with
  | point x => exact g x
  | scale r _ ih => exact .scale r ih
  | plus _ _ ih ik => exact .plus ih ik

lemma FiniteSum.zero (h : FiniteSum L) : L (fun _ => 0) = 0 := by
  induction h <;> simp_all only [mul_zero,add_zero]

lemma FiniteSum.sum {ι : Type} (h : FiniteSum L) (s : Finset ι) (f : ι → T → ℝ) :
    L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi,h.add,ih]

def Supported (L : SumFn T) (p : T → Prop) :=
  ∀ f g, (∀ t, p t → f t = g t) → L f = L g

lemma FiniteSum.differentiate (h : FiniteSum L) {p : T → Prop}
    (hp : Supported L p) (f : T → ℝ → ℝ) (g : T → ℝ)
    {x : ℝ} {s : Set ℝ} (hf : ∀ t, p t → HasDerivWithinAt (f t) (g t) s x) :
    HasDerivWithinAt (fun z => L (fun t => f t z)) (L g) s x := by
  classical
  have he : (fun z => L (fun t => f t z)) =
      (fun z => L (fun t => if p t then f t z else 0)) :=
    funext fun z => hp _ _ fun t ht => (ite_eq_left ht).symm
  rw [he, hp g (fun t => if p t then g t else 0) (fun t ht => (ite_eq_left ht).symm)]
  clear he hp
  induction h with
  | point t =>
    dsimp only
    by_cases ht : p t
    · simpa only [ite_eq_left ht] using hf t ht
    · simp only [ite_eq_right ht]
      exact hasDerivWithinAt_const _ _ _
  | scale r _ ih => exact ih.const_mul r
  | plus _ _ ih ik => exact ih.add ik

end
end SKSharp.Signed

namespace SKSharp.Cavity
noncomputable section

open Finset Signed

structure Kernel (T : Type) where
  add : ℕ → T → SumFn T
  fin : ∀ i t, FiniteSum (add i t)
  swap : ∀ i j t f, add i t (fun u => add j u f) = add j t (fun u => add i u f)

namespace Kernel

variable {T : Type} (K : Kernel T)

def run : List ℕ → T → SumFn T
  | [], t, f => f t
  | i :: l, t, f => K.add i t (fun u => run l u f)

lemma run_perm {l m : List ℕ} (h : l.Perm m) (t : T) (f : T → ℝ) :
    K.run l t f = K.run m t f := by
  induction h generalizing t with
  | nil => rfl
  | cons i _ ih =>
    rw [run,run]
    exact congrArg (K.add i t) (funext ih)
  | swap i j l => exact K.swap j i t (fun u => K.run l u f)
  | trans _ _ ih ik => exact (ih t).trans (ik t)

lemma run_append (l m : List ℕ) (t : T) (f : T → ℝ) :
    K.run (l ++ m) t f = K.run l t (fun u => K.run m u f) := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    simp only [List.cons_append,run]
    exact congrArg (K.add i t) (funext ih)

def apply (A : Labels) (t : T) := K.run A.toList t

@[simp] lemma apply_empty (t : T) (f : T → ℝ) : K.apply ∅ t f = f t := by simp [apply,run]

lemma apply_insert (t : T) {A : Labels} {i : ℕ} (hi : i ∉ A) (f : T → ℝ) :
    K.apply (insert i A) t f = K.apply A t (fun u => K.add i u f) := by
  unfold apply
  rw [K.run_perm ((toList_insert hi).trans
    (List.perm_append_comm (l₁ := [i]) (l₂ := A.toList))), K.run_append]
  rfl

lemma finite_apply (A : Labels) (t : T) : FiniteSum (K.apply A t) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [show K.apply ∅ t = (fun f => f t) from funext (K.apply_empty t)]
    exact FiniteSum.point t
  | insert i A hi ih =>
    rw [show K.apply (insert i A) t =
      (fun f => K.apply A t (fun u => K.add i u f)) from funext (K.apply_insert t hi)]
    exact ih.compose (K.fin i)

lemma supported_apply {p : Labels → T → Prop} {t : T} (pt : p ∅ t)
    (step : ∀ A u, p A u → ∀ i ∉ A, Supported (K.add i u) (p (insert i A))) (A : Labels) :
    Supported (K.apply A t) (p A) := by
  induction A using Finset.induction_on with
  | empty =>
    intro f g h
    simpa only [K.apply_empty] using h t pt
  | insert i A hi ih =>
    intro f g h
    rw [K.apply_insert t hi,K.apply_insert t hi]
    exact ih _ _ (fun u hu => step A u hu i hi f g h)

def ofChoices {X : Type} (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (pair : ℕ → List X) :
    Kernel (Tree X n) where
  add i := many a n w (pair i)
  fin i t := by
    induction pair i generalizing t with
    | nil => exact .point t
    | cons x l ih => exact (finite_choose a x n w t).compose ih
  swap i j t f := by
    have h (l m : List X) (t : Tree X n) :
        many a n w l t (fun u => many a n w m u f) = many a n w (l ++ m) t f := by
      induction l generalizing t with
      | nil => rfl
      | cons x l ih =>
        simp only [many, List.cons_append]
        exact congrArg (choose a x n w t) (funext ih)
    rw [h,h]
    exact permute a n w List.perm_append_comm t f

end Kernel
end
end SKSharp.Cavity
