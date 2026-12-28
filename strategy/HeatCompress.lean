module
public import HeatCompact

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X T : Type}

def replaceChild (D : T → SumFn T) : List T → (List T → ℝ) → ℝ
  | [], _ => 0
  | a::A, f => D a (fun b => f (b::A)) + replaceChild D A (fun B => f (a::B))

theorem branch_on_list (D : T → SumFn T) (s : T) (v u : ℝ) (A : List T) (f : Multiset T → ℝ) :
    branch D s v (A : Multiset T) u f = replaceChild D A (fun B => f ↑B) +
      (u-(A.length:ℝ)*v)*f (s ::ₘ (A : Multiset T)) := by
  induction A generalizing u f with
  | nil => simp [branch_zero,replaceChild]
  | cons a A ih =>
    change branch D s v (a ::ₘ (A : Multiset T)) u f = _
    rw [branch_cons,ih (u-v) (fun B => f (a ::ₘ B))]
    have hc (x : T) (l : List T) : (↑(x::l) : Multiset T) = x ::ₘ (l : Multiset T) := rfl
    simp only [replaceChild,List.length_cons,Nat.cast_add,Nat.cast_one,hc]
    rw [cons_swap]
    ring

def pad (n : ℕ) (A : Tree X n) : (k : ℕ) → Tree X (n+k)
  | 0 => A
  | k+1 => pad n A k ::ₘ 0

def unaryBirths (a : ℕ → ℝ) (x : X) (n : ℕ) (A : Tree X n) :
    (k : ℕ) → SumFn (Tree X (n+k))
  | 0, _ => 0
  | k+1, f => unaryBirths a x n A k (fun B => f (B ::ₘ 0)) +
      (a (n+k+1)-a (n+k))*f (twig x (n+k) ::ₘ pad n A k ::ₘ 0)

theorem choose_pad (a : ℕ → ℝ) (x : X) (n : ℕ) (A : Tree X n) (k : ℕ) (f : Tree X (n+k) → ℝ) :
    choose a x (n+k) (a (n+k)) (pad n A k) f =
      choose a x n (a n) A (fun B => f (pad n B k)) + unaryBirths a x n A k f := by
  induction k with
  | zero => simp [pad,unaryBirths]
  | succ k ih =>
    change choose a x (n+k+1) (a (n+k+1)) (pad n A k ::ₘ 0) f = _
    rw [choose_succ,branch_cons,branch_zero]
    rw [ih (fun B => f (B ::ₘ 0))]
    simp only [unaryBirths,pad]
    rw [cons_swap]
    ring

theorem unaryBirths_finite (a : ℕ → ℝ) (x : X) (n : ℕ) (A : Tree X n) (k : ℕ) :
    FiniteSum (unaryBirths a x n A k) := by
  induction k with
  | zero => simpa only [unaryBirths,zero_mul] using FiniteSum.scale 0 (FiniteSum.point (pad n A 0))
  | succ k ih =>
    change FiniteSum (fun f => unaryBirths a x n A k (fun B => f (B ::ₘ 0)) +
      (a (n+k+1)-a (n+k))*f (twig x (n+k) ::ₘ pad n A k ::ₘ 0))
    exact (ih.push (fun B => B ::ₘ 0)).plus (.scale _ (.point _))

theorem unaryBirths_empty (a : ℕ → ℝ) (x : X) (n : ℕ) (A : Tree X n) (k : ℕ) (c : ℝ) :
    unaryBirths a x n A k (fun _ => c) = (a (n+k)-a n)*c := by
  induction k with
  | zero => simp [unaryBirths]
  | succ k ih => rw [unaryBirths,ih]; ring

end
end SKSharp.Heat
