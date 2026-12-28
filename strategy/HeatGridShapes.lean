module
public import HeatCompress

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open Signed

mutual

  inductive GridTree (X : Type) : ℕ → Type
    | leaf (marks : Multiset X) : GridTree X 0
    | fork {n : ℕ} (children : GridForest X n) : GridTree X (n+1)
    | delay {n : ℕ} (t : GridTree X n) (k : ℕ) : GridTree X (n+k)

  inductive GridForest (X : Type) : ℕ → Type
    | nil {n : ℕ} : GridForest X n
    | cons {n : ℕ} (t : GridTree X n) (ts : GridForest X n) : GridForest X n
end

namespace GridTree

variable {X : Type}

mutual
  def expand : {n : ℕ} → GridTree X n → Tree X n
    | _, .leaf A => A
    | _, .fork ts => (expandForest ts : Multiset _)
    | _, .delay t k => pad _ (expand t) k

  def expandForest : {n : ℕ} → GridForest X n → List (Tree X n)
    | _, .nil => []
    | _, .cons t ts => expand t :: expandForest ts
end

mutual
  def compact (q : ℕ → ClockLevel) : {n : ℕ} → GridTree X n → CompactTree X
    | _, .leaf A => .leaf A
    | _, @GridTree.fork _ n ts => .fork (q (n+1)) (compactForest q ts)
    | _, .delay t _ => compact q t

  def compactForest (q : ℕ → ClockLevel) : {n : ℕ} → GridForest X n → CompactForest X
    | _, .nil => .nil
    | _, .cons t ts => .cons (compact q t) (compactForest q ts)
end

def twig (x : X) : (n : ℕ) → GridTree X n
  | 0 => .leaf (x ::ₘ 0)
  | n+1 => .delay (twig x n) 1

theorem expand_twig (x : X) (n : ℕ) : expand (twig x n) = Signed.twig x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : expand (twig x (n+1)) = expand (twig x n) ::ₘ 0 := rfl
    rw [he,ih]
    rfl

def length {n : ℕ} (ts : GridForest X n) : ℕ := (expandForest ts).length

def birthAlong (a : ℕ → ℝ) (x : X) {n : ℕ} (t : GridTree X n) : (k : ℕ) → (GridTree X (n+k) → ℝ) → ℝ
  | 0, _ => 0
  | k+1, f => birthAlong a x t k (fun u => f (.delay u 1)) +
      (a (n+k+1)-a (n+k))*f (.fork (.cons (.delay t k) (.cons (twig x (n+k)) .nil)))

mutual
  def choose (a : ℕ → ℝ) (x : X) : {n : ℕ} → GridTree X n → (GridTree X n → ℝ) → ℝ
    | _, .leaf A, f => a 0 * f (.leaf (x ::ₘ A))
    | _, @GridTree.fork _ n ts, f => chooseForest a x ts (fun us => f (.fork us)) +
      (a (n+1)-(length ts:ℝ)*a n)*f (.fork (.cons (twig x n) ts))
    | _, .delay t k, f => choose a x t (fun u => f (.delay u k)) + birthAlong a x t k f

  def chooseForest (a : ℕ → ℝ) (x : X) : {n : ℕ} → GridForest X n → (GridForest X n → ℝ) → ℝ
    | _, .nil, _ => 0
    | _, .cons t ts, f => choose a x t (fun u => f (.cons u ts)) + chooseForest a x ts (fun us => f (.cons t us))
end

theorem birthAlong_expand (a : ℕ → ℝ) (x : X) {n : ℕ} (t : GridTree X n)
    (k : ℕ) (f : Tree X (n+k) → ℝ) :
    birthAlong a x t k (fun s => f (expand s)) = unaryBirths a x n (expand t) k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [birthAlong,unaryBirths]
    change birthAlong a x t k (fun s => f (expand s ::ₘ 0)) +
      (a (n+k+1)-a (n+k))*f (pad n (expand t) k ::ₘ expand (twig x (n+k)) ::ₘ 0) = _
    rw [ih (fun B => f (B ::ₘ 0)),expand_twig x (n+k),cons_swap (pad n (expand t) k)]

mutual
  theorem choose_expand (a : ℕ → ℝ) (x : X) : {n : ℕ} → (t : GridTree X n) →
      (fun f => choose a x t (fun s => f (expand s))) = Signed.choose a x n (a n) (expand t)
    | _, .leaf A => rfl
    | _, @GridTree.fork _ n ts => by
      funext f
      rw [choose]
      change chooseForest a x ts (fun us => f (↑(expandForest us))) +
        (a (n+1)-(length ts:ℝ)*a n)*f (expand (twig x n) ::ₘ ↑(expandForest ts)) = _
      have hF := congrFun (chooseForest_expand a x ts) (fun Bs => f (Bs : Multiset (Tree X n)))
      rw [hF,expand_twig x n]
      change _ = Signed.choose a x (n+1) (a (n+1)) ↑(expandForest ts) f
      rw [choose_succ,branch_on_list]
      rfl
    | _, @GridTree.delay _ n t k => by
      funext f
      rw [choose,birthAlong_expand]
      change choose a x t (fun u => f (pad n (expand u) k)) + unaryBirths a x n (expand t) k f = _
      rw [congrFun (choose_expand a x t) (fun B => f (pad n B k))]
      exact (choose_pad a x n (expand t) k f).symm

  theorem chooseForest_expand (a : ℕ → ℝ) (x : X) : {n : ℕ} → (ts : GridForest X n) →
      (fun f => chooseForest a x ts (fun us => f (expandForest us))) =
        replaceChild (Signed.choose a x n (a n)) (expandForest ts)
    | _, .nil => rfl
    | _, .cons t ts => by
      funext f
      rw [chooseForest]
      change choose a x t (fun u => f (expand u :: expandForest ts)) +
        chooseForest a x ts (fun us => f (expand t :: expandForest us)) = _
      rw [congrFun (choose_expand a x t) (fun B => f (B :: expandForest ts)),
        congrFun (chooseForest_expand a x ts) (fun Bs => f (expand t :: Bs))]
      rfl
end

def run (a : ℕ → ℝ) {n : ℕ} : List X → GridTree X n → (GridTree X n → ℝ) → ℝ
  | [], t, f => f t
  | x::xs, t, f => choose a x t (fun u => run a xs u f)

theorem run_expand (a : ℕ → ℝ) {n : ℕ} (xs : List X) (t : GridTree X n) (f : Tree X n → ℝ) :
    run a xs t (fun u => f (expand u)) = Signed.many a n (a n) xs (expand t) f := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [run,Signed.many,ih]
    exact congrFun (choose_expand a x t) (fun B => Signed.many a n (a n) xs B f)

end GridTree
end
end SKSharp.Heat
