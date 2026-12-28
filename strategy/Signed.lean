module
public import Mathlib

@[expose] public section

open Multiset
open scoped Classical
namespace SKSharp.Signed
noncomputable section

abbrev SumFn (T : Type) := (T → ℝ) → ℝ

inductive FiniteSum {T : Type} : SumFn T → Prop
  | point (x : T) : FiniteSum (fun f => f x)
  | scale {L : SumFn T} (r : ℝ) (h : FiniteSum L) : FiniteSum (fun f => r * L f)
  | plus {L K : SumFn T} (h : FiniteSum L) (k : FiniteSum K) :
      FiniteSum (fun f => L f + K f)

variable {T Y : Type} {L K : SumFn T}

lemma FiniteSum.push (h : FiniteSum L) (g : T → Y) :
    FiniteSum (fun f : Y → ℝ => L (fun t => f (g t))) := by
  induction h with
  | point x => exact .point (g x)
  | scale r h ih => exact .scale r ih
  | plus _ _ ih ik => exact .plus ih ik

lemma FiniteSum.add (h : FiniteSum L) (f g : T → ℝ) :
    L (fun x => f x + g x) = L f + L g := by
  induction h <;> simp_all only [mul_add]
  ring

lemma FiniteSum.mul (h : FiniteSum L) (r : ℝ) (f : T → ℝ) :
    L (fun x => r * f x) = r * L f := by
  induction h <;> simp_all only <;> ring

lemma FiniteSum.swap {M : SumFn Y} (h : FiniteSum L) (k : FiniteSum M)
    (f : T → Y → ℝ) :
    L (fun t => M (f t)) = M (fun y => L (fun t => f t y)) := by
  induction h with
  | point x => rfl
  | scale r _ ih => exact (congrArg (r * ·) ih).trans (k.mul _ _).symm
  | plus _ _ ih ik => exact (congrArg₂ (·+·) ih ik).trans (k.add _ _).symm

def liftNode (D : T → SumFn T) (K : SumFn T) (v : ℝ) (A : Multiset T) :
    ℝ → SumFn (Multiset T) :=
  A.recOn (C := fun _ => ℝ → SumFn (Multiset T))
    (fun u f => u * K (fun b => f (b ::ₘ 0)))
    (fun a t rest u f =>
      D a (fun b => f (b ::ₘ t)) + rest (u-v) (fun r => f (a ::ₘ r))) (by
        intro a b t rest
        apply heq_of_eq
        funext u f
        dsimp only
        have h₁ : (fun z => f (z ::ₘ b ::ₘ t)) = (fun z => f (b ::ₘ z ::ₘ t)) := by
          funext z
          rw [cons_swap]
        have h₂ : (fun z => f (z ::ₘ a ::ₘ t)) = (fun z => f (a ::ₘ z ::ₘ t)) := by
          funext z
          rw [cons_swap]
        have h₃ : (fun r => f (a ::ₘ b ::ₘ r)) = (fun r => f (b ::ₘ a ::ₘ r)) := by
          funext r
          rw [cons_swap]
        rw [h₁,h₂,h₃,add_left_comm])

def branch (D : T → SumFn T) (s : T) := liftNode D (fun f => f s)

lemma lift_cons (D : T → SumFn T) (K : SumFn T) (v : ℝ) (A : Multiset T)
    (u : ℝ) (a : T) (f : Multiset T → ℝ) :
    liftNode D K v (a ::ₘ A) u f =
      D a (fun b => f (b ::ₘ A)) + liftNode D K v A (u-v) (fun r => f (a ::ₘ r)) := by
  simp only [liftNode, recOn_cons]

theorem finite_lift (D : T → SumFn T) (K : SumFn T) (v : ℝ) (A : Multiset T)
    (u : ℝ) (hD : ∀ a, FiniteSum (D a)) (hK : FiniteSum K) :
    FiniteSum (liftNode D K v A u) := by
  induction A using Multiset.induction_on generalizing u with
  | empty => exact .scale u (hK.push (fun b => b ::ₘ 0))
  | cons a A ih =>
    rw [show liftNode D K v (a ::ₘ A) u = _ from funext (lift_cons D K v A u a)]
    exact .plus ((hD a).push (fun b => b ::ₘ A))
      ((ih (u-v)).push (fun r => a ::ₘ r))

variable (D E : T → SumFn T) (s t : T) (v : ℝ) (A : Multiset T) (u : ℝ)

@[simp] lemma branch_zero (f : Multiset T → ℝ) :
    branch D s v 0 u f = u * f (s ::ₘ 0) := rfl

lemma branch_cons (a : T) (f : Multiset T → ℝ) :
    branch D s v (a ::ₘ A) u f =
      D a (fun b => f (b ::ₘ A)) + branch D s v A (u-v) (fun r => f (a ::ₘ r)) := by
  exact lift_cons D _ v A u a f

lemma finite_branch (hD : ∀ a, FiniteSum (D a)) :
    FiniteSum (branch D s v A u) := by
  exact finite_lift D _ v A u hD (.point s)

lemma branch_mass (hD : ∀ a, D a (fun _ => 1) = v) :
    branch D s v A u (fun _ => 1) = u := by
  induction A using Multiset.induction_on generalizing u with
  | empty => simp
  | cons a A ih => rw [branch_cons, hD, ih]; ring

lemma affine (w : ℝ) (f : Multiset T → ℝ) :
    branch D s v A u f = w * f (s ::ₘ A) + branch D s v A (u-w) f := by
  induction A using Multiset.induction_on generalizing u f with
  | empty => simp only [branch_zero]; ring
  | cons a A ih =>
    rw [branch_cons,branch_cons,ih (u-v),sub_right_comm u v w,cons_swap s a]
    ring

lemma branch_exchange (hD : ∀ a, FiniteSum (D a)) (hE : ∀ a, FiniteSum (E a))
    (same : ∀ a f, D a (fun b => E b f) = E a (fun b => D b f))
    (fresh : ∀ f, D t f = E s f) (f : Multiset T → ℝ) :
    branch D s v A u (fun B => branch E t v B u f) =
      branch E t v A u (fun B => branch D s v B u f) := by
  induction A using Multiset.induction_on generalizing u f with
  | empty =>
    simp only [branch_zero, branch_cons]
    rw [fresh, cons_swap s t]
  | cons a A ih =>
    simp only [branch_cons]
    rw [(hD a).add,(hE a).add,(finite_branch D s v A (u-v) hD).add,
        (finite_branch E t v A (u-v) hE).add,same]
    have h₁ := (hD a).swap (finite_branch E t v A (u-v) hE)
      (fun b B => f (b ::ₘ B))
    have h₂ := (hE a).swap (finite_branch D s v A (u-v) hD)
      (fun b B => f (b ::ₘ B))
    have h₃ := ih (u-v) (fun B => f (a ::ₘ B))
    rw [h₁,h₂,h₃]
    ring

section Pruning
variable [Zero T]

def trim (P : T → T) (A : Multiset T) := (A.map P).filter (· ≠ 0)

def graft (a : T) (A : Multiset T) := if a = 0 then A else a ::ₘ A

lemma trim_cons (P : T → T) (a : T) :
    trim P (a ::ₘ A) = graft (P a) (trim P A) := by
  by_cases h : P a = 0 <;> simp [trim,graft,h]

lemma branch_prune (P : T → T) (hs : P s = s) (hne : s ≠ 0)
    (hD : ∀ a f, D a (fun b => f (P b)) = D (P a) f)
    (h0 : ∀ f, D 0 f = v * f s)
    (hnz : ∀ a f g, (∀ b, b ≠ 0 → f b = g b) → D a f = D a g) (f : Multiset T → ℝ) :
    branch D s v A u (fun B => f (trim P B)) = branch D s v (trim P A) u f := by
  induction A using Multiset.induction_on generalizing u f with
  | empty =>
    rw [branch_zero,trim_cons,hs,graft,ite_eq_right hne]
    rfl
  | cons a A ih =>
    rw [branch_cons]
    simp only [trim_cons]
    rw [hD a (fun b => f (graft b (trim P A))),
        ih (u-v) (fun B => f (graft (P a) B))]
    by_cases h : P a = 0
    · rw [h,h0]
      simp only [graft,ite_true,ite_eq_right hne]
      exact (affine D s v (trim P A) u v f).symm
    · simp only [graft,ite_eq_right h,branch_cons]
      congr 1
      apply hnz
      intro b hb
      rw [ite_eq_right hb]

end Pruning

abbrev Tree (X : Type) (n : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) (Multiset X) (fun _ T => Multiset T) n

instance treeZero (X : Type) (n) : Zero (Tree X n) where
  zero := match n with
    | 0 => (0 : Multiset X)
    | j+1 => (0 : Multiset (Tree X j))

variable {X : Type} (a : ℕ → ℝ) (x y : X)

def twig : (n : ℕ) → Tree X n
  | 0 => x ::ₘ 0
  | n+1 => twig n ::ₘ 0

def choose : (n : ℕ) → ℝ → Tree X n → SumFn (Tree X n)
  | 0, w, A, f => w * f (x ::ₘ A)
  | n+1, w, A, f =>
    branch (choose n (a n)) (twig x n) (a n) A w f

def prune (keep : X → Prop) : (n : ℕ) → Tree X n → Tree X n
  | 0, A => Multiset.filter keep A
  | n+1, A => trim (prune keep n) A

lemma choose_succ (n : ℕ) (w : ℝ) (A : Multiset (Tree X n)) :
    choose a x (n+1) w A = branch (choose a x n (a n)) (twig x n) (a n) A w := rfl

lemma finite_choose (n : ℕ) (w : ℝ) (A : Tree X n) :
    FiniteSum (choose a x n w A) := by
  induction n generalizing w with
  | zero => exact .scale w (.point (x ::ₘ A))
  | succ n ih =>
    rw [choose_succ]
    exact finite_branch _ _ _ _ _ (ih (a n))

lemma total_mass (n : ℕ) (w : ℝ) (A : Tree X n) :
    choose a x n w A (fun _ => 1) = w := by
  induction n generalizing w with
  | zero => exact mul_one _
  | succ n ih =>
    rw [choose_succ]
    exact branch_mass _ _ _ _ _ (ih (a n))

lemma on_blank (n : ℕ) (w : ℝ) (f : Tree X n → ℝ) :
    choose a x n w 0 f = w * f (twig x n) := by cases n <;> rfl

lemma on_twig (n : ℕ) (w : ℝ) (f : Tree X n → ℝ) :
    choose a x n w (twig y n) f = choose a y n w (twig x n) f := by
  induction n generalizing w with
  | zero =>
    change w * f (x ::ₘ y ::ₘ 0) = w * f (y ::ₘ x ::ₘ 0)
    rw [cons_swap]
  | succ n ih =>
    rw [choose_succ,choose_succ]
    simp only [twig,branch_cons,branch_zero]
    rw [ih,cons_swap]

theorem exchange (n : ℕ) (w : ℝ) (A : Tree X n) (f : Tree X n → ℝ) :
    choose a x n w A (fun B => choose a y n w B f) =
      choose a y n w A (fun B => choose a x n w B f) := by
  induction n generalizing w with
  | zero =>
    change w * (w * f (y ::ₘ x ::ₘ A)) = w * (w * f (x ::ₘ y ::ₘ A))
    rw [cons_swap]
  | succ n ih =>
    simp only [choose_succ]
    exact branch_exchange _ _ _ _ _ _ _ (finite_choose a x n _) (finite_choose a y n _)
      (ih (a n)) (on_twig a x y n _) f

lemma twig_ne (n : ℕ) : twig x n ≠ 0 := by
  cases n with
  | zero => exact cons_ne_zero
  | succ n => exact cons_ne_zero

lemma prune_twig (keep : X → Prop) (hx : keep x) (n : ℕ) :
    prune keep n (twig x n) = twig x n := by
  induction n with
  | zero =>
    change Multiset.filter keep (x ::ₘ 0) = x ::ₘ 0
    rw [filter_cons_of_pos 0 hx, filter_zero]
  | succ n ih =>
    simp only [prune,twig,trim_cons,ih]
    rw [graft, ite_eq_right (twig_ne x n)]
    rfl

lemma support (n : ℕ) (w : ℝ) (A : Tree X n) (f g : Tree X n → ℝ)
    (h : ∀ B, B ≠ 0 → f B = g B) :
    choose a x n w A f = choose a x n w A g := by
  cases n with
  | zero => exact congrArg (w * ·) (h (x ::ₘ A) cons_ne_zero)
  | succ n =>
    change Multiset (Tree X n) at A
    rw [choose_succ]
    induction A using Multiset.induction_on with
    | empty => exact congrArg (w * ·) (h (twig x n ::ₘ 0) cons_ne_zero)
    | cons b B =>
      rw [branch_cons,branch_cons]
      have h₁ : (fun c => f (c ::ₘ B)) = (fun c => g (c ::ₘ B)) :=
        funext (fun _ => h _ cons_ne_zero)
      have h₂ : (fun C => f (b ::ₘ C)) = (fun C => g (b ::ₘ C)) :=
        funext (fun _ => h _ cons_ne_zero)
      rw [h₁,h₂]

theorem deletion (keep : X → Prop) (hx : keep x) (n : ℕ) (w : ℝ)
    (A : Tree X n) (f : Tree X n → ℝ) :
    choose a x n w A (fun B => f (prune keep n B)) =
      choose a x n w (prune keep n A) f := by
  induction n generalizing w with
  | zero =>
    change w * f (Multiset.filter keep (x ::ₘ A)) = w * f (x ::ₘ Multiset.filter keep A)
    rw [filter_cons_of_pos A hx]
  | succ n ih =>
    exact branch_prune _ _ _ _ _ (prune keep n) (prune_twig x keep hx n) (twig_ne x n)
      (ih (a n)) (on_blank a x n (a n)) (support a x n (a n)) f

def many (n : ℕ) (w : ℝ) : List X → Tree X n → SumFn (Tree X n)
  | [], A, f => f A
  | x :: xs, A, f => choose a x n w A (fun B => many n w xs B f)

variable (n : ℕ) (w : ℝ) {xs ys : List X}

theorem permute (h : xs.Perm ys) (A : Tree X n) (f : Tree X n → ℝ) :
    many a n w xs A f = many a n w ys A f := by
  induction h generalizing A with
  | nil => rfl
  | cons x _ ih =>
    rw [many,many]
    exact congrArg (choose a x n w A) (funext ih)
  | swap x y l => exact exchange a y x n w A (fun B => many a n w l B f)
  | trans _ _ ih jk => exact (ih A).trans (jk A)

theorem prune_many (keep : X → Prop) (h : ∀ x ∈ xs, keep x)
    (A : Tree X n) (f : Tree X n → ℝ) :
    many a n w xs A (fun B => f (prune keep n B)) =
      many a n w xs (prune keep n A) f := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    have hk : ∀ z ∈ xs, keep z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hx : keep x := h x List.mem_cons_self
    simp only [many,ih hk]
    exact deletion a x keep hx n w A (fun B => many a n w xs B f)

end
end SKSharp.Signed
