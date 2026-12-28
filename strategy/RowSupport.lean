module
public import RowKernel

@[expose] public section

open Multiset
open scoped Classical
namespace SKSharp.Signed
noncomputable section

variable {T X : Type}

lemma Supported.mono {L : SumFn T} {p q : T → Prop}
    (h : Supported L p) (hp : ∀ t, p t → q t) : Supported L q :=
  fun f g e => h f g fun t ht => e t (hp t ht)

inductive Change (P : T → T → Prop) (s : T) : Multiset T → Multiset T → Prop
  | fresh (A) : Change P s A (s ::ₘ A)
  | child (a b A) : P a b → Change P s (a ::ₘ A) (b ::ₘ A)

lemma Change.keep {P : T → T → Prop} {s : T} {A B : Multiset T} (h : Change P s A B)
    (a : T) : Change P s (a ::ₘ A) (a ::ₘ B) := by
  cases h with
  | fresh A =>
    rw [cons_swap]
    exact .fresh _
  | child c d t h =>
    rw [cons_swap a c,cons_swap a d]
    exact .child _ _ _ h

lemma branch_supported {P : T → T → Prop} {D : T → SumFn T}
    (h : ∀ t, Supported (D t) (P t)) (s : T) (v : ℝ) (A : Multiset T) (u : ℝ) :
    Supported (branch D s v A u) (Change P s A) := by
  induction A using Multiset.induction_on generalizing u with
  | empty =>
    intro f g he
    rw [branch_zero,branch_zero,he _ (.fresh _)]
  | cons a A ih =>
    intro f g he
    rw [branch_cons,branch_cons]
    exact congrArg₂ (· + ·) (h a _ _ fun b hb => he _ (.child a b A hb))
      (ih (u-v) _ _ fun B hb => he _ (hb.keep a))

def labels : (n : ℕ) → Tree X n → Multiset X
  | 0, A => A
  | n+1, A => A.bind (labels n)

@[simp] lemma labels_zero (n : ℕ) : labels n (0 : Tree X n) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact zero_bind _

@[simp] lemma labels_twig (x : X) (n : ℕ) : labels n (twig x n) = x ::ₘ 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [labels,twig,cons_bind,zero_bind,add_zero,ih]

def Placed (x : X) : (n : ℕ) → Tree X n → Tree X n → Prop
  | 0, A, B => B = x ::ₘ A
  | n+1, A, B => Change (Placed x n) (twig x n) A B

lemma choose_supported (a : ℕ → ℝ) (x : X) (n : ℕ) (w : ℝ) (A : Tree X n) :
    Supported (choose a x n w A) (Placed x n A) := by
  induction n generalizing w with
  | zero =>
    intro f g he
    exact congrArg (w * ·) (he _ rfl)
  | succ n ih =>
    exact branch_supported (fun t => ih (a n) t) _ _ _ _

lemma Placed.marked {x : X} {n : ℕ} {A B : Tree X n} (h : Placed x n A B) :
    labels n B = x ::ₘ labels n A := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Placed] at h
    cases h with
    | fresh t => simp only [labels,cons_bind,labels_twig,cons_add,zero_add]
    | child a b t hab => simp only [labels,cons_bind,ih hab,cons_add]

lemma prune_twig_absent (keep : X → Prop) {x : X} (hx : ¬keep x) (n : ℕ) :
    prune keep n (twig x n) = 0 := by
  induction n with
  | zero => exact (filter_cons_of_neg _ hx).trans (filter_zero _)
  | succ n ih =>
    rw [twig,prune,trim_cons,ih]
    simp only [graft,ite_true]
    change trim _ 0 = (0 : Multiset (Tree X n))
    simp [trim]

lemma Placed.forget {x : X} {n : ℕ} {A B : Tree X n} (h : Placed x n A B)
    (keep : X → Prop) (hx : ¬keep x) : prune keep n B = prune keep n A := by
  induction n with
  | zero =>
    rw [Placed] at h
    rw [h]
    exact filter_cons_of_neg _ hx
  | succ n ih =>
    rw [Placed] at h
    cases h with
    | fresh t =>
      rw [prune,prune,trim_cons,prune_twig_absent keep hx]
      simp only [graft,ite_true]
    | child a b t hab =>
      rw [prune,prune,trim_cons,trim_cons,ih hab]

lemma choose_labels (a : ℕ → ℝ) (x : X) (n : ℕ) (w : ℝ) (A : Tree X n) :
    Supported (choose a x n w A) (fun B => labels n B = x ::ₘ labels n A) :=
  (choose_supported a x n w A).mono fun _ h => h.marked

lemma many_labels (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l : List X) (A : Tree X n) :
    Supported (many a n w l A) (fun B => labels n B = ↑l + labels n A) := by
  induction l generalizing A with
  | nil =>
    intro f g he
    exact he A (by simp)
  | cons x l ih =>
    intro f g he
    apply choose_labels a x n w A
    intro B hb
    apply ih B
    intro C hc
    apply he
    rw [hc,hb,add_comm (↑l : Multiset X),cons_add]
    change x ::ₘ (labels n A + ↑l) = x ::ₘ (↑l : Multiset X) + labels n A
    rw [cons_add,add_comm]

lemma many_forget (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l : List X) (A : Tree X n)
    (keep : X → Prop) (hl : ∀ x ∈ l, ¬keep x) :
    Supported (many a n w l A) (fun B => prune keep n B = prune keep n A) := by
  induction l generalizing A with
  | nil => exact fun _ _ he => he A rfl
  | cons x l ih =>
    intro f g he
    apply choose_supported a x n w A
    intro B hb
    apply ih B (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    intro C hc
    exact he C (hc.trans (hb.forget keep (hl x List.mem_cons_self)))

end
end SKSharp.Signed
