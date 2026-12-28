module
public import HeatRate

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X : Type}

inductive PairAt (x y : X) : (n : ℕ) → Tree X n → ℕ → Prop
  | terminal (A : Tree X 0) (hx : x ∈ labels 0 A) (hy : y ∈ labels 0 A) : PairAt x y 0 A 0
  | split {n : ℕ} (A : Tree X (n+1)) (hx : x ∈ labels (n+1) A) (hy : y ∈ labels (n+1) A)
      (h : ∀ B ∈ A, ¬(x ∈ labels n B ∧ y ∈ labels n B)) : PairAt x y (n+1) A (n+1)
  | common {n k : ℕ} (B : Tree X n) (A : Tree X (n+1)) (hB : PairAt x y n B k)
      (h : ∀ C ∈ A, ¬(x ∈ labels n C ∧ y ∈ labels n C)) : PairAt x y (n+1) (B ::ₘ A) k

theorem PairAt.le {x y : X} {n k : ℕ} {A : Tree X n} (h : PairAt x y n A k) : k ≤ n := by
  induction h with
  | terminal => exact le_rfl
  | split => exact le_rfl
  | common _ _ _ _ ih => exact ih.trans (Nat.le_succ _)

theorem PairAt.mem {x y : X} {n k : ℕ} {A : Tree X n} (h : PairAt x y n A k) :
    x ∈ labels n A ∧ y ∈ labels n A := by
  induction h with
  | terminal _ hx hy => exact ⟨hx,hy⟩
  | split _ hx hy _ => exact ⟨hx,hy⟩
  | common B A _ _ ih =>
    exact ⟨label_of_child (mem_cons_self B A) ih.1,label_of_child (mem_cons_self B A) ih.2⟩

theorem PairAt.commonRate_eq {x y : X} {n k : ℕ} {A : Tree X n} (h : PairAt x y n A k) (r : ℕ → ℝ) :
    commonRate x y r n A = ∑ j ∈ Finset.Ico k n, r j := by
  induction h with
  | terminal => simp [commonRate]
  | split A hx hy hs =>
    rw [commonRate]
    simp only [Finset.Ico_self,Finset.sum_empty]
    exact childWeight_eq_zero _ _ (fun B hB => ite_eq_right (hs B hB))
  | @common n k B A hB hA ih =>
    rw [commonRate,childWeight_cons,ite_eq_left hB.mem,ih]
    rw [childWeight_eq_zero _ _ (fun C hC => ite_eq_right (hA C hC)),add_zero]
    rw [Finset.sum_Ico_succ_top hB.le,add_comm]

theorem PairAt.unique {x y : X} {n j k : ℕ} {A : Tree X n}
    (h : PairAt x y n A j) (g : PairAt x y n A k) : j = k := by
  have hr := (h.commonRate_eq (fun _ => 1)).symm.trans (g.commonRate_eq (fun _ => 1))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.cast_inj] at hr
  have hj := h.le
  have hk := g.le
  omega

def pairHeight (x y : X) (n : ℕ) (A : Tree X n) : ℕ :=
  if h : ∃ j, PairAt x y n A j then Classical.choose h else n

theorem PairAt.pairHeight_eq {x y : X} {n j : ℕ} {A : Tree X n}
    (h : PairAt x y n A j) : pairHeight x y n A = j := by
  let h' : ∃ j, PairAt x y n A j := ⟨j,h⟩
  rw [pairHeight,dite_eq_left h']
  exact (Classical.choose_spec h').unique h

theorem pairAt_exists {x y : X} (n : ℕ) (A : Tree X n)
    (hx : (labels n A).count x = 1) (hy : (labels n A).count y = 1) : ∃ k, PairAt x y n A k := by
  have hx₀ : x ∈ labels n A := count_pos.mp (by rw [hx]; decide)
  have hy₀ : y ∈ labels n A := count_pos.mp (by rw [hy]; decide)
  induction n with
  | zero => exact ⟨0,.terminal A hx₀ hy₀⟩
  | succ n ih =>
    by_cases hs : ∃ B ∈ A, x ∈ labels n B ∧ y ∈ labels n B
    · obtain ⟨B,hB,hxB,hyB⟩ := hs
      have he := cons_erase hB
      rw [← he] at hx hy
      rw [labels,cons_bind,count_add] at hx hy
      change (labels n B).count x + (labels (n+1) (A.erase B)).count x = 1 at hx
      have hxp := count_pos.mpr hxB
      have hyp := count_pos.mpr hyB
      obtain ⟨k,hk⟩ := ih B (by omega) (by omega) hxB hyB
      refine ⟨k,he ▸ PairAt.common B (A.erase B) hk ?_⟩
      intro C hC hxhy
      have hc : x ∉ labels (n+1) (A.erase B) := count_eq_zero.mp (by omega)
      exact hc (label_of_child hC hxhy.1)
    · exact ⟨n+1,.split A hx₀ hy₀ (fun B hB hh => hs ⟨B,hB,hh⟩)⟩

theorem choose_singleton_root (a : ℕ → ℝ) (x : X) (n : ℕ) (A : Tree X n)
    (f : Tree X (n+1) → ℝ) :
    choose a x (n+1) (a n) (A ::ₘ 0) f = choose a x n (a n) A (fun B => f (B ::ₘ 0)) := by
  simp only [choose_succ,branch_cons,branch_zero,sub_self,zero_mul,add_zero]

theorem many_singleton_root (a : ℕ → ℝ) (n : ℕ) (xs : List X) (A : Tree X n)
    (f : Tree X (n+1) → ℝ) :
    many a (n+1) (a n) xs (A ::ₘ 0) f = many a n (a n) xs A (fun B => f (B ::ₘ 0)) := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih => simp only [many,choose_singleton_root,ih]

end
end SKSharp.Heat
