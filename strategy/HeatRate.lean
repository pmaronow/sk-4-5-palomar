module
public import HeatFork
public import RowSupport

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X T : Type}

theorem label_of_child {x : X} {n : ℕ} {C : Tree X n} {A : Tree X (n+1)}
    (hC : C ∈ A) (hx : x ∈ labels n C) : x ∈ labels (n+1) A :=
  Multiset.mem_bind.mpr ⟨C,hC,hx⟩

def commonRate (x y : X) (rate : ℕ → ℝ) : (n : ℕ) → Tree X n → ℝ
  | 0, _ => 0
  | n+1, A => childWeight
      (fun C => if x ∈ labels n C ∧ y ∈ labels n C then rate n+commonRate x y rate n C else 0) A

def weightedPair (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (weight : Tree X n → ℝ) : SumFn (Tree X n) :=
  fun f => many a n u [x,y] A (fun B => weight B*f B)

theorem finite_weightedPair (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (weight : Tree X n → ℝ) : FiniteSum (weightedPair a x y n u A weight) :=
  (finite_choose a x n u A).compose (fun B =>
    (finite_choose a y n u B).compose (fun C => .scale (weight C) (.point C)))

theorem finite_many_pair (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ) (A : Tree X n) :
    FiniteSum (many a n u [x,y] A) :=
  (finite_choose a x n u A).compose (finite_choose a y n u)

theorem weightedPair_add (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (w z : Tree X n → ℝ) (f : Tree X n → ℝ) :
    weightedPair a x y n u A (fun C => w C+z C) f =
      weightedPair a x y n u A w f + weightedPair a x y n u A z f := by
  simpa only [weightedPair, add_mul] using
    (finite_many_pair a x y n u A).add (fun C => w C*f C) (fun C => z C*f C)

theorem weightedPair_const (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (r : ℝ) (f : Tree X n → ℝ) :
    weightedPair a x y n u A (fun _ => r) f = r*many a n u [x,y] A f :=
  (finite_many_pair a x y n u A).mul r f

theorem weightedPair_blank (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ)
    (w f : Tree X n → ℝ) :
    weightedPair a x y n u 0 w f = u*choose a y n u (twig x n) (fun B => w B*f B) := by
  change choose a x n u 0 _ = _
  rw [on_blank]
  rfl

theorem weightedPair_two_present (a : ℕ → ℝ) (x y : X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (w : Tree X n → ℝ) (f : Tree X n → ℝ) :
    weightedPair a x y n u A (fun B => if x ∈ labels n B ∧ y ∈ labels n B then w B else 0) f =
      weightedPair a x y n u A w f := by
  apply many_labels
  intro B hB
  have h : x ∈ labels n B ∧ y ∈ labels n B := by
    rw [hB]
    change x ∈ (x ::ₘ y ::ₘ 0)+labels n A ∧ y ∈ (x ::ₘ y ::ₘ 0)+labels n A
    simp
  simp only [ite_eq_left h]

theorem weightedPair_successor (a : ℕ → ℝ) (x y : X) (hxy : x ≠ y)
    (rate : ℕ → ℝ) (n : ℕ) (u : ℝ) (A : Tree X (n+1))
    (hx : x ∉ labels (n+1) A) (hy : y ∉ labels (n+1) A) (f : Tree X (n+1) → ℝ) :
    let w := fun B => rate n + commonRate x y rate n B
    let D := fun B => weightedPair a x y n (a n) B w
    let K := fun g => choose a y n (a n) (twig x n) (fun B => w B*g B)
    weightedPair a x y (n+1) u A (commonRate x y rate (n+1)) f = liftNode D K (a n) A u f := by
  intro w D K
  let w₀ := fun B => if x ∈ labels n B ∧ y ∈ labels n B then w B else 0
  have hxC (B : Tree X n) (hB : B ∈ A) : x ∉ labels n B := fun h => hx (label_of_child hB h)
  have hyC (B : Tree X n) (hB : B ∈ A) : y ∉ labels n B := fun h => hy (label_of_child hB h)
  have hw₀ (B : Tree X n) (h : ¬(x ∈ labels n B ∧ y ∈ labels n B)) : w₀ B = 0 := by
    simp only [w₀,ite_eq_right h]
  have hs := hw₀ (twig x n) (fun h => by simpa [labels_twig,hxy.symm] using h.2)
  have ht := hw₀ (twig y n) (fun h => by simpa [labels_twig,hxy] using h.1)
  have hA (B : Tree X n) (hB : B ∈ A) : w₀ B = 0 := hw₀ B (fun h => hxC B hB h.1)
  have hD (B : Tree X n) (hB : B ∈ A) : Supported (choose a x n (a n) B) (fun C => w₀ C = 0) := by
    apply (choose_labels a x n (a n) B).mono
    intro C hC
    exact hw₀ C (fun h => by simpa [hC,hxy.symm,hyC B hB] using h.2)
  have hE (B : Tree X n) (hB : B ∈ A) : Supported (choose a y n (a n) B) (fun C => w₀ C = 0) := by
    apply (choose_labels a y n (a n) B).mono
    intro C hC
    exact hw₀ C (fun h => by simpa [hC,hxy,hxC B hB] using h.1)
  have hmain := branch_pair_sameChild (choose a x n (a n)) (choose a y n (a n)) (twig x n) (twig y n)
    (a n) u A w₀ hs ht hA hD hE (finite_choose a x n (a n)) (finite_choose a y n (a n)) f
  change weightedPair a x y (n+1) u A (commonRate x y rate (n+1)) f = _
  rw [show weightedPair a x y (n+1) u A (commonRate x y rate (n+1)) f = _ from hmain]
  have hSame : sameChild (choose a x n (a n)) (choose a y n (a n)) w₀ = D := by
    funext B g
    exact weightedPair_two_present a x y n (a n) B w g
  have hNew : newChild (choose a y n (a n)) w₀ (twig x n) = K := by
    funext g
    apply choose_labels a y n (a n) (twig x n)
    intro B hB
    simp [w₀,hB,labels_twig,hxy]
  rw [hSame,hNew]

theorem finite_combo {J : Type*} [Zero T] (s : Finset J) (D : J → SumFn T) (hD : ∀ j, FiniteSum (D j)) :
    FiniteSum (fun f => ∑ j ∈ s, D j f) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,zero_mul] using FiniteSum.scale 0 (FiniteSum.point (0:T))
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (hD j).plus ih

theorem liftNode_sum {J : Type*} (s : Finset J) (D : J → T → SumFn T) (K : J → SumFn T)
    (v : ℝ) (A : Multiset T) (u : ℝ) (f : Multiset T → ℝ) :
    liftNode (fun B g => ∑ j ∈ s, D j B g) (fun g => ∑ j ∈ s, K j g) v A u f =
      ∑ j ∈ s, liftNode (D j) (K j) v A u f := by
  induction A using Multiset.induction_on generalizing u f with
  | empty =>
    change u * (∑ j ∈ s, K j (fun B => f (B ::ₘ 0))) =
      ∑ j ∈ s, u * K j (fun B => f (B ::ₘ 0))
    exact Finset.mul_sum _ _ _
  | cons B A ih =>
    simp_rw [lift_cons]
    rw [ih]
    exact (Finset.sum_add_distrib).symm

end
end SKSharp.Heat
