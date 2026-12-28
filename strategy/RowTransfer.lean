module
public import RowLaw
public import RowWeight

@[expose] public section

namespace SKSharp.Cavity
noncomputable section

open Signed Finset
variable {X : Type}

lemma many_append (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l m : List X)
    (t : Tree X n) (f : Tree X n → ℝ) :
    many a n w (l ++ m) t f = many a n w l t (fun u => many a n w m u f) := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih =>
    simp only [List.cons_append,many]
    exact congrArg _ (funext ih)

def tags (pair : ℕ → List X) (A : Labels) := A.toList.flatMap pair

lemma tags_len {pair : ℕ → List X} (hp : ∀ i, (pair i).length = 2) (A : Labels) :
    (tags pair A).length = 2 * A.card := by
  have aux (l : List ℕ) : (l.flatMap pair).length = 2 * l.length := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.flatMap_cons,List.length_append,hp,ih,List.length_cons]; omega
  rw [tags,aux,Finset.length_toList]

theorem apply_choices (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (pair : ℕ → List X)
    (A : Labels) (t : Tree X n) (f : Tree X n → ℝ) :
    (Kernel.ofChoices a n w pair).apply A t f = many a n w (tags pair A) t f := by
  unfold Kernel.apply tags
  induction A.toList generalizing t with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,many_append,Kernel.run]
    exact congrArg (many a n w (pair i) t) (funext ih)

theorem backward_bound {F F' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ x ∈ I, 0 ≤ F x) (hd : ∀ x ∈ I, HasDerivWithinAt F (F' x) I x)
    (hb : ∀ x ∈ I, |F' x| ≤ c * F x) {x : ℝ} (hx : x ∈ I) :
    F x ≤ Real.exp c * F 1 := by
  let G (x : ℝ) := Real.exp (c*x) * F x
  let G' (x : ℝ) := Real.exp (c*x) * (c * F x + F' x)
  have hg (y : ℝ) (hy : y ∈ I) : HasDerivWithinAt G (G' y) I y := by
    have hw := ((hasDerivWithinAt_id y I).const_mul c).exp.mul (hd y hy)
    simpa only [G,G',id,Pi.mul_def,mul_one,mul_add,mul_assoc] using hw
  have hm : MonotoneOn G I :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := G') (convex_Icc _ _)
      (fun y hy => (hg y hy).continuousWithinAt)
      (fun y hy => (hg y (interior_subset hy)).mono interior_subset)
      (fun y hy => mul_nonneg (Real.exp_pos _).le
        (by linarith [neg_le_abs (F' y),hb y (interior_subset hy)]))
  have hw := hm hx (Set.right_mem_Icc.mpr zero_le_one) hx.2
  simp only [G,mul_one] at hw
  exact (le_mul_of_one_le_left (hF x hx) (Real.one_le_exp (mul_nonneg hc hx.1))).trans hw

theorem transfer {n : ℕ} {w : ℝ} {a : ℕ → ℝ} (grid : Grid a n w)
    {t : Tree X n} (live : Live n t) {l : List X} (hl : l.length = 2)
    {c : ℝ} (hc : 0 ≤ c) {F : ℝ → ℝ} (hF : ∀ x ∈ I, 0 ≤ F x)
    {G : ℝ → Tree X n → ℝ}
    (heat : ∀ x ∈ I, HasDerivWithinAt F (many a n w l t (G x)) I x)
    (price : ∀ x ∈ I, ∀ u, Reach n l t u → |G x u| ≤ c * F x)
    {x : ℝ} (hx : x ∈ I) :
    F x ≤ Real.exp (c * (2 * (leaves n t + (2:ℝ)))^2) * F 1 := by
  refine backward_bound (F' := fun y => many a n w l t (G y)) (by positivity) hF heat ?_ hx
  intro y hy
  have h := grid.uniform (l := l) (R := 2 * (leaves n t + (l.length:ℝ))) live
    (mul_nonneg hc (hF y hy)) le_rfl (price y hy)
  rw [hl,Nat.cast_ofNat] at h
  exact h.trans_eq (by ring)

end
end SKSharp.Cavity
