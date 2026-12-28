module
public import ShortThermalGeometry

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

def indexedForest : {n : ℕ} → (Fin n → CompactTree X) → CompactForest X
  | 0, _ => .nil
  | n+1, T => .cons (T 0) (indexedForest (fun i : Fin n => T i.succ))

theorem indexedForest_length {n : ℕ} (T : Fin n → CompactTree X) :
    (indexedForest T).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [indexedForest, CompactForest.length, ih, Nat.add_comm]

theorem chooseChildren_indexed (w : CompactWeights) (x : X) (p : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (f : CompactForest X → ℝ) :
    CompactTree.chooseChildren w x p (indexedForest T) f =
      ∑ i, CompactTree.choose w x p (T i) (fun u => f (indexedForest (Function.update T i u))) := by
  induction n generalizing f with
  | zero => simp [indexedForest, CompactTree.chooseChildren]
  | succ n ih =>
    rw [indexedForest, CompactTree.chooseChildren, Fin.sum_univ_succ, ih]
    have h0 (u : CompactTree X) : indexedForest (Function.update T 0 u) =
        .cons u (indexedForest fun i : Fin n => T i.succ) := by
      rw [indexedForest, Function.update_self]
      congr 1
    have hs (j : Fin n) (u : CompactTree X) :
        indexedForest (Function.update T j.succ u) =
          .cons (T 0) (indexedForest (Function.update (fun i : Fin n => T i.succ) j u)) := by
      rw [indexedForest, Function.update_of_ne (Fin.ne_of_lt (Fin.succ_pos j))]
      congr 1
      apply congrArg indexedForest
      funext i
      by_cases h : i = j
      · subst i
        simp only [Function.update_self]
      · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne h), Function.update_of_ne h]
    simp only [h0, hs]

def indexedFork (p : ClockLevel) {n : ℕ} (T : Fin n → CompactTree X) : CompactTree X :=
  .fork p (indexedForest T)

def atFork (p : ClockLevel) {n : ℕ} (T : Fin n → CompactTree X) (x : X) : CompactTree X :=
  .fork p (.cons (CompactTree.twig x) (indexedForest T))

theorem choose_indexedFork (w : CompactWeights) (x : X) (r p : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ) :
    CompactTree.choose w x r (indexedFork p T) f =
      (∑ i, CompactTree.choose w x p (T i) (fun u => f (indexedFork p (Function.update T i u)))) +
        (w.left p-(n:ℝ)*w.right p)*f (atFork p T x) -
        ∫ z in Ioo r p, f (CompactTree.branchAt z x (indexedFork p T)) ∂w.free := by
  simp only [indexedFork, CompactTree.choose, chooseChildren_indexed, indexedForest_length, atFork]

theorem choose_onStem (w : CompactWeights) (x y : X) (r z p : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ) :
    CompactTree.choose w y r (CompactTree.branchAt z x (indexedFork p T)) f =
      CompactTree.choose w y z (indexedFork p T)
        (fun u => f (CompactTree.branchAt z x u)) +
      CompactTree.choose w y z (CompactTree.twig x)
        (fun u => f (.fork z (.cons (indexedFork p T) (.cons u .nil)))) +
      (w.left z-2*w.right z)*f (.fork z (.cons (CompactTree.twig y)
        (.cons (indexedFork p T) (.cons (CompactTree.twig x) .nil)))) -
      ∫ u in Ioo r z, f (CompactTree.branchAt u y
        (CompactTree.branchAt z x (indexedFork p T))) ∂w.free := by
  simp [CompactTree.branchAt, CompactTree.choose, CompactTree.chooseChildren, CompactForest.length]

theorem choose_afterAtFork (w : CompactWeights) (x y : X) (r p : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ) :
    CompactTree.choose w y r (atFork p T x) f =
      CompactTree.choose w y p (CompactTree.twig x)
        (fun u => f (.fork p (.cons u (indexedForest T)))) +
      (∑ i, CompactTree.choose w y p (T i) (fun u => f (atFork p (Function.update T i u) x))) +
      (w.left p-((n:ℝ)+1)*w.right p)*f (.fork p (.cons (CompactTree.twig y)
        (.cons (CompactTree.twig x) (indexedForest T)))) -
      ∫ z in Ioo r p, f (CompactTree.branchAt z y (atFork p T x)) ∂w.free := by
  simp only [atFork, CompactTree.choose, CompactTree.chooseChildren, chooseChildren_indexed,
    CompactForest.length, indexedForest_length, Nat.cast_add, Nat.cast_one, add_comm (1:ℝ)]

end
end SKSharp.Thermal
