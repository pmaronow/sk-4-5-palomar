module
public import HeatCompactClip
public import HeatCompactChooseMeasure

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  def CompactTree.retimeClocks (g : ClockLevel → ClockLevel) : CompactTree X → CompactTree X
    | .leaf A => .leaf A
    | .fork q cs => .fork (g q) (cs.retimeClocks g)

  def CompactForest.retimeClocks (g : ClockLevel → ClockLevel) : CompactForest X → CompactForest X
    | .nil => .nil
    | .cons T ts => .cons (T.retimeClocks g) (ts.retimeClocks g)
end

@[simp] theorem CompactTree.retimeTwig (g : ClockLevel → ClockLevel) (x : X) :
    (twig x).retimeClocks g = twig x := rfl

@[simp] theorem CompactTree.retimeBranch (g : ClockLevel → ClockLevel) (q : ClockLevel)
    (x : X) (T : CompactTree X) : (branchAt q x T).retimeClocks g =
      branchAt (g q) x (T.retimeClocks g) := rfl

@[simp] theorem CompactForest.retimeLength (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
    (cs.retimeClocks g).length = cs.length := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp only [retimeClocks,length,ih]

structure RetimesSignedWeights (w : CompactWeights) (g : ClockLevel → ClockLevel) : Prop where
  fixed_free : ∀ᵐ r ∂w.free, g r = r
  order_from : ∀ a, ∀ᵐ r ∂w.free, a < r ↔ g a < r
  order_into : ∀ b, ∀ᵐ r ∂w.free, r < b ↔ r < g b
  same_left : ∀ r, w.left (g r) = w.left r
  same_right : ∀ r, w.right (g r) = w.right r

namespace RetimesSignedWeights

variable {w : CompactWeights} {g : ClockLevel → ClockLevel}

theorem Ioo_eq (h : RetimesSignedWeights w g) (a b : ClockLevel) :
    Ioo a b =ᵐ[w.free] Ioo (g a) (g b) := by
  filter_upwards [h.order_from a,h.order_into b] with r hr₁ hr₂
  exact propext (and_congr hr₁ hr₂)

theorem Ioc_top_eq (h : RetimesSignedWeights w g) (a : ClockLevel) :
    Ioc a (1:ClockLevel) =ᵐ[w.free] Ioc (g a) (1:ClockLevel) := by
  filter_upwards [h.order_from a] with r hr
  exact propext (and_congr hr Iff.rfl)

private theorem edge_integral (h : RetimesSignedWeights w g) {A B : Set ClockLevel} (hAB : A =ᵐ[w.free] B)
    (x : X) (T : CompactTree X) (f : CompactTree X → ℝ) :
    (∫ r in A, f ((CompactTree.branchAt r x T).retimeClocks g) ∂w.free) =
      ∫ r in B, f (CompactTree.branchAt r x (T.retimeClocks g)) ∂w.free := by
  rw [Measure.restrict_congr_set hAB]
  apply integral_congr_ae
  filter_upwards [h.fixed_free.filter_mono (ae_mono Measure.restrict_le_self)] with r hr
  rw [CompactTree.retimeBranch,hr]

mutual
  theorem choose (h : RetimesSignedWeights w g) (x : X) (a : ClockLevel) (T : CompactTree X)
      (f : CompactTree X → ℝ) :
      T.choose w x a (fun U => f (U.retimeClocks g)) = (T.retimeClocks g).choose w x (g a) f := by
    cases T with
    | leaf A =>
      simp only [CompactTree.choose,CompactTree.retimeClocks]
      rw [edge_integral h (h.Ioc_top_eq a) x (.leaf A)]
      rfl
    | fork q cs =>
      simp only [CompactTree.choose,CompactTree.retimeClocks]
      rw [chooseForest h x q cs (fun ds => f (.fork (g q) ds)),
        edge_integral h (h.Ioo_eq a q) x (.fork q cs)]
      simp only [CompactTree.retimeClocks,CompactForest.retimeClocks,CompactTree.retimeTwig,
        CompactForest.retimeLength,h.same_left,h.same_right]
  termination_by structural T

  theorem chooseForest (h : RetimesSignedWeights w g) (x : X) (a : ClockLevel) (cs : CompactForest X)
      (f : CompactForest X → ℝ) :
      CompactTree.chooseChildren w x a cs (fun ds => f (ds.retimeClocks g)) =
        CompactTree.chooseChildren w x (g a) (cs.retimeClocks g) f := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.chooseChildren,CompactForest.retimeClocks]
      rw [choose h x a T (fun U => f (.cons U (ts.retimeClocks g))),
        chooseForest h x a ts (fun ds => f (.cons (T.retimeClocks g) ds))]
  termination_by structural cs
end

theorem run (h : RetimesSignedWeights w g) (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (f : CompactTree X → ℝ) :
    T.run w a xs (fun U => f (U.retimeClocks g)) = (T.retimeClocks g).run w (g a) xs f := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [CompactTree.run]
    simp_rw [ih]
    exact h.choose x a T (fun U => U.run w (g a) xs f)

theorem update (w : CompactWeights) (p q : ClockLevel) (hν : w.free (uIcc p q) = 0)
    (hL : w.left p = w.left q) (hR : w.right p = w.right q) :
    RetimesSignedWeights w (Function.update id p q) := by
  have hae : ∀ᵐ r ∂w.free, r ∉ uIcc p q := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hν
  have outside (r : ClockLevel) (hr : r ∉ uIcc p q) : (r < p ∧ r < q) ∨ (p < r ∧ q < r) := by
    rw [uIcc,mem_Icc,not_and_or,not_le,not_le,lt_min_iff,max_lt_iff] at hr
    exact hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [hae] with r hr
    have hn : r ≠ p := fun e => hr (e ▸ left_mem_uIcc)
    rw [Function.update_of_ne hn,id_eq]
  · intro a
    by_cases h : a = p
    · subst a
      filter_upwards [hae] with r hr
      rw [Function.update_self]
      rcases outside r hr with h|h
      · exact ⟨fun e => False.elim ((not_lt_of_ge h.1.le) e),fun e => False.elim ((not_lt_of_ge h.2.le) e)⟩
      · exact ⟨fun _ => h.2,fun _ => h.1⟩
    · simp only [Function.update_of_ne h,id_eq]
      exact .of_forall fun _ => trivial
  · intro b
    by_cases h : b = p
    · subst b
      filter_upwards [hae] with r hr
      rw [Function.update_self]
      rcases outside r hr with h|h
      · exact ⟨fun _ => h.2,fun _ => h.1⟩
      · exact ⟨fun e => False.elim ((not_lt_of_ge h.1.le) e),fun e => False.elim ((not_lt_of_ge h.2.le) e)⟩
    · simp only [Function.update_of_ne h,id_eq]
      exact .of_forall fun _ => trivial
  · intro r
    by_cases h : r = p
    · subst r; rw [Function.update_self,hL]
    · rw [Function.update_of_ne h,id_eq]
  · intro r
    by_cases h : r = p
    · subst r; rw [Function.update_self,hR]
    · rw [Function.update_of_ne h,id_eq]

end RetimesSignedWeights
end
end SKSharp.Heat
