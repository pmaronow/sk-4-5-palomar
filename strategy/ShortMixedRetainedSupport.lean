module
public import ShortMixedNamedPrice
public import KSpineRetainedLocality
public import KScalarSpineMovement

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open SKSharp.Scalar SKSharp.Thermal

variable {X : Type}

set_option maxHeartbeats 1100000

theorem CompactForest.exists_indexed (P : CompactForest X) :
    ∃ (n : ℕ) (A : Fin n → CompactTree X), indexedForest A = P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact ⟨0,Fin.elim0,rfl⟩
  | cons T P _ ih =>
    obtain ⟨n,A,rfl⟩ := ih
    exact ⟨n+1,Fin.cons T A,by simp [indexedForest]⟩

theorem indexedForest_after (q : ClockLevel) {n : ℕ} (T : Fin n → CompactTree X) :
    CompactTree.forestAfter q (indexedForest T) ↔ ∀ i, (T i).forksAfter q := by
  induction n with
  | zero => simp [indexedForest,CompactTree.forestAfter]
  | succ n ih =>
    rw [indexedForest,CompactTree.forestAfter,ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

theorem CompactForest.retained_run_entrance (w : CompactWeights) (a q : ClockLevel) (hq₁ : q<1)
    (hq : w.free {q}=0) (P : CompactForest X) (hP : CompactTree.forestAfter q P)
    (x y : X) (hxy : x≠y) (hx : x∉CompactTree.forestLabels P) (hy : y∉CompactTree.forestLabels P)
    (F : CompactTree X → ℝ) :
    (.fork q P : CompactTree X).run w a [x,y] (retainedSplitTest q x y F) =
      (.fork q P : CompactTree X).run w q [x,y] (retainedSplitTest q x y F) := by
  obtain ⟨n,T,rfl⟩ := P.exists_indexed
  have hAfter := (indexedForest_after q T).mp hP
  have hX (i : Fin n) : x∉(T i).labels := fun h => hx ((mem_indexedForest_labels T x).mpr ⟨i,h⟩)
  have hY (i : Fin n) : y∉(T i).labels := fun h => hy ((mem_indexedForest_labels T y).mpr ⟨i,h⟩)
  exact (run_retained_indexed_grouped w a q hq₁ hq T x y hxy hX hY hAfter F).trans
    (run_retained_indexed_grouped w q q hq₁ hq T x y hxy hX hY hAfter F).symm

theorem CompactTree.choose_fork_after_congr (w : CompactWeights) (x : X) (q : ClockLevel)
    (P : CompactForest X) (hP : CompactTree.forestAfter q P) (F G : CompactTree X → ℝ)
    (h : ∀ U : CompactForest X, CompactTree.forestAfter q U →
      CompactTree.forestLabels U = x ::ₘ CompactTree.forestLabels P → F (.fork q U)=G (.fork q U)) :
    (.fork q P : CompactTree X).choose w x q F=(.fork q P : CompactTree X).choose w x q G := by
  have hC : CompactTree.chooseChildren w x q P (fun U => F (.fork q U)) =
      CompactTree.chooseChildren w x q P (fun U => G (.fork q U)) :=
    CompactTree.chooseForest_congr_after_labels w x q q le_rfl P hP _ _ h
  have hb := h (.cons (.twig x) P) ⟨trivial,hP⟩ (by simp [CompactTree.twig,CompactTree.labels,CompactTree.forestLabels])
  rw [CompactTree.choose,CompactTree.choose,hC,hb,Ioo_self,Measure.restrict_empty,integral_zero_measure,integral_zero_measure]

theorem CompactTree.run_fork_after_congr (w : CompactWeights) (xs : List X) (q : ClockLevel)
    (P : CompactForest X) (hP : CompactTree.forestAfter q P) (F G : CompactTree X → ℝ)
    (h : ∀ U : CompactForest X, CompactTree.forestAfter q U →
      CompactTree.forestLabels U = (↑xs : Multiset X)+CompactTree.forestLabels P → F (.fork q U)=G (.fork q U)) :
    (.fork q P : CompactTree X).run w q xs F=(.fork q P : CompactTree X).run w q xs G := by
  induction xs generalizing P with
  | nil =>
    change F (.fork q P)=G (.fork q P)
    exact h P hP (by simp)
  | cons x xs ih =>
    simp only [CompactTree.run]
    apply CompactTree.choose_fork_after_congr w x q P hP
    intro U hU hL
    apply ih U hU
    intro V hV he
    apply h V hV
    rw [he,hL]
    change (↑xs : Multiset X)+(x ::ₘ CompactTree.forestLabels P) =
      (x ::ₘ (↑xs : Multiset X))+CompactTree.forestLabels P
    rw [Multiset.add_cons,Multiset.cons_add]

theorem CompactForest.separated_of_after_shared (p : ClockLevel) (hp : p<1) (x y : X)
    (P : CompactForest X) (hP : CompactTree.forestAfter p P)
    (h : (.fork p P : CompactTree X).sharedLevel x y=p) : separatedAtFork x y P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T P _ ih =>
    change (if x∈T.labels ∧ y∈T.labels then T.sharedLevel x y else CompactTree.sharedLevelForest x y p P)=p at h
    by_cases hBoth : x∈T.labels ∧ y∈T.labels
    · rw [ite_eq_left hBoth] at h
      exact False.elim ((ne_of_gt (CompactTree.forksAfter_sharedLevel_gt p hp x y T hP.1)) h)
    · rw [ite_eq_right hBoth] at h
      exact ⟨hBoth,ih hP.2 h⟩

theorem Spine.run_retained_fork_local (w : CompactWeights) (a p : ClockLevel) (hp₁ : p<1) (hp : w.free {p}=0)
    (S : Spine X) (hS : S.excludesClock p) (P : CompactForest X) (hP : CompactTree.forestAfter p P)
    (x y : X) (hxy : x≠y) (hx : x∉(S.plug (.fork p P)).labels) (hy : y∉(S.plug (.fork p P)).labels)
    (F : CompactTree X → ℝ) :
    (S.plug (.fork p P)).run w a [x,y] (retainedSplitTest p x y F) =
      (.fork p P : CompactTree X).run w p [x,y] (retainedSplitTest p x y (fun U => F (S.plug U))) := by
  have hX : x∉CompactTree.forestLabels P := fun h => hx (S.mem_plug (.fork p P) h)
  have hY : y∉CompactTree.forestLabels P := fun h => hy (S.mem_plug (.fork p P) h)
  rw [S.run_retained_inside w p hp₁ hp a (.fork p P) x y hxy hS hX hY (S.omitsOutside_of_notMem (.fork p P) y hy)]
  exact P.retained_run_entrance w (S.cut a) p hp₁ hp hP x y hxy hX hY _

end
end SKSharp.Heat
