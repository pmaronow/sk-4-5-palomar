module
public import KRetainedStrictChoice

@[expose] public section

open MeasureTheory Set Filter SKSharp.Heat SKSharp.Thermal
open scoped Classical BigOperators

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem mem_indexedForest_labels {n : ℕ} (T : Fin n → CompactTree X) (x : X) :
    x ∈ CompactTree.forestLabels (indexedForest T) ↔ ∃ i, x ∈ (T i).labels := by
  induction n with
  | zero => simp [indexedForest,CompactTree.forestLabels]
  | succ n ih =>
    rw [indexedForest,CompactTree.forestLabels,Multiset.mem_add,ih]
    exact ⟨fun h => h.elim (fun h => ⟨0,h⟩) (fun ⟨i,hi⟩ => ⟨i.succ,hi⟩),
      fun ⟨i,hi⟩ => Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi⟩

theorem separatedAtFork_indexed (x y : X) {n : ℕ} (T : Fin n → CompactTree X)
    (h : ∀ i, ¬(x ∈ (T i).labels ∧ y ∈ (T i).labels)) : separatedAtFork x y (indexedForest T) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h 0,ih _ (fun i => h i.succ)⟩

theorem sharedLevel_indexedFork_of_same (q : ClockLevel) (x y : X) {n : ℕ} (T : Fin n → CompactTree X)
    (i : Fin n) (hi : x ∈ (T i).labels ∧ y ∈ (T i).labels)
    (hj : ∀ j, j ≠ i → ¬(x ∈ (T j).labels ∧ y ∈ (T j).labels)) :
    (indexedFork q T).sharedLevel x y = (T i).sharedLevel x y := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i hi hj
    · intro hi _
      simp [indexedFork,indexedForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,hi]
    · intro hi hj
      have h0 := hj 0 (Fin.ne_of_lt k.succ_pos)
      have hTail := ih (fun j : Fin n => T j.succ) k hi
        (fun j hj' => hj j.succ ((Fin.succ_injective n).ne hj'))
      simpa only [indexedFork,indexedForest,CompactTree.sharedLevel,CompactTree.sharedLevelForest,h0,ite_false] using hTail

private theorem choose_retained_after_indexedInside (w : CompactWeights) (lower q : ClockLevel)
    (hq1 : q < 1) (x y : X) (hxy : x ≠ y) {n : ℕ} (T : Fin n → CompactTree X) (i : Fin n)
    (hi : x ∈ (T i).labels) (hx : ∀ j, j ≠ i → x ∉ (T j).labels)
    (hy : ∀ j, y ∉ (T j).labels) (hAfter : (T i).forksAfter q) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (indexedFork q T) (retainedSplitTest q x y f) =
      (∑ j, if j = i then 0 else CompactTree.choose w y q (T j)
        (fun U => f (indexedFork q (Function.update T j U))))+
      (w.left q-(n:ℝ)*w.right q)*f (atFork q T y) := by
  let g := retainedSplitTest q x y f
  have hY : y ∉ CompactTree.forestLabels (indexedForest T) := fun h =>
    (mem_indexedForest_labels T y).mp h |>.elim (fun i hi => hy i hi)
  rw [indexedFork,choose_retained_atFork w lower q x y hxy _ hY,
    chooseChildren_indexed,indexedForest_length]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    have he : CompactTree.choose w y q (T i)
        (fun U => g (indexedFork q (Function.update T i U))) =
        CompactTree.choose w y q (T i) (fun _ => 0) := by
      apply (T i).choose_congr_after_labels w y q q le_rfl hAfter
      intro U hU hL
      apply retainedSplitTest_zero_of_level
      have hMemX : x ∈ U.labels := by rw [hL]; exact Multiset.mem_cons_of_mem hi
      have hMemY : y ∈ U.labels := by rw [hL]; exact Multiset.mem_cons_self _ _
      rw [sharedLevel_indexedFork_of_same q x y (Function.update T i U) i
        (by rw [Function.update_self]; exact ⟨hMemX,hMemY⟩)
        (fun j hj h => by rw [Function.update_of_ne hj] at h; exact hx j hj h.1),Function.update_self]
      exact ne_of_gt (U.forksAfter_sharedLevel_gt q hq1 x y hU)
    change CompactTree.choose w y q (T i) (fun U => g (indexedFork q (Function.update T i U))) = 0
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y q (T i) 0 (fun _ => 1)
  · rw [ite_eq_right hji]
    apply CompactTree.choose_congr_on_labels
    intro U hU
    apply retainedSplitTest_fork_of_separated
    apply separatedAtFork_indexed
    intro k hk
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at hk
      exact (hx j hji) (by simpa only [hU,Multiset.mem_cons,hxy,false_or] using hk.1)
    · rw [Function.update_of_ne hkj] at hk
      exact hy k hk.2

private theorem choose_retained_after_indexedBirth (w : CompactWeights) (lower q : ClockLevel)
    (hq1 : q < 1) (x y : X) (hxy : x ≠ y) {n : ℕ} (T : Fin n → CompactTree X)
    (hx : ∀ j, x ∉ (T j).labels) (hy : ∀ j, y ∉ (T j).labels) (f : CompactTree X → ℝ) :
    CompactTree.choose w y lower (atFork q T x) (retainedSplitTest q x y f) =
      (∑ j, CompactTree.choose w y q (T j) (fun U => f (atFork q (Function.update T j U) x)))+
      (w.left q-((n:ℝ)+1)*w.right q)*f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) := by
  let g := retainedSplitTest q x y f
  have hY : y ∉ CompactTree.forestLabels (.cons (.twig x) (indexedForest T)) := by
    simp [CompactTree.forestLabels,CompactTree.labels,CompactTree.twig,hxy.symm,mem_indexedForest_labels,hy]
  rw [atFork,choose_retained_atFork w lower q x y hxy _ hY,
    CompactTree.chooseChildren,chooseChildren_indexed,CompactForest.length,indexedForest_length]
  have hSelf : CompactTree.choose w y q (.twig x) (fun U => g (.fork q (.cons U (indexedForest T)))) = 0 := by
    have hh : CompactTree.choose w y q (.twig x) (fun U => g (.fork q (.cons U (indexedForest T)))) =
        CompactTree.choose w y q (.twig x) (fun _ => 0) := by
      apply CompactTree.choose_congr_after_labels w y q q le_rfl (.twig x) trivial
      intro U hU hL
      apply retainedSplitTest_zero_of_level
      have hPair : x ∈ U.labels ∧ y ∈ U.labels := by rw [hL]; simp [CompactTree.twig,CompactTree.labels]
      change CompactTree.sharedLevelForest x y q (.cons U (indexedForest T)) ≠ q
      rw [CompactTree.sharedLevelForest,ite_eq_left hPair]
      exact ne_of_gt (U.forksAfter_sharedLevel_gt q hq1 x y hU)
    rw [hh]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y q (.twig x) 0 (fun _ => 1)
  have hOthers : (∑ j, CompactTree.choose w y q (T j)
        (fun U => g (atFork q (Function.update T j U) x))) =
      ∑ j, CompactTree.choose w y q (T j) (fun U => f (atFork q (Function.update T j U) x)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply CompactTree.choose_congr_on_labels
    intro U hU
    apply retainedSplitTest_fork_of_separated
    refine ⟨by simp [CompactTree.twig,CompactTree.labels,hxy.symm],separatedAtFork_indexed x y _ ?_⟩
    intro k hk
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at hk
      exact (hx j) (by simpa only [hU,Multiset.mem_cons,hxy,false_or] using hk.1)
    · rw [Function.update_of_ne hkj] at hk
      exact hy k hk.2
  change CompactTree.choose w y q (.twig x) (fun U => g (.fork q (.cons U (indexedForest T))))+
    (∑ j, CompactTree.choose w y q (T j) (fun U => g (atFork q (Function.update T j U) x)))+
    (w.left q-((1+n:ℕ):ℝ)*w.right q)*f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) = _
  rw [hSelf,hOthers,zero_add]
  simp only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]

def retainedIndexedGrouped (w : CompactWeights) (q : ClockLevel) {n : ℕ} (T : Fin n → CompactTree X)
    (x y : X) (f : CompactTree X → ℝ) : ℝ :=
  let a := w.left q-(n:ℝ)*w.right q
  (∑ i, CompactTree.choose w x q (T i) (fun U =>
    (∑ j, if j = i then 0 else CompactTree.choose w y q (T j) (fun V =>
      f (indexedFork q (Function.update (Function.update T i U) j V))))+
      a*f (atFork q (Function.update T i U) y)))+
    a*((∑ j, CompactTree.choose w y q (T j) (fun U => f (atFork q (Function.update T j U) x)))+
      (w.left q-((n:ℝ)+1)*w.right q)*f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))))

theorem run_retained_indexed_grouped (w : CompactWeights) (lower q : ClockLevel)
    (hq1 : q < 1) (hq : w.free {q} = 0) {n : ℕ} (T : Fin n → CompactTree X)
    (x y : X) (hxy : x ≠ y) (hx : ∀ j, x ∉ (T j).labels) (hy : ∀ j, y ∉ (T j).labels)
    (hAfter : ∀ j, (T j).forksAfter q) (f : CompactTree X → ℝ) :
    CompactTree.run w lower [x,y] (indexedFork q T) (retainedSplitTest q x y f) =
      retainedIndexedGrouped w q T x y f := by
  let g := retainedSplitTest q x y f
  have hX : x ∉ (indexedFork q T).labels := fun h =>
    (mem_indexedForest_labels T x).mp h |>.elim (fun i hi => hx i hi)
  have hY : y ∉ (indexedFork q T).labels := fun h =>
    (mem_indexedForest_labels T y).mp h |>.elim (fun i hi => hy i hi)
  have hE : (∫ r in Ioo lower q,
      CompactTree.choose w y lower (CompactTree.branchAt r x (indexedFork q T)) g ∂w.free) = 0 := by
    calc
      _ = ∫ _ in Ioo lower q, (0:ℝ) ∂w.free := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        exact choose_retained_after_earlierBirth_zero_of_fresh w lower r q hr.2 hq (indexedFork q T) x y hxy hX hY f
      _ = 0 := integral_zero _ _
  simp only [CompactTree.run,choose_indexedFork w x lower q T]
  unfold retainedIndexedGrouped
  rw [hE,sub_zero,choose_retained_after_indexedBirth w lower q hq1 x y hxy T hx hy f]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply (T i).choose_congr_after_labels w x q q le_rfl (hAfter i)
  intro U hU hL
  have hi : x ∈ (Function.update T i U i).labels := by rw [Function.update_self,hL]; simp
  have hx' (j : Fin n) (hj : j ≠ i) : x ∉ (Function.update T i U j).labels := by rw [Function.update_of_ne hj]; exact hx j
  have hy' (j : Fin n) : y ∉ (Function.update T i U j).labels := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self,hL]
      simp [hxy.symm,hy]
    · rw [Function.update_of_ne hj]
      exact hy j
  rw [choose_retained_after_indexedInside w lower q hq1 x y hxy _ i hi hx' hy'
    (by rw [Function.update_self]; exact hU) f]
  congr 2
  funext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj,Function.update_of_ne]

end
end SKSharp.Scalar
