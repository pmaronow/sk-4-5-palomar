module
public import KLaterGeometry
public import KIndexedRetainedRun
public import ShortThermalRootPair

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

theorem sharedLevel_forest_separate (x y : X) (q : ClockLevel) (cs : CompactForest X)
    (h : separatedAtFork x y cs) : CompactTree.sharedLevelForest x y q cs = q := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih =>
    simp only [CompactTree.sharedLevelForest,ite_eq_right h.1]
    exact ih h.2

theorem laterSplitTest_fork_separate (q : ClockLevel) (x y : X) (F : CompactTree X → ℝ)
    (T : CompactForest X) (h : separatedAtFork x y T) :
    laterSplitTest q x y (fun _ => 1) F (.fork q T) = 0 :=
  laterSplitTest_eq_zero_of_level q x y _ F _ (sharedLevel_forest_separate x y q T h).le

theorem choose_later_after_distinctArm (w : CompactWeights) (p : ClockLevel)
    {k : ℕ} (T : Fin k → CompactTree X) {x y : X} (hxy : x ≠ y)
    (hx : ∀ j, x ∉ (T j).labels) (hy : ∀ j, y ∉ (T j).labels) {i j : Fin k} (_hji : j ≠ i)
    (U : CompactTree X) (hU : U.labels = x ::ₘ (T i).labels) (F : CompactTree X → ℝ) :
    CompactTree.choose w y p (T j) (fun V => laterSplitTest p x y (fun _ => 1) F
      (indexedFork p (Function.update (Function.update T i U) j V))) = 0 := by
  have h : CompactTree.choose w y p (T j) (fun V => laterSplitTest p x y (fun _ => 1) F
      (indexedFork p (Function.update (Function.update T i U) j V))) =
      CompactTree.choose w y p (T j) (fun _ => 0) := by
    apply CompactTree.choose_congr_on_labels
    intro V hV
    apply laterSplitTest_fork_separate
    apply separatedAtFork_indexed
    intro ℓ hℓ
    by_cases hlj : ℓ = j
    · subst ℓ
      rw [Function.update_self,hV] at hℓ
      exact hx j (by simpa only [Multiset.mem_cons,hxy,false_or] using hℓ.1)
    · rw [Function.update_of_ne hlj] at hℓ
      by_cases hli : ℓ = i
      · subst ℓ
        rw [Function.update_self,hU] at hℓ
        exact hy i (by simpa only [Multiset.mem_cons,hxy.symm,false_or] using hℓ.2)
      · rw [Function.update_of_ne hli] at hℓ
        exact hy ℓ hℓ.2
  rw [h]
  simpa only [zero_mul] using CompactTree.choose_mulConst w y p (T j) 0 (fun _ => 1)

theorem laterSplitTest_after_one_birth (p : ClockLevel) {k : ℕ} (T : Fin k → CompactTree X)
    {x y : X} (hxy : x ≠ y) (hy : ∀ j, y ∉ (T j).labels) (i : Fin k)
    (U : CompactTree X) (hU : U.labels = x ::ₘ (T i).labels) (F : CompactTree X → ℝ) :
    laterSplitTest p x y (fun _ => 1) F (atFork p (Function.update T i U) y) = 0 := by
  apply laterSplitTest_fork_separate
  constructor
  · simp [CompactTree.twig,CompactTree.labels,hxy]
  · apply separatedAtFork_indexed
    intro j hj
    by_cases hji : j=i
    · subst j
      rw [Function.update_self,hU] at hj
      exact hy i (by simpa only [Multiset.mem_cons,hxy.symm,false_or] using hj.2)
    · rw [Function.update_of_ne hji] at hj
      exact hy j hj.2

theorem choose_later_after_first_birth_separate (w : CompactWeights) (p : ClockLevel)
    {k : ℕ} (T : Fin k → CompactTree X) {x y : X} (hxy : x ≠ y)
    (hx : ∀ j, x ∉ (T j).labels) (j : Fin k) (F : CompactTree X → ℝ) :
    CompactTree.choose w y p (T j) (fun U => laterSplitTest p x y (fun _ => 1) F
      (atFork p (Function.update T j U) x)) = 0 := by
  have h : CompactTree.choose w y p (T j) (fun U => laterSplitTest p x y (fun _ => 1) F
      (atFork p (Function.update T j U) x)) = CompactTree.choose w y p (T j) (fun _ => 0) := by
    apply CompactTree.choose_congr_on_labels
    intro U hU
    apply laterSplitTest_fork_separate
    constructor
    · simp [CompactTree.twig,CompactTree.labels,hxy.symm]
    · apply separatedAtFork_indexed
      intro i hi
      by_cases hij : i=j
      · subst i
        rw [Function.update_self,hU] at hi
        exact hx j (by simpa only [Multiset.mem_cons,hxy,false_or] using hi.1)
      · rw [Function.update_of_ne hij] at hi
        exact hx i hi.1
  rw [h]
  simpa only [zero_mul] using CompactTree.choose_mulConst w y p (T j) 0 (fun _ => 1)

theorem run_later_indexed_from_fork (w : CompactWeights) (p : ClockLevel)
    {k : ℕ} (T : Fin k → CompactTree X) {x y : X} (hxy : x ≠ y)
    (hx : ∀ j, x ∉ (T j).labels) (hy : ∀ j, y ∉ (T j).labels) (F : CompactTree X → ℝ)
    (hExtra : ∀ U, U.labels = y ::ₘ (CompactTree.twig x).labels →
      F (.fork p (.cons U (indexedForest T))) = 0) :
    CompactTree.run w p [x,y] (indexedFork p T) (laterSplitTest p x y (fun _ => 1) F) =
      ∑ i, CompactTree.run w p [x,y] (T i) (fun U =>
        laterSplitTest p x y (fun _ => 1) F (indexedFork p (Function.update T i U))) := by
  let f := laterSplitTest p x y (fun _ => 1) F
  have hExtra' : CompactTree.choose w y p (CompactTree.twig x) (fun U => f (.fork p (.cons U (indexedForest T)))) = 0 := by
    have h : CompactTree.choose w y p (CompactTree.twig x) (fun U => f (.fork p (.cons U (indexedForest T)))) =
        CompactTree.choose w y p (CompactTree.twig x) (fun _ => 0) := by
      apply CompactTree.choose_congr_on_labels
      intro U hU
      by_cases hc : ¬(.fork p (.cons U (indexedForest T)) : CompactTree X).shareLeaf x y ∧
          p < (.fork p (.cons U (indexedForest T)) : CompactTree X).sharedLevel x y
      · simp [f,laterSplitTest,hc,hExtra U hU]
      · simp [f,laterSplitTest,hc]
    rw [h]
    simpa only [zero_mul] using CompactTree.choose_mulConst w y p (CompactTree.twig x) 0 (fun _ => 1)
  have hBoth : f (.fork p (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) = 0 := by
    apply laterSplitTest_fork_separate
    refine ⟨?_,?_,separatedAtFork_indexed x y T (fun j h => hx j h.1)⟩
    · simp [CompactTree.twig,CompactTree.labels,hxy]
    · simp [CompactTree.twig,CompactTree.labels,hxy.symm]
  rw [runTwo_fork_incidence]
  dsimp only [f] at hExtra' hBoth
  simp only [Set.Ioo_self,Measure.restrict_empty,integral_zero_measure,sub_zero,hExtra',hBoth,mul_zero,add_zero,zero_add]
  have hVertex : (∑ i, CompactTree.choose w y p (T i) (fun U => f (atFork p (Function.update T i U) x))) = 0 := by
    apply Finset.sum_eq_zero
    exact fun i _ => choose_later_after_first_birth_separate w p T hxy hx i F
  dsimp only [f] at hVertex
  rw [hVertex,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [CompactTree.run]
  apply CompactTree.choose_congr_on_labels
  intro U hU
  have hJ : (∑ j ∈ Finset.univ.erase i, CompactTree.choose w y p (T j) (fun V =>
      f (indexedFork p (Function.update (Function.update T i U) j V)))) = 0 := by
    apply Finset.sum_eq_zero
    exact fun j hj => choose_later_after_distinctArm w p T hxy hx hy (Finset.ne_of_mem_erase hj) U hU F
  have hStay : f (atFork p (Function.update T i U) y) = 0 :=
    laterSplitTest_after_one_birth p T hxy hy i U hU F
  dsimp only [f] at hJ hStay
  rw [hJ,add_zero,hStay,mul_zero,add_zero]

end
end SKSharp.Thermal
