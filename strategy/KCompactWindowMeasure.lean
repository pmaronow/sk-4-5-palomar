module
public import KCompactWindowFrame
public import KCompactClockGate

@[expose] public section

open MeasureTheory Set Multiset Paper
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X Z : Type} [MeasurableSpace Z]

mutual
  theorem measurable_mapClocks_family (g : Z → ClockLevel → ClockLevel) (hg : Measurable (Function.uncurry g)) :
      (S : CompactShape X) → Measurable (fun p : Z×clocks S => mapClocks (g p.1) S p.2)
    | .leaf _ => measurable_snd
    | .fork cs => by
      change Measurable (fun p : Z×(ClockLevel×forestClocks cs) =>
        (g p.1 p.2.1,mapForestClocks (g p.1) cs p.2.2))
      exact (hg.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        ((measurable_mapForestClocks_family g hg cs).comp (measurable_fst.prodMk measurable_snd.snd))

  theorem measurable_mapForestClocks_family (g : Z → ClockLevel → ClockLevel) (hg : Measurable (Function.uncurry g)) :
      (cs : CompactForestShape X) → Measurable (fun p : Z×forestClocks cs => mapForestClocks (g p.1) cs p.2)
    | .nil => measurable_snd
    | .cons T ts => by
      change Measurable (fun p : Z×(clocks T×forestClocks ts) =>
        (mapClocks (g p.1) T p.2.1,mapForestClocks (g p.1) ts p.2.2))
      exact ((measurable_mapClocks_family g hg T).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        ((measurable_mapForestClocks_family g hg ts).comp (measurable_fst.prodMk measurable_snd.snd))
end

mutual
  theorem realize_mapClocks_retime (g : ClockLevel → ClockLevel) :
      (S : CompactShape X) → ∀ q : clocks S, realize S (mapClocks g S q) = (realize S q).retimeClocks g
    | .leaf A, _ => rfl
    | .fork cs, q => by
      change CompactTree.fork (g q.1) (realizeForest cs (mapForestClocks g cs q.2)) =
        CompactTree.fork (g q.1) ((realizeForest cs q.2).retimeClocks g)
      rw [realize_mapForestClocks_retime g cs q.2]

  theorem realize_mapForestClocks_retime (g : ClockLevel → ClockLevel) :
      (cs : CompactForestShape X) → ∀ q : forestClocks cs,
        realizeForest cs (mapForestClocks g cs q) = (realizeForest cs q).retimeClocks g
    | .nil, _ => rfl
    | .cons T ts, q => by
      change CompactForest.cons (realize T (mapClocks g T q.1)) (realizeForest ts (mapForestClocks g ts q.2)) =
        CompactForest.cons ((realize T q.1).retimeClocks g) ((realizeForest ts q.2).retimeClocks g)
      rw [realize_mapClocks_retime g T q.1,realize_mapForestClocks_retime g ts q.2]
end

theorem TreeTestMeasurable.retime_family {F : Z → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (g : Z → ClockLevel → ClockLevel) (hg : Measurable (Function.uncurry g)) :
    TreeTestMeasurable (fun z U => F z (U.retimeClocks (g z))) := by
  intro S
  simpa only [Function.comp_def,realize_mapClocks_retime] using
    (hF S).comp (measurable_fst.prodMk (measurable_mapClocks_family g hg S))

theorem TreeTestMeasurable.retained_moving {F : Z → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (q : Z → ClockLevel) (hq : Measurable q) (x y : X) :
    TreeTestMeasurable (fun z => SKSharp.Scalar.retainedSplitTest (q z) x y (F z)) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  have hL : Measurable (fun p : Z×clocks S => (realize S p.2).sharedLevel x y) :=
    (continuous_sharedLevel x y S).measurable.comp measurable_snd
  have hE : MeasurableSet {p : Z×clocks S | ¬(realize S p.2).shareLeaf x y ∧ (realize S p.2).sharedLevel x y = q p.1} := by
    simp_rw [shareLeaf_realize]
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun hL (hq.comp measurable_fst))
  exact (hF S).ite hE measurable_const

private theorem multiset_add_zero_iff {A B : Multiset ClockLevel} :
    A+B = 0 ↔ A=0 ∧ B=0 := by
  constructor
  · intro h
    have h' := congrArg Multiset.card h
    simp only [Multiset.card_add,Multiset.card_zero] at h'
    exact ⟨Multiset.card_eq_zero.mp (by omega),Multiset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    exact add_zero _

private theorem multiset_add_single_iff {A B : Multiset ClockLevel} (q : ClockLevel) :
    A+B = q ::ₘ 0 ↔ (A = q ::ₘ 0 ∧ B=0) ∨ (A=0 ∧ B = q ::ₘ 0) := by
  constructor
  · intro h
    by_cases hA : A=0
    · exact Or.inr ⟨hA,by simpa only [hA,zero_add] using h⟩
    · have h' := congrArg Multiset.card h
      simp only [Multiset.card_add,Multiset.card_cons,Multiset.card_zero,zero_add] at h'
      have hP : 0 < A.card := Nat.pos_of_ne_zero (fun h => hA (Multiset.card_eq_zero.mp h))
      have hB : B=0 := Multiset.card_eq_zero.mp (by omega)
      exact Or.inl ⟨by simpa only [hB,add_zero] using h,hB⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact add_zero _
    · exact zero_add _

mutual
  theorem measurable_window_empty (J : Set ClockLevel) (hJ : MeasurableSet J) :
      (S : CompactShape X) → MeasurableSet {q : clocks S | (realize S q).windowForks J = 0}
    | .leaf _ => by simp [CompactTree.windowForks,realize]
    | .fork cs => by
      have h : {q : clocks (.fork cs) | (realize (.fork cs) q).windowForks J = 0} =
          (Prod.fst ⁻¹' Jᶜ) ∩ Prod.snd ⁻¹' {q : forestClocks cs | (realizeForest cs q).windowForks J = 0} := by
        ext q
        simp only [CompactTree.windowForks,realize,mem_inter_iff,mem_preimage,mem_compl_iff,mem_ofPred_eq]
        split_ifs with hp <;> simp_all
      rw [h]
      exact (measurable_fst hJ.compl).inter (measurable_snd (measurable_forest_window_empty J hJ cs))

  theorem measurable_forest_window_empty (J : Set ClockLevel) (hJ : MeasurableSet J) :
      (cs : CompactForestShape X) → MeasurableSet {q : forestClocks cs | (realizeForest cs q).windowForks J = 0}
    | .nil => by simp [CompactForest.windowForks,realizeForest]
    | .cons T ts => by
      have h : {q : forestClocks (.cons T ts) | (realizeForest (.cons T ts) q).windowForks J = 0} =
          (Prod.fst ⁻¹' {q : clocks T | (realize T q).windowForks J = 0}) ∩
          Prod.snd ⁻¹' {q : forestClocks ts | (realizeForest ts q).windowForks J = 0} := by
        ext q
        simp only [CompactForest.windowForks,realizeForest,mem_inter_iff,mem_preimage,mem_ofPred_eq,multiset_add_zero_iff]
      rw [h]
      exact (measurable_fst (measurable_window_empty J hJ T)).inter
        (measurable_snd (measurable_forest_window_empty J hJ ts))
end

mutual
  theorem measurable_window_single (J : Set ClockLevel) (hJ : MeasurableSet J) (p : ClockLevel) :
      (S : CompactShape X) → MeasurableSet {q : clocks S | (realize S q).windowForks J = p ::ₘ 0}
    | .leaf _ => by simp [CompactTree.windowForks,realize]
    | .fork cs => by
      have h : {q : clocks (.fork cs) | (realize (.fork cs) q).windowForks J = p ::ₘ 0} =
          ((Prod.fst ⁻¹' (J ∩ {p})) ∩ Prod.snd ⁻¹' {q : forestClocks cs | (realizeForest cs q).windowForks J = 0}) ∪
          ((Prod.fst ⁻¹' Jᶜ) ∩ Prod.snd ⁻¹' {q : forestClocks cs | (realizeForest cs q).windowForks J = p ::ₘ 0}) := by
        ext q
        simp only [CompactTree.windowForks,realize,mem_inter_iff,mem_union,mem_preimage,mem_compl_iff,
          mem_ofPred_eq,mem_singleton_iff]
        by_cases hq : q.1 ∈ J
        · simp only [hq,ite_true,not_true_eq_false,true_and,false_and,or_false]
          constructor
          · intro he
            have h' := congrArg Multiset.card he
            simp only [Multiset.card_cons,Multiset.card_zero] at h'
            have h₀ := Multiset.card_eq_zero.mp (Nat.add_right_cancel h')
            have hmem : q.1 ∈ p ::ₘ (0 : Multiset ClockLevel) := he ▸ Multiset.mem_cons_self _ _
            exact ⟨by simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false] using hmem,h₀⟩
          · rintro ⟨he,h₀⟩
            rw [he,h₀]
        · simp only [hq,ite_false,not_false_eq_true,false_and,true_and,false_or]
      rw [h]
      exact ((measurable_fst (hJ.inter (measurableSet_singleton _))).inter
        (measurable_snd (measurable_forest_window_empty J hJ cs))).union
        ((measurable_fst hJ.compl).inter (measurable_snd (measurable_forest_window_single J hJ p cs)))

  theorem measurable_forest_window_single (J : Set ClockLevel) (hJ : MeasurableSet J) (p : ClockLevel) :
      (cs : CompactForestShape X) → MeasurableSet {q : forestClocks cs | (realizeForest cs q).windowForks J = p ::ₘ 0}
    | .nil => by simp [CompactForest.windowForks,realizeForest]
    | .cons T ts => by
      have h : {q : forestClocks (.cons T ts) | (realizeForest (.cons T ts) q).windowForks J = p ::ₘ 0} =
          ((Prod.fst ⁻¹' {q : clocks T | (realize T q).windowForks J = p ::ₘ 0}) ∩
            Prod.snd ⁻¹' {q : forestClocks ts | (realizeForest ts q).windowForks J = 0}) ∪
          ((Prod.fst ⁻¹' {q : clocks T | (realize T q).windowForks J = 0}) ∩
            Prod.snd ⁻¹' {q : forestClocks ts | (realizeForest ts q).windowForks J = p ::ₘ 0}) := by
        ext q
        simp only [CompactForest.windowForks,realizeForest,mem_inter_iff,mem_union,mem_preimage,mem_ofPred_eq,
          multiset_add_single_iff]
      rw [h]
      exact ((measurable_fst (measurable_window_single J hJ p T)).inter
        (measurable_snd (measurable_forest_window_empty J hJ ts))).union
        ((measurable_fst (measurable_window_empty J hJ T)).inter (measurable_snd (measurable_forest_window_single J hJ p ts)))
end

end
end SKSharp.Heat
