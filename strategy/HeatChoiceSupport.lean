module
public import HeatChoiceCharts
public import SitesSupport

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

variable {A B X : Type}

namespace ChoiceChart

def paramSupported (p : Option ClockLevel → A → Prop) : ChoiceChart A → Prop
  | .atom _ u => p none u
  | .edge s u => ∀ q∈s, p (some q) (u q)

@[simp] theorem paramSupported_map (p : Option ClockLevel → B → Prop) (g : A → B) (C : ChoiceChart A) :
    (C.map g).paramSupported p ↔ C.paramSupported (fun q u => p q (g u)) := by cases C <;> rfl

@[simp] theorem measurableDomain_map (g : A → B) (C : ChoiceChart A) :
    (C.map g).measurableDomain ↔ C.measurableDomain := by cases C <;> rfl

theorem paramSupported.mono {C : ChoiceChart A} {f g : Option ClockLevel → A → Prop}
    (hf : C.paramSupported f) (h : ∀ q u, f q u → g q u) : C.paramSupported g := by
  cases C with
  | atom c u => exact h none u hf
  | edge d u => intro q hq; exact h _ _ (hf _ hq)

theorem goodWeights.mono {C : ChoiceChart A} {R S : ℝ} (hC : C.goodWeights R) (hRS : R≤S) :
    C.goodWeights S := by
  cases C with
  | atom c u => exact ⟨hC.1,hC.2.trans hRS⟩
  | edge => trivial

def addedLevels : Option ClockLevel → Finset ClockLevel
  | none => ∅
  | some q => {q}

end ChoiceChart

namespace CompactTree

open ChoiceChart Sites

structure ChoiceResult (x : X) (a : ClockLevel) (T : CompactTree X) (q : Option ClockLevel) (U : CompactTree X) : Prop where
  labels : U.labels=x ::ₘ T.labels
  levels : U.forkNodes ⊆ T.forkNodes ∪ addedLevels q
  size : U.size ≤ T.size+2
  ordered : U.orderedForks
  before : Before a T → Before a U
  occupied : U.occupied
  pruned : ∀ (keep : X → Prop), ¬keep x → U.trimKeep keep=T.trimKeep keep

structure ForestChoiceResult (x : X) (a : ClockLevel) (T : CompactForest X) (q : Option ClockLevel) (U : CompactForest X) : Prop where
  labels : forestLabels U=x ::ₘ forestLabels T
  levels : forestForkNodes U ⊆ forestForkNodes T ∪ addedLevels q
  size : U.size ≤ T.size+2
  ordered : orderedForest a U
  occupied : U.occupied
  pruned : ∀ (keep : X → Prop), ¬keep x → U.trimKeep keep=T.trimKeep keep

theorem choiceResult_leaf (x : X) (a : ClockLevel) (M : Multiset X) :
    ChoiceResult x a (.leaf M) none (.leaf (x ::ₘ M)) := ⟨rfl,Finset.empty_subset _,by simp [CompactTree.size],trivial,
      by rintro _ _ _ ⟨⟩,trivial,by intro keep hk; simp [trimKeep,hk]⟩

theorem choiceResult_branch {x : X} {a q : ClockLevel} {T : CompactTree X}
    (ha : a<q) (hq : Before q T) (hT : T.orderedForks) (hL : T.occupied) :
    ChoiceResult x a T (some q) (branchAt q x T) := by
  constructor
  · simp only [branchAt,twig,labels,forestLabels,add_zero]
    rw [add_comm,cons_add,zero_add]
  · simp only [branchAt,twig,forkNodes,forestForkNodes,Finset.union_empty,addedLevels]
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ hp
  · simp [branchAt,twig,CompactTree.size,CompactForest.size]
    omega
  · exact ⟨hq,hT,by rintro _ _ ⟨⟩,trivial,trivial⟩
  · rintro _ _ _ ⟨⟩
    exact ha
  · exact ⟨by simp [CompactForest.length],hL,trivial,trivial⟩
  · intro keep hk
    exact no_branch hk q T

theorem choiceResult_atFork (x : X) (a p : ClockLevel) {T : CompactForest X}
    (ho : orderedForest p T) (hT : (CompactTree.fork p T).occupied) :
    ChoiceResult x a (.fork p T) none (.fork p (.cons (twig x) T)) := by
  constructor
  · simp [twig,labels,forestLabels]
  · simp [forkNodes,forestForkNodes,twig,addedLevels]
  · simp [twig,CompactTree.size,CompactForest.size]
    omega
  · exact ⟨by rintro _ _ ⟨⟩,trivial,ho⟩
  · rintro h _ _ ⟨⟩
    exact h _ _ rfl
  · exact ⟨by simp [CompactForest.length],trivial,hT.2⟩
  · intro keep hk
    rw [Deletion.trim_fork,Deletion.trim_fork,CompactForest.trimKeep,no_twig hk]

theorem ForestChoiceResult.fork {x : X} {a p : ClockLevel} {T U : CompactForest X} {q : Option ClockLevel}
    (h : ForestChoiceResult x p T q U) (hne : U.length≠0) :
    ChoiceResult x a (.fork p T) q (.fork p U) := by
  constructor
  · exact h.labels
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.mp (h.levels hz) with hz|hz
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_union_right _ hz
  · simpa only [CompactTree.size,add_assoc,Nat.add_le_add_iff_left] using h.size
  · exact h.ordered
  · rintro h' _ _ ⟨⟩
    exact h' _ _ rfl
  · exact ⟨hne,h.occupied⟩
  · intro keep hk
    rw [Deletion.trim_fork,Deletion.trim_fork,h.pruned keep hk]

theorem ChoiceResult.left {x : X} {a : ClockLevel} {T U : CompactTree X} {q : Option ClockLevel}
    (h : ChoiceResult x a T q U) {ts : CompactForest X}
    (ho : orderedForest a (.cons T ts)) (hz : ts.occupied) :
    ForestChoiceResult x a (.cons T ts) q (.cons U ts) := by
  refine ⟨?_,?_,?_,⟨h.before ho.1,h.ordered,ho.2.2⟩,⟨h.occupied,hz⟩,?_⟩
  · rw [forestLabels,forestLabels,h.labels,cons_add]
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · rcases Finset.mem_union.mp (h.levels hp) with hp|hp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · exact Finset.mem_union_right _ hp
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  · have hs := h.size
    simp only [CompactForest.size]
    omega
  · intro keep hk
    rw [CompactForest.trimKeep,CompactForest.trimKeep,h.pruned keep hk]

theorem ForestChoiceResult.right {x : X} {a : ClockLevel} {T U : CompactForest X} {q : Option ClockLevel}
    (h : ForestChoiceResult x a T q U) {r : CompactTree X}
    (ho : orderedForest a (.cons r T)) (hz : r.occupied) :
    ForestChoiceResult x a (.cons r T) q (.cons r U) := by
  refine ⟨?_,?_,?_,⟨ho.1,ho.2.1,h.ordered⟩,⟨hz,h.occupied⟩,?_⟩
  · rw [forestLabels,forestLabels,h.labels,add_cons]
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    · rcases Finset.mem_union.mp (h.levels hp) with hp|hp
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      · exact Finset.mem_union_right _ hp
  · have hs := h.size
    simp only [CompactForest.size]
    omega
  · intro keep hk
    rw [CompactForest.trimKeep,CompactForest.trimKeep,h.pruned keep hk]

mutual
  theorem choiceCharts_supported (w : CompactWeights) (x : X) (a : ClockLevel) (T : CompactTree X)
      (ho : T.orderedForks) (hL : T.occupied) (C : ChoiceChart (CompactTree X)) (hC : C∈choiceCharts w x a T) :
      C.measurableDomain ∧ C.paramSupported (ChoiceResult x a T) := by
    cases T with
    | leaf M =>
      simp only [choiceCharts,List.mem_cons,List.not_mem_nil,or_false] at hC
      rcases hC with rfl|rfl
      · exact ⟨trivial,choiceResult_leaf x a M⟩
      · exact ⟨measurableSet_Ioc,fun q h => choiceResult_branch h.1 (by rintro _ _ ⟨⟩) trivial trivial⟩
    | fork p ts =>
      simp only [choiceCharts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hC
      rcases hC with (rfl|rfl)|⟨B,hB,rfl⟩
      · exact ⟨trivial,choiceResult_atFork x a p ho hL⟩
      · exact ⟨measurableSet_Ioo,fun q h => choiceResult_branch h.1 (by rintro _ _ ⟨⟩; exact h.2) ho hL⟩
      · obtain ⟨hd,h⟩ := forestChoiceCharts_supported w x p ts ho hL.2 B hB
        refine ⟨(measurableDomain_map ..).mpr hd,(paramSupported_map ..).mpr (h.mono fun q U hu => hu.1.fork hu.2)⟩
  termination_by structural T

  theorem forestChoiceCharts_supported (w : CompactWeights) (x : X) (a : ClockLevel) (T : CompactForest X)
      (ho : orderedForest a T) (hL : T.occupied) (C : ChoiceChart (CompactForest X)) (hC : C∈forestChoiceCharts w x a T) :
      C.measurableDomain ∧ C.paramSupported (fun q U => ForestChoiceResult x a T q U ∧ U.length≠0) := by
    cases T with
    | nil => cases hC
    | cons T ts =>
      simp only [forestChoiceCharts,List.mem_append,List.mem_map] at hC
      rcases hC with ⟨C,hC,rfl⟩|⟨C,hC,rfl⟩
      · obtain ⟨hd,h⟩ := choiceCharts_supported w x a T ho.2.1 hL.1 C hC
        refine ⟨(measurableDomain_map ..).mpr hd,(paramSupported_map ..).mpr (h.mono fun q U hu =>
          ⟨hu.left ho hL.2,by simp [CompactForest.length]⟩)⟩
      · obtain ⟨hd,h⟩ := forestChoiceCharts_supported w x a ts ho.2.2 hL.2 C hC
        refine ⟨(measurableDomain_map ..).mpr hd,(paramSupported_map ..).mpr (h.mono fun q U hu =>
          ⟨hu.1.right ho hL.1,by simp [CompactForest.length]⟩)⟩
  termination_by structural T
end

end CompactTree
end
end SKSharp.Heat
