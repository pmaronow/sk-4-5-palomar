module
public import ShortMixedNested
public import KRetainedDoubleRoot

@[expose] public section

open MeasureTheory Set SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat.Sites

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem hardClockGate_retainedSplit (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ)
    (U : CompactTree X) :
    clockGateFactor (hardClockGate q) (x,y,true) U*f U = retainedSplitTest q x y f U := by
  by_cases hs : U.shareLeaf x y
  · simp [clockGateFactor,retainedSplitTest,hs]
  · by_cases hl : U.sharedLevel x y=q
    · simp [clockGateFactor,retainedSplitTest,hardClockGate,hs,hl]
    · simp [clockGateFactor,retainedSplitTest,hardClockGate,hs,hl]

theorem retainedDoubleRun_eq_gated (w : CompactWeights) (lower q : ClockLevel)
    (o p x y z t : X) (h : DoubleRetainedFresh o p x y z t) (f : CompactTree X → ℝ) :
    retainedDoubleRun w lower q o p x y z t f =
      (scalarPairTree o p q).run w lower [x,y,z,t]
        (fun U => clockGateProduct (hardClockGate q) [(x,y,true),(z,t,true)] U * f U) := by
  let T := scalarPairTree o p q
  let K : X → Prop := fun u => u=x ∨ u=y
  have ho : T.orderedForks := by
    simp [T,scalarPairTree,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest]
  unfold retainedDoubleRun
  change T.run w lower [x,y] (retainedSplitTest q x y (fun U => U.run w lower [z,t] (retainedSplitTest q z t f))) =
    T.run w lower ([x,y]++[z,t]) _
  rw [CompactTree.run_append]
  apply run_congr (keep := fun _ => False) w (fun _ _ => id) lower T ho
  intro U hU _ hL
  have hx : U.labels.count x=1 := by
    have hf : x ∉ T.labels := by simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,h.xo,h.xp]
    rw [hL,Multiset.count_add,Multiset.count_eq_zero_of_notMem hf,add_zero]
    simp [h.xy]
  have hy : U.labels.count y=1 := by
    have hf : y ∉ T.labels := by simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,h.yo,h.yp]
    rw [hL,Multiset.count_add,Multiset.count_eq_zero_of_notMem hf,add_zero]
    simp [h.xy,h.xy.symm]
  obtain ⟨S,hS⟩ := keep_member K x (Or.inl rfl) U (Multiset.count_pos.mp (by rw [hx]; decide))
  rw [← hardClockGate_retainedSplit,← Sites.run_mul]
  refine run_congr (keep := K) w (xs := [z,t]) ?_ lower U hU _ _ ?_
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact fun h' => h'.elim (h.second x (by simp)).1 (h.second y (by simp)).1
    · exact fun h' => h'.elim (h.second x (by simp)).2 (h.second y (by simp)).2
  · intro V hv hTr hVL
    have hxV : V.labels.count x=1 := by
      rw [hVL,Multiset.count_add,hx]
      simp [(h.second x (by simp)).1,(h.second x (by simp)).2]
    have hyV : V.labels.count y=1 := by
      rw [hVL,Multiset.count_add,hy]
      simp [(h.second y (by simp)).1,(h.second y (by simp)).2]
    have h₁ := U.trim_pair_geometry K S hU (Or.inl rfl) (Or.inr rfl) hx hy hS
    have h₂ := V.trim_pair_geometry K S hv (Or.inl rfl) (Or.inr rfl) hxV hyV (hTr.trans hS)
    have hG : clockGateFactor (hardClockGate q) (x,y,true) U =
        clockGateFactor (hardClockGate q) (x,y,true) V := by
      unfold clockGateFactor
      dsimp only
      rw [h₁.1,h₁.2,h₂.1,h₂.2]
    change clockGateFactor (hardClockGate q) (x,y,true) U*retainedSplitTest q z t f V =
      (clockGateFactor (hardClockGate q) (x,y,true) V*(clockGateFactor (hardClockGate q) (z,t,true) V*1))*f V
    rw [hG,mul_one,mul_assoc,hardClockGate_retainedSplit q z t f V,
      hardClockGate_retainedSplit q x y (retainedSplitTest q z t f) V]

end
end SKSharp.Scalar
