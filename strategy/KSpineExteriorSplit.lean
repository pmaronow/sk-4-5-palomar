module
public import KSpinePairPartition
public import SpineLevel
public import KClockGateTests

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

theorem Spine.sharedLevel_exterior_replace (S : Spine X) (T U : CompactTree X) (x y : X)
    (hx : x∈S.labels) (hy : y∈S.labels) (hxT : x∉T.labels) (hyT : y∉T.labels)
    (hxU : x∉U.labels) (hyU : y∉U.labels) :
    (S.plug T).sharedLevel x y=(S.plug U).sharedLevel x y := by
  induction S with
  | hole => exact False.elim (Multiset.notMem_zero x hx)
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.sharedLevel,Rearranged.append_level,CompactTree.sharedLevelForest,
      Spine.plug_labels,Multiset.mem_add,hxT,hyT,hxU,hyU,or_false]
    split_ifs with h
    · rw [ih h.1 h.2]
    · rfl

theorem Spine.avoidsWindow_singleton_of_excludesClock (q : ClockLevel) (S : Spine X)
    (hS : S.excludesClock q) : S.avoidsWindow {q} := by
  have hForest (cs : CompactForest X) (h : q∉forestForkNodes cs) : cs.windowForks {q}=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro j hj
    obtain ⟨he,hj⟩ := (CompactForest.mem_windowForks {q} j cs).mp hj
    exact h ((Set.mem_singleton_iff.mp he) ▸ hj)
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    exact ⟨fun h => hS.1 (Set.mem_singleton_iff.mp h).symm,hForest L hS.2.1,ih hS.2.2.1,hForest R hS.2.2.2⟩

theorem Spine.sharedLevel_exterior_ne (q : ClockLevel) (hq : q<1) (S : Spine X) (hS : S.excludesClock q)
    (T : CompactTree X) (x y : X) (hx : x∈S.labels) (hy : y∈S.labels)
    (hxT : x∉T.labels) (hyT : y∉T.labels) :
    (S.plug T).sharedLevel x y≠q := by
  let U : CompactTree X := .leaf 0
  have he := S.sharedLevel_exterior_replace T U x y hx hy hxT hyT
    (Multiset.notMem_zero x) (Multiset.notMem_zero y)
  rw [he]
  intro h
  rcases (S.plug U).sharedLevel_cases x y with h1|hf
  · exact hq.ne (h.symm.trans h1)
  · rw [h] at hf
    have hf' := ((S.plug U).mem_windowForks {q} q).mpr ⟨Set.mem_singleton q,hf⟩
    rw [S.windowForks_plug {q} U (S.avoidsWindow_singleton_of_excludesClock q hS)] at hf'
    exact Multiset.notMem_zero q hf'

theorem Spine.outside_congr_order_clock (w : CompactWeights) (x : X) (a q : ClockLevel)
    (S : Spine X) (T : CompactTree X) (hO : (S.plug T).orderedForks) (hB : Sites.Before a (S.plug T))
    (hS : S.excludesClock q) (hν : w.free {q}=0)
    (f g : Spine X → ℝ) (he : ∀ P,S.OutsideSupport x a T P→P.excludesClock q→f P=g P) :
    S.outside w x a f=S.outside w x a g := by
  let F (P : Spine X) := if P.excludesClock q then f P else g P
  calc
    _ = S.outside w x a F := S.outside_congr_noClock w q hν x a hS _ _ (fun P hP => (ite_eq_left hP).symm)
    _ = _ := S.outside_congr_support w x a T hO hB _ _ (fun P hP => by
      unfold F
      split_ifs with h
      · exact he P hP h
      · rfl)

end
end SKSharp.Heat
