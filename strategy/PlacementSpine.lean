module
public import PlacementNames
public import KMovingSpineChart

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

variable {l : List (X × ClockLevel)} {R : Route X}

variable {P : Prop}

theorem below_append (p : ClockLevel) (x : X) (P : Prop) (L R : CompactForest X) :
    BelowForest p x P (L.append R) ↔ BelowForest p x P L ∧ BelowForest p x P R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => simp [CompactForest.append,BelowForest]
  | cons T cs _ ih => simp only [CompactForest.append,BelowForest,ih,and_assoc]

theorem Below.plug (S : Spine X) (h : Below p x P (S.plug T)) : Below p x P T := by
  induction S with
  | hole => exact h
  | fork q L S R ih => exact ih ((below_append _ _ _ _ _).mp h.2).2.1

theorem Below.in_fork (S : Spine X) (h : Below p x P (S.plug (.fork p cs))) :
    x∈forestLabels cs ↔ P := (h.plug S).1 rfl

theorem Below.exterior (S : Spine X) (h : Below p x False (S.plug (.fork p cs)))
    (hx : x∈(S.plug (.fork p cs)).labels) : x∈S.labels := by
  rw [Spine.plug_labels] at hx
  exact (Multiset.mem_add.mp hx).resolve_right (fun hi => (h.in_fork S).mp hi)

mutual
  theorem Below.absent (T : CompactTree X) (h : Below p x True T) (hx : x∉T.labels) :
      p ∉ T.forkNodes := by
    cases T with
    | leaf => simp [forkNodes]
    | fork q cs =>
      simp only [forkNodes,Finset.mem_insert,not_or]
      exact ⟨fun he => hx ((h.1 he.symm).mpr trivial),BelowForest.absent cs h.2 hx⟩
  termination_by structural T

  theorem BelowForest.absent (cs : CompactForest X) (h : BelowForest p x True cs) (hx : x∉forestLabels cs) :
      p∉forestForkNodes cs := by
    cases cs with
    | nil => simp [forestForkNodes]
    | cons T cs =>
      simp only [forestLabels,Multiset.mem_add,not_or] at hx
      simp only [forestForkNodes,Finset.mem_union,not_or]
      exact ⟨Below.absent T h.1 hx.1,BelowForest.absent cs h.2 hx.2⟩
  termination_by structural cs
end

def SideAvoids (I : Set ClockLevel) : Spine X → Prop
  | .hole => True
  | .fork _ L S R => (∀ p ∈ I, p ∉ forestForkNodes L ∧ p ∉ forestForkNodes R) ∧ SideAvoids I S

theorem sides_avoid (I : Set ClockLevel) (S : Spine X) (hx : x∈T.labels)
    (hd : (S.plug T).labels.Nodup) (h : ∀ p ∈ I, Below p x True (S.plug T)) :
    SideAvoids I S := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    have hm : x∈(S.plug T).labels := by rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inr hx)
    have he (p) (hp : p∈I) : BelowForest p x True L ∧ Below p x True (S.plug T) ∧ BelowForest p x True R :=
      (below_append _ _ _ _ _).mp (h p hp).2
    simp only [Spine.plug,labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at hd
    refine ⟨fun p hp => ?_,ih hd.2.1.1 (fun p hp => (he p hp).2.1)⟩
    obtain ⟨hl,_,hr⟩ := he p hp
    exact ⟨hl.absent L (fun hx' => Multiset.disjoint_left.mp hd.2.2 hx' (Multiset.mem_add.mpr (Or.inl hm))),
      hr.absent R (Multiset.disjoint_left.mp hd.2.1.2.2 hm)⟩

end
end SKSharp.Heat.Placement
