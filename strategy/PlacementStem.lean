module
public import PlacementCombFrame
public import KSitesSpineProjection
public import KSitesMovingGeometry
public import HeatSharedChild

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

variable {x y : X} {b : Observations X} {σ τ : Times}

open SKSharp.Thermal

variable {I : Set ClockLevel} {S U V : Spine X} {B : CompactTree X}

def stem : Spine X → Set ClockLevel
  | .hole => ∅
  | .fork q _ S _ => insert q (stem S)

theorem stem_retime (σ : Times) (S : Spine X) : stem (S.retimeClocks σ) = σ '' stem S := by
  induction S with
  | hole => simp [Spine.retimeClocks,stem]
  | fork p L S R ih => simp [Spine.retimeClocks,stem,ih]

theorem stem_bounds (S : Spine X) (ho : StrictAt a (S.plug (.fork p cs))) :
    a < p ∧ ∀ q∈stem S, a < q ∧ q < p := by
  induction S generalizing a with
  | hole => exact ⟨(strict_fork ..).mp ho |>.1,fun _ h => h.elim⟩
  | fork q L S R ih =>
    rw [Spine.plug,strict_fork,orderedForest_append_iff,ordered_cons] at ho
    obtain ⟨hqp,h⟩ := ih ho.2.2.1
    refine ⟨ho.1.trans hqp,fun r hr => ?_⟩
    rcases Set.mem_insert_iff.mp hr with rfl|h'
    · exact ⟨ho.1,hqp⟩
    exact ⟨ho.1.trans (h r h').1,(h r h').2⟩

theorem stem_slot (S : Spine X) (T : CompactTree X) (hq : q∈stem S) : q∈(S.plug T).forkNodes := by
  refine ((S.plug T).mem_windowForks univ q).mp ?_ |>.2
  induction S with
  | hole => exact False.elim hq
  | fork p L S R ih =>
    simp only [Spine.plug,windowForks,Set.mem_univ,ite_true,CompactForest.windowForks_append,
      CompactForest.windowForks,Multiset.mem_cons,Multiset.mem_add]
    exact (Set.mem_insert_iff.mp hq).imp_right (fun h => Or.inr (Or.inl (ih h)))

theorem crossing (S : Spine X) (T : CompactTree X) (hn : (S.plug T).labels.Nodup)
    (hx : x∈T.labels) (hy : y∉T.labels) (hY : y∈(S.plug T).labels) :
    (S.plug T).sharedLevel x y ∈ stem S := by
  induction S with
  | hole => exact False.elim (hy hY)
  | fork p L S R ih =>
    have hSide := (Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx
    have hx' : x∈(S.plug T).labels := S.mem_plug T hx
    have h₁ : ¬(x∈forestLabels L ∧ y∈forestLabels L) := fun h => hSide.1 h.1
    have h₂ : ¬(x∈forestLabels R ∧ y∈forestLabels R) := fun h => hSide.2.2 h.1
    simp only [Spine.plug,sharedLevel,Rearranged.append_level,Rearranged.skip _ h₁,sharedLevelForest]
    split_ifs with h
    · have hN : (S.plug T).labels.Nodup := by
        simp only [Spine.plug,CompactTree.labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at hn
        exact hn.2.1.1
      exact Set.mem_insert_of_mem _ (ih hN h.2)
    · rw [Rearranged.skip _ h₂]
      exact Set.mem_insert _ _

theorem crossing_prefix (U V : Spine X) (T : CompactTree X) (hV : stem V ⊆ I)
    (hn : (U.plug (V.plug T)).labels.Nodup) (hx : x∈T.labels) (hy : y∉T.labels)
    (hY : y∈(U.plug (V.plug T)).labels)
    (he : (U.plug (V.plug T)).sharedLevel x y ∉ I) : y∈U.labels := by
  rw [Spine.plug_labels] at hY
  rcases Multiset.mem_add.mp hY with h|h
  · exact h
  rw [U.level_in_plug _ hn (V.mem_plug T hx) h] at he
  rw [Spine.plug_labels,Multiset.nodup_add] at hn
  exact (he (hV (crossing V T hn.2.1 hx hy h))).elim

theorem empty_window (hn : ∀ p∈I, p∉forestForkNodes cs) : cs.windowForks I=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro p hp
  obtain ⟨hI,hp⟩ := (cs.mem_windowForks _ p).mp hp
  exact hn _ hI hp

theorem avoid_prefix (h : SideAvoids I S) (hs : ∀ p∈stem S, p∉I) : S.avoidsWindow I := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    exact ⟨hs p (Set.mem_insert ..),empty_window (fun r hr => (h.1 r hr).1),
      ih h.2 (fun r hr => hs r (Set.mem_insert_of_mem _ hr)),empty_window (fun r hr => (h.1 r hr).2)⟩

end
end SKSharp.Heat.Placement
