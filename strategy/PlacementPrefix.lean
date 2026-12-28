module
public import PlacementStem
public import HeatCubicSidePrefix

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

theorem retime_concat (σ : Times) (U V : Spine X) :
    (U.concat V).retimeClocks σ = (U.retimeClocks σ).concat (V.retimeClocks σ) := by
  induction U with
  | hole => rfl
  | fork p L S R ih => simp only [Spine.concat,Spine.retimeClocks,ih]

theorem stem_retime_bounds (S : Spine X)
    (ho : StrictAt a ((S.plug (.fork p cs)).retimeClocks σ)) :
    a < σ p ∧ ∀ q∈stem S, a < σ q ∧ σ q < σ p := by
  rw [Spine.retime_plug,CompactTree.retimeClocks] at ho
  obtain ⟨h,h'⟩ := stem_bounds _ ho
  rw [stem_retime] at h'
  exact ⟨h,fun r hr => h' _ (Set.mem_image_of_mem _ hr)⟩

theorem split_stem (hs : SideAvoids I S)
    (ho : StrictAt a ((S.plug (.fork p cs)).retimeClocks σ))
    (he : ∀ q∈stem S, q∉I → ∀ r∈I, σ q < σ r) :
    ∃ U V : Spine X, S=U.concat V ∧ U.avoidsWindow I ∧ stem V ⊆ I := by
  induction S generalizing a with
  | hole => exact ⟨.hole,.hole,rfl,trivial,Set.empty_subset _⟩
  | fork q L S R ih =>
    simp only [Spine.plug,CompactTree.retimeClocks,strict_fork,CompactForest.retime_append,
      orderedForest_append_iff,CompactForest.retimeClocks,ordered_cons] at ho
    have hS : StrictAt (σ q) ((S.plug (.fork p cs)).retimeClocks σ) := ho.2.2.1
    by_cases hq : q∈I
    · refine ⟨.hole,.fork q L S R,rfl,trivial,?_⟩
      intro r hr
      rcases Set.mem_insert_iff.mp hr with rfl|hr
      · exact hq
      by_contra hr'
      exact (he r (Set.mem_insert_of_mem _ hr) hr' q hq).not_ge ((stem_retime_bounds S hS).2 r hr).1.le
    obtain ⟨U,V,rfl,hU,hV⟩ := ih hs.2 hS (fun r hr => he r (Set.mem_insert_of_mem _ hr))
    exact ⟨.fork q L U R,V,rfl,⟨hq,empty_window (fun r hr => (hs.1 r hr).1),hU,
      empty_window (fun r hr => (hs.1 r hr).2)⟩,hV⟩

variable {n : ℕ} {G : Fin n → CompactTree X}

theorem Frame.split (hf : Frame R.tree p T x y S G) (hr : R∈routes a l T)
    (ho : StrictAt (σ a) (R.tree.retimeClocks σ))
    (hgap : ∀ q∈R.freeSlots, σ q < σ p → ∀ r∈T.forkNodes, σ q < σ r) :
    ∃ U V : Spine X, S=U.concat V ∧ U.avoidsWindow ↑T.forkNodes ∧ stem V ⊆ ↑T.forkNodes := by
  rw [hf.plug] at ho
  refine split_stem hf.fixed ho (fun q hq hn => ?_)
  have ht : q∈R.tree.forkNodes := hf.plug.symm ▸ stem_slot S _ hq
  exact hgap q (((route_has_slot hr q).mp ht).resolve_right hn) ((stem_retime_bounds S ho).2 q hq).2

theorem Frame.retime (hf : Frame B p T x y (U.concat V) G)
    (hu : U.avoidsWindow ↑T.forkNodes)
    (h : ∀ q∉T.forkNodes, τ q=σ q) :
    B.retimeClocks τ =
      ((U.retimeClocks σ).concat (V.retimeClocks τ)).plug
        (.fork (τ p) (indexedForest (fun i => (G i).retimeClocks σ))) := by
  have h₁ := U.retime_congr_of_avoidsWindow τ σ h hu
  have h₂ := CompactForest.retime_congr_of_window_empty τ σ h _ (empty_window (I := ↑T.forkNodes) hf.late)
  rw [hf.plug,Spine.retime_plug,retime_concat,h₁,CompactTree.retimeClocks,h₂,retime_indexedForest]

theorem Frame.prefix_mem (hf : Frame B p T x y (U.concat V) G) (hv : stem V ⊆ ↑T.forkNodes)
    {z r : X} (hz : z∈forestLabels (indexedForest G)) (hr : r∉forestLabels (indexedForest G))
    (hR : r∈B.labels) (he : B.sharedLevel z r∉T.forkNodes) : r∈U.labels := by
  have hn := hf.names
  rw [hf.plug,Spine.concat_plug] at hR he hn
  exact crossing_prefix U V (.fork p (indexedForest G)) hv hn hz hr hR he

end
end SKSharp.Heat.Placement
