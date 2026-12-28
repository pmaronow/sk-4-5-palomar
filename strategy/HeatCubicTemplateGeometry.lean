module
public import HeatCubicPrefixSlide
public import PlacementPrefix
public import ShortMixedScalarSpine
public import KCompactClockGate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine SKSharp.Heat.Cubic

variable {X I : Type} {k : ℕ}

theorem activeChild_retime (B : Fin k → CompactTree X) (σ : Times) (z : X) :
    activeChild (fun i => (B i).retimeClocks σ) z=activeChild B z := by
  unfold activeChild
  simp only [CompactTree.retime_labels]

theorem pairChild_retime (B : Fin k → CompactTree X) (σ : Times) (x y : X) :
    pairChild (fun i => (B i).retimeClocks σ) x y=pairChild B x y := by
  unfold pairChild
  simp only [activeChild_retime]

theorem Frame.pairChild_prefix (V T : CompactTree X) {p : ClockLevel} {x y : X}
    (U S : Spine X) (B : Fin k → CompactTree X) (hf : Frame V p T x y (U.concat S) B)
    (hp : p∈T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes)
    {z r : X} (hz : z∈V.labels) (hr : r∈V.labels) (hFresh : V.sharedLevel z r∉T.forkNodes)
    (j : Fin k) (hj : pairChild B z r=some j) :
    (activeChild B z=some j ∨ z∈U.labels) ∧ (activeChild B r=some j ∨ r∈U.labels) := by
  have hn : ((U.concat S).plug (.fork p (indexedForest B))).labels.Nodup := hf.plug ▸ hf.names
  have hOff : ((U.concat S).plug (.fork p (indexedForest B))).sharedLevel z r≠p := by
    rw [←hf.plug]
    exact fun h => hFresh (h ▸ hp)
  obtain ⟨hz',hr'⟩ := pairChild_split_away (U.concat S) p B hn z r hOff j hj
  have hT : (forestLabels (indexedForest B)).Nodup := by
    rw [Spine.plug_labels,Multiset.nodup_add] at hn
    exact hn.2.1
  have hActive (a : X) (ha : activeChild B a=some j) : a∈forestLabels (indexedForest B) :=
    (SKSharp.Scalar.mem_indexedForest_labels B a).mpr ⟨j,(activeChild_some B hT a j).mp ha⟩
  refine ⟨hz'.elim (fun h => Or.inr ?_) Or.inl,hr'.elim (fun h => Or.inr ?_) Or.inl⟩
  · have hB : activeChild B r=some j := by simpa only [pairChild,h] using hj
    exact hf.prefix_mem hs (hActive r hB) ((activeChild_none B z).mp h) hz
      (by rw [CompactTree.sharedLevel_comm]; exact hFresh)
  · have hB : activeChild B z=some j := hz'.resolve_left (fun hn => by simp only [pairChild,hn,h,reduceCtorEq] at hj)
    exact hf.prefix_mem hs (hActive z hB) ((activeChild_none B r).mp h) hr hFresh

theorem Frame.retimed_pairChild_prefix (V T : CompactTree X) {p : ClockLevel} {x y : X}
    (U S : Spine X) (B : Fin k → CompactTree X) (hf : Frame V p T x y (U.concat S) B)
    (hp : p∈T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes) (σ : Times)
    {z r : X} (hz : z∈V.labels) (hr : r∈V.labels) (hFresh : V.sharedLevel z r∉T.forkNodes)
    (j : Fin k) (hj : pairChild (fun i => (B i).retimeClocks σ) z r=some j) :
    (activeChild (fun i => (B i).retimeClocks σ) z=some j ∨ z∈(U.retimeClocks σ).labels) ∧
      (activeChild (fun i => (B i).retimeClocks σ) r=some j ∨ r∈(U.retimeClocks σ).labels) := by
  rw [pairChild_retime] at hj
  rw [activeChild_retime,activeChild_retime,SKSharp.Scalar.spineRetime_labels]
  exact Frame.pairChild_prefix V T U S B hf hp hs hz hr hFresh j hj

end
end SKSharp.Heat.Placement
