module
public import SX.Short.Statements.PrimitiveArms

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Primitive
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Heat.Spine Cavity

private theorem joint_inl_mem {j : ℕ} (x : SKSharp.JointTimes j) (p : SKSharp.JointName j) :
    Sum.inl p ∈ (SKSharp.jointTree x).labels := by
  obtain ⟨c, b⟩ := p
  rcases c with _ | i <;> cases b <;>
    simp [SKSharp.jointTree, SKSharp.jointPast, comb_labels]

private def pairFree (j : ℕ) : Finset (Name (SKSharp.JointName j)) :=
  ((Finset.univ.erase ((none, false) : SKSharp.JointName j)).erase
    ((none, true) : SKSharp.JointName j)).map ⟨Sum.inl, Sum.inl_injective⟩

private theorem pairFree_mem {j : ℕ} (x : SKSharp.JointTimes j) (w : Name (SKSharp.JointName j))
    (hw : w ∈ pairFree j) :
    w ∈ (SKSharp.jointTree x).labels ∧ w ≠ Sum.inl ((none, false) : SKSharp.JointName j) ∧
      w ≠ Sum.inl ((none, true) : SKSharp.JointName j) := by
  unfold pairFree at hw
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hw
  have h1 := (Finset.mem_erase.mp hc).1
  have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  exact ⟨joint_inl_mem x c, fun h => h2 (Sum.inl_injective h), fun h => h1 (Sum.inl_injective h)⟩

private theorem local_identity {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    {T : Template o} {d : Family o Z} {R : RouteOn o} {σ : Times}
    (u : Split T d R σ)
    (hG : ∀ z, IgnoresMovingPair (D := r.D) (d.G z) (none, false) (none, true))
    (hM : T.motion d) (hR : R ∈ T.activeRoutes) (hN : namesOK o R) (z : Z)
    (hz : (z, σ) ∈ shiftAwaySet 0 T.pivotStamp T.tree R (T.lift ∘ d.x) d.t d.lo d.hi)
    (hv : ShiftAt 0 T.pivotStamp T.tree (T.lift (d.x z)) (d.t z) (d.lo z) (d.hi z)) :
    T.physical d R (z, σ) = ∑ K ∈ u.changes, change u K z := by
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hM
  have hpiv : T.pivotStamp ∈ T.tree.forkNodes := hm.pivot
  have hpne1 : T.pivotStamp ≠ 1 := hm.pivot_ne_top
  have hRc : R ∈ T.choices := (List.mem_filter.mp hR).1
  have hall : allFree o R := of_decide_eq_true (List.mem_filter.mp hR).2
  have hfs : ∀ i ∈ marksA o, R.tree.sharedLevel (mark i false) (mark i true) ∈ R.freeSlots :=
    fun i hi => hall i hi
  have hnot0 : ∀ i ∈ marksA o,
      R.tree.sharedLevel (mark i false) (mark i true) ∉ insert 0 T.tree.forkNodes :=
    fun i hi => freeSlots_disjoint T.unused hRc (hfs i hi)
  have hTop : (1 : ClockLevel) ∉ R.freeSlots := by
    intro h
    obtain ⟨z', hz', he⟩ := List.mem_map.mp ((freeSlots_sub hRc).subset h)
    exact T.top z' hz' he
  have hA : ∀ i ∈ marksA o, mark i false ∈ R.tree.labels ∧ mark i true ∈ R.tree.labels := by
    intro i hi
    have hN' : R.tree.labels = (active (marksA o)).val := hN
    rw [hN']
    exact ⟨by simpa using hi, by simpa using hi⟩
  have hFresh : ∀ i ∈ marksA o,
      R.tree.sharedLevel (mark i false) (mark i true) ∉ T.tree.forkNodes :=
    fun i hi h => hnot0 i hi (Finset.mem_insert_of_mem h)
  have hsl : ∀ i ∈ marksA o,
      rootPanelAt 0 T.tree (T.lift (d.x z)) σ (R.tree.sharedLevel (mark i false) (mark i true)) =
        σ (R.tree.sharedLevel (mark i false) (mark i true)) :=
    fun i hi => rootPanelAt_free σ (hnot0 i hi) (fun e => hTop (e ▸ hfs i hi))
  have hold : rootPanelAt 0 T.tree (T.lift (d.x z)) σ T.pivotStamp = T.lift (d.x z) T.pivotStamp :=
    hm.rootPanelAt_old z σ (Finset.mem_insert_of_mem hpiv) hv
  have hτ1 : rootPanelAt 0 T.tree (T.lift (d.x z)) σ 1 = 1 := hm.rootPanelAt_top z σ
  have hr0 : rootPanelAt 0 T.tree (T.lift (d.x z)) σ 0 = 0 := hm.rootPanelAt_root z σ
  have hpp : rootPanelAt 0 T.tree (T.lift (d.x z)) σ T.pivotStamp ≤ d.t z := by
    rw [hold]
    exact hv.forward
  have hnear : ∀ q ∈ R.freeSlots, σ q ∉ Icc (d.lo z) (d.hi z) :=
    fun q hq hmem => hz.1 (show ∃ q' ∈ R.freeSlots, σ q' ∈ Icc (d.lo z) (d.hi z) from ⟨q, hq, hmem⟩)
  have hOff : ∀ i ∈ marksA o,
      rootPanelAt 0 T.tree (T.lift (d.x z)) σ (R.tree.sharedLevel (mark i false) (mark i true)) ≠
        rootPanelAt 0 T.tree (T.lift (d.x z)) σ T.pivotStamp ∧
      rootPanelAt 0 T.tree (T.lift (d.x z)) σ (R.tree.sharedLevel (mark i false) (mark i true)) ≠
        d.t z := by
    intro i hi
    rw [hsl i hi, hold]
    constructor
    · intro e
      apply hnear _ (hfs i hi)
      rw [e]
      exact hv.old_pocket _ hpiv
    · intro e
      apply hnear _ (hfs i hi)
      rw [e]
      exact hv.new_pocket
  have hadj : ∀ q, q ∉ T.tree.forkNodes →
      rootPanelAt 0 T.tree (T.lift (d.x z)) σ q = adjusted σ q := by
    intro q hq
    by_cases h0 : q = 0
    · subst h0
      rw [hr0]
      show 0 = Function.update (Function.update σ 0 0) 1 1 0
      rw [Function.update_of_ne hm.root_top, Function.update_self]
    · by_cases h1 : q = 1
      · subst h1
        rw [hτ1]
        show 1 = Function.update (Function.update σ 0 0) 1 1 1
        rw [Function.update_self]
      · rw [rootPanelAt_free σ (by simpa [Finset.mem_insert, h0] using hq) h1]
        show σ q = Function.update (Function.update σ 0 0) 1 1 q
        rw [Function.update_of_ne h1, Function.update_of_ne h0]
  have hσ1 : adjusted σ 1 = 1 := by
    show Function.update (Function.update σ 0 0) 1 1 1 = 1
    rw [Function.update_self]
  have ho : (R.tree.retimeClocks (rootPanelAt 0 T.tree (T.lift (d.x z)) σ)).orderedForks :=
    hz.2.1.2
  have ho' : (R.tree.retimeClocks
      (Function.update (rootPanelAt 0 T.tree (T.lift (d.x z)) σ) T.pivotStamp (d.t z))).orderedForks :=
    hz.2.2.2
  have hG' : ∀ (u v : Name (SKSharp.JointName o.h) → Configuration r.D.N),
      (∀ w ∈ pairFree o.h, u w = v w) →
        d.G z (fun p => u (Sum.inl p)) = d.G z (fun p => v (Sum.inl p)) := by
    intro u v huv
    refine hG z _ _ (fun p hp1 hp2 => huv (Sum.inl p) ?_)
    unfold pairFree
    exact Finset.mem_map.mpr ⟨p, Finset.mem_erase.mpr ⟨hp2, Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ p⟩⟩, rfl⟩
  have key := truncatedProductMoment_panel_change r.D r.ht.1 o.b u.frame hpiv hpne1 u.clean
    (adjusted σ) (rootPanelAt 0 T.tree (T.lift (d.x z)) σ) hσ1 hτ1 hadj hpp ho ho'
    (marksA o) (d.G z) (pairFree o.h) hG' (fun w hw => pairFree_mem T.y w hw) hA hFresh hOff
  have hap := clippedShiftPanel_apply r.D r.ht.1 o.b d.G (marksA o) 0 T.pivotStamp T.tree R
    (T.lift ∘ d.x) d.t d.lo d.hi (z, σ) hz
  dsimp only at hap key
  exact hap.trans key

end
end SKSharp.Primitive

namespace SKSharp.Short.Proofs

open SKSharp.Primitive

public theorem PrimitiveLocalChange : SKSharp.Primitive.LocalChangeStatement := by
  intro β r o Z _ T d R hF σ u
  obtain ⟨hS, hM0, hR, hN⟩ := hF
  have hM : SKSharp.Heat.Placement.ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hM0
  have hΞ : Measurable (T.lift ∘ d.x) := T.mlift.comp d.mx
  have hmeas : MeasurableSet (away T d R σ) :=
    (SKSharp.Heat.Placement.shiftAwaySet_measurable 0 T.pivotStamp T.tree R (T.lift ∘ d.x) hΞ d.t
      d.lo d.hi hM.target_measurable hM.lo_measurable hM.hi_measurable).preimage
      (measurable_id.prodMk measurable_const)
  unfold LocalChange
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hM.valid] with z hz hv
  exact SKSharp.Primitive.local_identity u (fun z => (hS.2 z).1) hM0 hR hN z hz hv

end SKSharp.Short.Proofs
