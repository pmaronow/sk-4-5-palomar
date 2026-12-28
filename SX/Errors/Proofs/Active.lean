module
public import SX.Errors.Statements.Current
public import ShortMixedDoublePrice
public import ShortMixedGates
public import ShortMixedScalarTie
public import KSitesSpineProjection
public import KSpineRetainedLocality
public import KRetainedTieRun
public import KClockGateTests
public import HeatGridSupported
public import SpineSupport
public import HeatMarkedNames

namespace SKSharp.Errors.Proofs

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Heat.CompactRow
open SKSharp.Heat.CompactTree Cavity SKSharp.Scalar
open scoped Classical

private theorem pair_transfer {X : Type} (S : Spine X) (Y : CompactTree X) (x y : X)
    (hx : x ∈ Y.labels) (hy : y ∈ Y.labels) (hz : S.omitsOutside y)
    (hsh : ¬Y.shareLeaf x y) (q : ClockLevel) (hlev : Y.sharedLevel x y = q) :
    ¬(S.plug Y).shareLeaf x y ∧ (S.plug Y).sharedLevel x y = q :=
  ⟨fun he => hsh ((S.shareLeaf_plug Y x y hz).mp he),
    (S.sharedLevel_plug Y x y hx hy hz).trans hlev⟩

public theorem Active : SKSharp.ErrActiveStatement := by
  intro r h i l hil U hU hg
  have hp₀ : 0 < r.p := h.hp.1
  have hp₁ : r.p < 1 := h.hp.2
  have hS : (r.S.plug (CompactTree.fork r.p r.P)).orderedForks := h.ho
  have hN : (r.S.plug (CompactTree.fork r.p r.P)).labels =
      (active (O := JointName r.j) (∅ : Labels)).val := h.names
  have hcut : r.S.cut 0 < r.p :=
    r.S.cut_lt_of_strict_plug_fork 0 r.p r.P hS (fun _ => hp₀)
  have hY : (CompactTree.fork r.p U : CompactTree r.X).orderedForks := hU.protectedRoot.ordered
  have hLater : CompactTree.forestAfter r.p U := hU.protectedRoot.later
  have hYS : (r.S.plug (CompactTree.fork r.p U)).orderedForks :=
    r.S.strict_plug_replace (CompactTree.fork r.p r.P) (CompactTree.fork r.p U) 0 hS hY (by
      intro q cs hq
      change (CompactTree.fork r.p U : CompactTree r.X) = .fork q cs at hq
      exact (CompactTree.fork.inj hq).1 ▸ hcut)
  have h2 := Multiset.coe_eq_coe.mpr (tags_pair_perm (O := JointName r.j) i l hil)
  change (↑(tags (marks (O := JointName r.j)) ({i,l} : Labels)) : Multiset r.X) =
      (↑(marks (O := JointName r.j) i ++ marks (O := JointName r.j) l) : Multiset r.X) at h2
  have hTags : (↑(r.tags i l) : Multiset r.X) +
      (active (O := JointName r.j) (∅ : Labels)).val =
      (active (O := JointName r.j) ({i,l} : Labels)).val := by
    change (↑(marks (O := JointName r.j) i ++ marks (O := JointName r.j) l) : Multiset r.X) +
      (active (O := JointName r.j) (∅ : Labels)).val =
      (active (O := JointName r.j) ({i,l} : Labels)).val
    rw [← h2, tags_labels]
  have hNames : (r.S.plug (CompactTree.fork r.p U)).labels =
      (active (O := JointName r.j) ({i,l} : Labels)).val := by
    rw [Spine.plug_labels, CompactTree.labels, hU.labels, add_left_comm,
      ← show (CompactTree.fork r.p r.P : CompactTree r.X).labels =
        CompactTree.forestLabels r.P from rfl,
      ← Spine.plug_labels, hN, hTags]
  have hi : i ∈ ({i,l} : Labels) := Finset.mem_insert_self _ _
  have hl : l ∈ ({i,l} : Labels) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hMem : ∀ k ∈ ({i,l} : Labels), ∀ b : Bool,
      mark (O := JointName r.j) k b ∈ CompactTree.forestLabels U := by
    intro k hk b
    rw [hU.labels, Multiset.mem_add]
    left
    rw [Multiset.mem_coe]
    change mark (O := JointName r.j) k b ∈ marks i ++ marks l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · cases b <;> simp [marks]
    · cases b <;> simp [marks]
  have hx : ∀ k e, mark (O := JointName r.j) k e ∉
      (r.S.plug (CompactTree.fork r.p r.P)).labels := by
    intro k e hm
    rw [hN] at hm
    exact Finset.notMem_empty k ((active_mark (O := JointName r.j) ∅ k e).mp hm)
  have hOut : ∀ k e, r.S.omitsOutside (mark (O := JointName r.j) k e) := fun k e =>
    r.S.omitsOutside_of_notMem (CompactTree.fork r.p r.P) _ (hx k e)
  have hg' : clockGateProduct (hardClockGate r.p)
      [pairClockGate i true, pairClockGate l true] (CompactTree.fork r.p U) ≠ 0 := hg
  have hNZi : clockGateFactor (hardClockGate r.p) (pairClockGate i true)
      (CompactTree.fork r.p U) ≠ 0 := by
    intro h0
    apply hg'
    simp [clockGateProduct, h0]
  have hNZl : clockGateFactor (hardClockGate r.p) (pairClockGate l true)
      (CompactTree.fork r.p U) ≠ 0 := by
    intro h0
    apply hg'
    simp [clockGateProduct, h0]
  obtain ⟨hsi, hli⟩ := SKSharp.Scalar.hardClockGate_nonzero r.p
    (mark (O := JointName r.j) i false) (mark i true) (CompactTree.fork r.p U) hNZi
  obtain ⟨hsl, hll⟩ := SKSharp.Scalar.hardClockGate_nonzero r.p
    (mark (O := JointName r.j) l false) (mark l true) (CompactTree.fork r.p U) hNZl
  have TI := pair_transfer r.S (CompactTree.fork r.p U) (mark (O := JointName r.j) i false)
    (mark i true) (hMem i hi false) (hMem i hi true) (hOut i true) hsi r.p hli
  have TL := pair_transfer r.S (CompactTree.fork r.p U) (mark (O := JointName r.j) l false)
    (mark l true) (hMem l hl false) (hMem l hl true) (hOut l true) hsl r.p hll
  have hSepI := U.separated_of_after_shared r.p hp₁ (mark (O := JointName r.j) i false)
    (mark i true) hLater hli
  have hSepL := U.separated_of_after_shared r.p hp₁ (mark (O := JointName r.j) l false)
    (mark l true) hLater hll
  refine ⟨hYS, hNames, hMem, hSepI, hSepL, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact TI.1
    · exact TL.1
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact TI.2
    · exact TL.2

end SKSharp.Errors.Proofs
