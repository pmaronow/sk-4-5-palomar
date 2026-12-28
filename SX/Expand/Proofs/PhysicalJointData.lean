module
public import SX.Expand.Statements.PhysicalSpine
public import EnergySpineEndpoint

namespace SKSharp.Expand.Proofs

open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Scalar

private theorem comb_ordered_cut {X : Type} (p : ClockLevel) (b : Placement.Observations X) :
    ∀ a : ClockLevel, (a :: (b.map Prod.fst ++ [p])).Pairwise (· ≤ ·) →
      Spine.ordered a (Placement.comb b) ∧ Spine.cut a (Placement.comb b) ≤ p := by
  induction b with
  | nil =>
    intro a h
    have hap : a ≤ p := (List.pairwise_cons.mp h).1 p (by simp)
    exact ⟨trivial, hap⟩
  | cons z b ih =>
    intro a h
    obtain ⟨q, c, d⟩ := z
    have h2 : (a :: q :: (b.map Prod.fst ++ [p])).Pairwise (· ≤ ·) := h
    obtain ⟨h0, h1⟩ := List.pairwise_cons.mp h2
    have haq : a ≤ q := h0 q (by simp)
    obtain ⟨hord, hcut⟩ := ih q h1
    exact ⟨⟨haq, hord⟩, hcut⟩

private theorem comb_sideOrdered {X : Type} :
    ∀ b : Placement.Observations X, Spine.sideOrdered (Placement.comb b)
  | [] => trivial
  | (_, _, _) :: b => by
    refine ⟨?_, ?_, comb_sideOrdered b⟩
    · simp [CompactTree.twig, shapeOf, forestShapeOf, forestClockOrdered, clockOrdered]
    · simp [forestShapeOf, forestClockOrdered]

public theorem PhysicalJointData : SKSharp.ExpPhysJointDataStatement := by
  unfold SKSharp.ExpPhysJointDataStatement
  intro j x hx hlab
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) := hx
  have hmap : (SKSharp.jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    unfold SKSharp.jointPast
    rw [List.map_ofFn]
    rfl
  have hpos : (0 :: (List.ofFn x.1 ++ [x.2])).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun y _ => (show (0 : ClockLevel) ≤ y from y.property.1), hx'⟩
  obtain ⟨hord, hcut⟩ :=
    comb_ordered_cut x.2 (SKSharp.jointPast x.1) 0 (by rw [hmap]; exact hpos)
  have hside := comb_sideOrdered (SKSharp.jointPast x.1)
  have hlabT : ((Placement.comb (SKSharp.jointPast x.1)).plug
      (scalarPairTree (Sum.inl ((none, false) : JointName j)) (Sum.inl (none, true)) x.2)).labels
      = (Sites.emptyNames (JointName j)).val := hlab
  have hnd : ((Placement.comb (SKSharp.jointPast x.1)).plug
      (scalarPairTree (Sum.inl ((none, false) : JointName j)) (Sum.inl (none, true)) x.2)).labels.Nodup := by
    rw [hlabT]
    exact (Sites.emptyNames (JointName j)).nodup
  have hSn : (Placement.comb (SKSharp.jointPast x.1)).labels.Nodup := by
    have h := hnd
    rw [Spine.plug_labels, scalarPairTree_labels] at h
    exact (Multiset.nodup_add.mp h).1
  have hcov : ∀ o : JointName j,
      Sum.inl o ∈ ((Placement.comb (SKSharp.jointPast x.1)).plug
        (scalarPairTree (Sum.inl ((none, false) : JointName j)) (Sum.inl (none, true)) x.2)).labels := by
    intro o
    rw [hlabT]
    exact Finset.mem_val.mpr (MarkedNames.active_original ∅ o)
  unfold SKSharp.expPhysChart
  dsimp only
  refine ⟨?_, ?_, hnd, hside, hSn, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrArg Prod.snd h)
  · exact (Spine.clockOrdered_plug (Placement.comb (SKSharp.jointPast x.1)) 0
      (scalarPairTree (Sum.inl ((none, false) : JointName j)) (Sum.inl (none, true)) x.2)).mpr
        ⟨hord, hside, ⟨hcut, trivial, trivial, trivial⟩⟩
  · intro o ho1 ho2
    have h := hcov o
    rw [Spine.plug_labels, scalarPairTree_labels, Multiset.mem_add] at h
    rcases h with h | h
    · exact h
    · simp [ho1, ho2] at h

end SKSharp.Expand.Proofs
