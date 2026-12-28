module
public import SX.Errors.Statements.Current

namespace SKSharp.Errors.Proofs

private theorem map_fst_jointPast {j : ℕ} (u : Fin j → SKSharp.Heat.ClockLevel) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  simp [SKSharp.jointPast, List.map_ofFn, Function.comp_def]

private theorem excludes_comb {X : Type} (p : SKSharp.Heat.ClockLevel) :
    ∀ B : SKSharp.Heat.Placement.Observations X, (∀ q ∈ B.map Prod.fst, p ≠ q) →
      (SKSharp.Heat.Placement.comb B).excludesClock p := by
  intro B
  induction B with
  | nil => intro _; simp [SKSharp.Heat.Placement.comb, SKSharp.Heat.Spine.excludesClock]
  | cons z B ih =>
    intro h
    obtain ⟨q, c, d⟩ := z
    simp only [List.map_cons, List.forall_mem_cons] at h
    simp [SKSharp.Heat.Placement.comb, SKSharp.Heat.Spine.excludesClock,
      SKSharp.Heat.CompactTree.forestForkNodes, SKSharp.Heat.CompactTree.forkNodes,
      SKSharp.Heat.CompactTree.twig, ih h.2, h.1]

public theorem Clocks : SKSharp.ErrClocksStatement := by
  unfold SKSharp.ErrClocksStatement
  intro r
  obtain ⟨hpair, hmem⟩ := r.hx
  have hpos : ∀ q ∈ List.ofFn r.x.1 ++ [r.x.2], (0:SKSharp.Heat.ClockLevel) < q :=
    fun q hq => (hmem q hq).1.1
  have hp01 : r.p ∈ Set.Ioo (0:SKSharp.Heat.ClockLevel) 1 := (hmem r.x.2 (by simp)).1
  have hlt : ∀ q ∈ List.ofFn r.x.1, q < r.x.2 := fun q hq =>
    (List.pairwise_append.mp hpair).2.2 q hq r.x.2 (List.mem_singleton_self _)
  have hne : ∀ q ∈ (SKSharp.jointPast r.x.1).map Prod.fst, r.p ≠ q := by
    rw [map_fst_jointPast]
    intro q hq
    exact (hlt q hq).ne'
  have hord0 : List.Pairwise (· < ·)
      ((0:SKSharp.Heat.ClockLevel) :: ((SKSharp.jointPast r.x.1).map Prod.fst ++ [r.p])) := by
    rw [map_fst_jointPast]
    exact List.pairwise_cons.mpr ⟨fun q hq => hpos q hq, hpair⟩
  have hT := (SKSharp.Heat.Placement.comb_order (x := r.u) (y := r.v)
    (b := SKSharp.jointPast r.x.1) (a := (0:SKSharp.Heat.ClockLevel)) (p := r.p)).mpr hord0
  have hfork : (SKSharp.jointTree r.x).orderedForks := hT.2
  have hcl := SKSharp.Heat.Sites.forward 0 (SKSharp.jointTree r.x)
    (SKSharp.Heat.Deletion.from_strict hfork)
  have key := (SKSharp.Heat.Spine.clockOrdered_plug r.S 0
    (SKSharp.Heat.CompactTree.fork r.p r.P)).mp hcl
  have hcutle : r.S.cut 0 ≤ r.p := key.2.2.1
  exact ⟨hp01, key.1, key.2.1, excludes_comb r.p (SKSharp.jointPast r.x.1) hne, hcutle, hfork⟩

end SKSharp.Errors.Proofs
