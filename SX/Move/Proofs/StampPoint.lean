module
public import SX.Move.Statements.Stamps

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.CompactShape

private theorem stampStore_tendsto {I : Type} {l : Filter I} (L : List ClockLevel)
    (σ : I → Times) (q τ : Times)
    (hσ : ∀ u, Tendsto (fun i => σ i u) l (𝓝 (q u))) (z : ClockLevel) :
    Tendsto (fun i => SKSharp.moveStampStore L (σ i) τ z) l
      (𝓝 (SKSharp.moveStampStore L q τ z)) := by
  by_cases hz : z ∈ L
  · have e1 : (fun i => SKSharp.moveStampStore L (σ i) τ z) = fun _ => τ z :=
      funext fun i => by simp [SKSharp.moveStampStore, hz]
    have e2 : SKSharp.moveStampStore L q τ z = τ z := by simp [SKSharp.moveStampStore, hz]
    rw [e1, e2]
    exact tendsto_const_nhds
  · have e1 : (fun i => SKSharp.moveStampStore L (σ i) τ z) = fun i => σ i z :=
      funext fun i => by simp [SKSharp.moveStampStore, hz]
    have e2 : SKSharp.moveStampStore L q τ z = q z := by simp [SKSharp.moveStampStore, hz]
    rw [e1, e2]
    exact hσ z

private theorem stampTree_tendsto {X I : Type} {l : Filter I} (F : CompactTree X → ℝ)
    (hF : ∀ S : CompactShape X, Continuous (fun p : clocks S => F (CompactShape.realize S p)))
    (T : CompactTree X) (f : I → ClockLevel → ClockLevel) (g : ClockLevel → ClockLevel)
    (h : ∀ z, Tendsto (fun k => f k z) l (𝓝 (g z))) :
    Tendsto (fun k => F (T.retimeClocks (f k))) l (𝓝 (F (T.retimeClocks g))) := by
  have hMap (β : ClockLevel → ClockLevel) :
      T.retimeClocks β =
        CompactShape.realize (CompactShape.shapeOf T).1
          (mapClocks β (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2) := by
    rw [realize_mapClocks_retime, CompactShape.realize_shapeOf]
  have key := (hF (CompactShape.shapeOf T).1).continuousAt.tendsto.comp
    ((clockTendsto_iff (CompactShape.shapeOf T).1 _ _).mp
      (treeClockTendsto_retime (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
        (f := f) (F := g) h))
  simpa only [Function.comp_def, hMap] using key

public theorem StampPoint : SKSharp.MoveStampPointStatement := by
  unfold SKSharp.MoveStampPointStatement
  intro X I l w hL hR R F hF σ q hσ τ hsep
  obtain ⟨_, hFc⟩ := hF
  have hfac := R.factor_tendsto hL hR (fun i => SKSharp.moveStampStore R.freeSlots (σ i) τ)
    (SKSharp.moveStampStore R.freeSlots q τ)
    (fun z => stampStore_tendsto R.freeSlots σ q τ hσ z) hsep
  have htree := stampTree_tendsto F hFc R.tree
    (fun i => SKSharp.moveStampStore R.freeSlots (σ i) τ)
    (SKSharp.moveStampStore R.freeSlots q τ)
    (fun z => stampStore_tendsto R.freeSlots σ q τ hσ z)
  unfold Route.panel
  exact hfac.mul htree

end SKSharp.Move.Proofs
