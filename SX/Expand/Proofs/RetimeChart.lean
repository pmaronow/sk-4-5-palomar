module
public import SX.Expand.Statements.Chart

namespace SKSharp.Expand.Proofs

private theorem retime_comb {X : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (x y : X) (p : SKSharp.Heat.ClockLevel) (b : SKSharp.Heat.Placement.Observations X) :
    (SKSharp.Heat.Placement.combTree x y p b).retimeClocks g =
      SKSharp.Heat.Placement.combTree x y (g p) (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [SKSharp.Heat.Placement.comb_cons, List.map_cons,
      SKSharp.Heat.Placement.comb_cons]
    simp only [SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks,
      SKSharp.Heat.CompactTree.retimeTwig, ih]

public theorem RetimeChart : SKSharp.ExpRetimeChartStatement := by
  intro j y x σ hy hx
  unfold SKSharp.jointTree
  rw [retime_comb, hy]
  congr 1
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [Function.comp, hx i]

end SKSharp.Expand.Proofs
