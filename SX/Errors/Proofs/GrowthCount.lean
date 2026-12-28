module
public import SX.Errors.Statements.Growth

namespace SKSharp.Errors.Proofs

open SKSharp.Heat SKSharp.Heat.Placement

private theorem comb_leafCount_aux {X : Type} (x y : X) (p : ClockLevel)
    (b : Observations X) :
    (combTree x y p b).leafCount = 2 * (b.length + 1) := by
  induction b with
  | nil =>
      rw [comb_empty]
      change (CompactTree.fork p
        (.cons (.twig x) (.cons (.twig y) .nil))).leafCount = 2
      rfl
  | cons z b ih =>
      obtain ⟨q, c, d⟩ := z
      rw [comb_cons]
      change 1 + (1 + ((combTree x y p b).leafCount + 0)) =
        2 * (b.length + 1 + 1)
      rw [ih]
      omega

public theorem GrowthCount : SKSharp.ErrGrowthCountStatement := by
  intro j x
  have hlen : (SKSharp.jointPast x.1).length = j := by
    simp [SKSharp.jointPast]
  constructor
  · unfold SKSharp.jointTree
    rw [comb_leafCount_aux, hlen]
  · unfold SKSharp.jointTree
    rw [comb_size, hlen]

end SKSharp.Errors.Proofs
