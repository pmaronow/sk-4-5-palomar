module
public import SX.Short.Statements.PrimitiveBV
public import HeatCubicFluctuationLaw

namespace SKSharp.Short.Proofs

private theorem clip_two_of_abs_le {x : ℝ} (h : |x| ≤ 2) : SKUpper.clip 2 x = x := by
  unfold SKUpper.clip
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

public theorem PrimitiveUnclip : SKSharp.Primitive.UnclipStatement := by
  intro β r a ha
  unfold SKSharp.Primitive.unclipped
  intro p
  dsimp only [SKSharp.Primitive.fresh, SKSharp.Primitive.value,
    SKSharp.Primitive.zeroOrder, SKSharp.Primitive.zeroChart]
  dsimp only [SKSharp.shortFreshTerm, SKSharp.shortClippedFresh]
  congr 1
  congr 1
  funext U
  split_ifs with h
  · congr 1
    unfold SKSharp.Heat.Sites.productMoment SKSharp.Heat.Sites.truncatedProductMoment
    congr 1
    funext w
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [clip_two_of_abs_le (SKSharp.Heat.Sites.markedFluctuation_abs_le_two r.D U i w)]
  · rfl

end SKSharp.Short.Proofs
