module
public import SX.Expand.Statements.PhysicalClip

namespace SKSharp.Expand.Proofs

open MeasureTheory ProbabilityTheory QuantitativePaper SKUpper

private theorem conditionalFour_pair_product (D : Trial) (q : Level)
    (F G : SKSharp.Path.PairSpin D → ℝ) (ω : Sample D)
    (hω : SKSharp.Path.draw D q ω = SKUpper.terminalKernel D q ω) :
    SKSharp.Heat.Spine.conditionalFour D q (fun t => F t.1 * G t.2) ω =
      SKSharp.expPhysFour D q q F G ω := by
  let _ : IsMarkovKernel (SKUpper.terminalKernel D q) :=
    vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  unfold SKSharp.Heat.Spine.conditionalFour SKSharp.expPhysFour SKSharp.Heat.pathPairRead
  rw [hω]
  simp only [Kernel.prod_apply]
  exact integral_prod_mul F G

public theorem PhysicalFourStar : SKSharp.ExpPhysFourStarStatement := by
  unfold SKSharp.ExpPhysFourStarStatement
  intro D ht q F G
  have hstar := SKSharp.Heat.Sites.star_test D ht q
    (SKSharp.Heat.Sites.fourNames (id : Fin 4 → Fin 4))
    (Sum.inl_injective.comp Function.injective_id) (fun t => F t.1 * G t.2)
  refine Eq.trans ?_ (hstar.trans ?_)
  · rfl
  · apply integral_congr_ae
    filter_upwards [SKSharp.Path.draw_native D q] with ω hω
    exact conditionalFour_pair_product D q F G ω hω

end SKSharp.Expand.Proofs
