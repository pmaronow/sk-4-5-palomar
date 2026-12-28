module
public import SX.Short.Statements.TwigTargets

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

theorem shortTwigScalar : ShortTwigScalarStatement := by
  intro X D clock mass q keep old x y hOld hx hy z
  have hb : siteScalarBeta D ≠ 0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  let f := fun U : CompactTree X => maskedScalarTree (siteScalarBeta D) (imageProfile D)
    (varianceMap D q) keep U z
  have hret := trial_signed_run_retime D clock mass q [x,y] (.twig old) trivial
    (by simp [Sites.Before,CompactTree.twig]) f
  dsimp only
  rw [hret, ← (mass.1 q).1]
  exact ⟨exteriorTwig_two_choices _ hb _ _ hs mass.2.1 _ keep old x y hOld hx hy z,
    exteriorTwig_two_choices_between _ hb _ _ hs mass.2.1 _ keep old x y hOld hx hy z⟩

end
end SKSharp
