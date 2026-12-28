module
public import SX.Move.Statements.Link

namespace SKSharp.Move.Proofs

private theorem centeredDraw_continuous (D : SKUpper.Trial)
    (a b : QuantitativePaper.Configuration D.N) :
    Continuous fun p : SKUpper.Level => SKSharp.Heat.centeredDrawOverlap D p (a, b) := by
  have h := QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)
  unfold SKSharp.Heat.centeredDrawOverlap SKUpper.expectedSelfOverlap
  exact continuous_const.sub h

private theorem moveChild_coord (D : SKUpper.Trial) {j : ℕ}
    (w : SKSharp.JointName (j+1) → QuantitativePaper.Configuration D.N) :
    Continuous fun z : SKSharp.JointTimes j × SKSharp.JointTest j D.N =>
      SKSharp.moveChild D z.1 z.2 w := by
  show Continuous fun z : SKSharp.JointTimes j × SKSharp.JointTest j D.N =>
    z.2 (fun k => w (SKSharp.moveSend (SKSharp.jointInclusion (SKSharp.JointName j) k))) *
      SKSharp.Heat.centeredDrawOverlap D z.1.2
        (w (SKSharp.moveSend (Sum.inr false)), w (SKSharp.moveSend (Sum.inr true)))
  have hG : Continuous fun z : SKSharp.JointTimes j × SKSharp.JointTest j D.N =>
      z.2 (fun k => w (SKSharp.moveSend (SKSharp.jointInclusion (SKSharp.JointName j) k))) :=
    (continuous_apply (fun k => w (SKSharp.moveSend
      (SKSharp.jointInclusion (SKSharp.JointName j) k)))).comp continuous_snd
  have hO : Continuous fun z : SKSharp.JointTimes j × SKSharp.JointTest j D.N =>
      SKSharp.Heat.centeredDrawOverlap D z.1.2
        (w (SKSharp.moveSend (Sum.inr false)), w (SKSharp.moveSend (Sum.inr true))) :=
    (centeredDraw_continuous D _ _).comp (continuous_snd.comp continuous_fst)
  exact hG.mul hO

public theorem ChildContinuous : SKSharp.MoveChildContinuousStatement := by
  unfold SKSharp.MoveChildContinuousStatement
  intro D j
  refine continuous_pi fun w => ?_
  exact moveChild_coord D w

end SKSharp.Move.Proofs
