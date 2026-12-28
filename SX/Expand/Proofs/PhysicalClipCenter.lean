module
public import SX.Expand.Statements.PhysicalClip

namespace SKSharp.Expand.Proofs

open MeasureTheory Set SKUpper
open SKSharp.UpperFlank
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP mfix P_prob)

public theorem PhysicalClipCenter : SKSharp.ExpPhysClipCenterStatement := by
  intro D hρ H hH q
  have := P_prob D
  have hi : Integrable (pairClipAt D H q) (physicalLaw D) :=
    intP D (mfix (pairClipAt_joint D hρ H) q) H (pairClipAt_abs_le D hH.le q)
  have hc : Integrable (fun _ : Sample D => clipMeanAt D H q) (physicalLaw D) :=
    integrable_const _
  have hdef : projectedClipAt D H q = fun z => pairClipAt D H q z - clipMeanAt D H q := rfl
  rw [hdef]
  refine ⟨hi.sub hc, ?_⟩
  rw [integral_sub hi hc, integral_const, probReal_univ, one_smul]
  exact sub_eq_zero.mpr rfl

end SKSharp.Expand.Proofs
