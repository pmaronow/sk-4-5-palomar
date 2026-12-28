module
public import SX.Move.Statements.Continuation

namespace SKSharp.Move.Proofs

open Set
open SKUpper SKSharp.Heat SKSharp.Scalar

private theorem kernelLevel_val_of_mem {u : ℝ} (hI : u ∈ Icc (0:ℝ) 1) :
    ((kernelLevel u : Level) : ℝ) = u :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hI)

private theorem symm_varianceMap_self (D : Trial) (hc : WeakClock D) (q : Level) :
    (trialClockEquiv D hc).symm (varianceMap D q) = q := by
  rw [← congrFun (trialClockEquiv_eq D hc) q, Homeomorph.symm_apply_apply]

public theorem OpenCurve : SKSharp.MoveOpenCurveStatement := by
  intro D hc t v _htv u hu
  have hI : u ∈ Icc (0:ℝ) 1 :=
    ⟨(varianceMap D t).property.1.trans hu.1.le, hu.2.le.trans (varianceMap D v).property.2⟩
  have hk : ((kernelLevel u : Level) : ℝ) = u := kernelLevel_val_of_mem hI
  have hlo : varianceMap D t < kernelLevel u :=
    Subtype.coe_lt_coe.mp (by rw [hk]; exact hu.1)
  have hhi : kernelLevel u < varianceMap D v :=
    Subtype.coe_lt_coe.mp (by rw [hk]; exact hu.2)
  have hlo' := trialClockEquiv_symm_strictMono D hc hlo
  have hhi' := trialClockEquiv_symm_strictMono D hc hhi
  rw [symm_varianceMap_self D hc t] at hlo'
  rw [symm_varianceMap_self D hc v] at hhi'
  exact ⟨hlo', hhi'⟩

end SKSharp.Move.Proofs
