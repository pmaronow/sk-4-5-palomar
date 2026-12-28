module
public import SX.Normalize.Statements.Physical
public import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main

namespace SKSharp.Normalize.Proofs

open MeasureTheory Set SKUpper
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

private theorem selfOverlap_abs_le_one (D : Trial) (p : Level) :
    ∀ z : Sample D, |selfOverlap D p z| ≤ 1 := by
  intro z
  obtain ⟨h0, h1⟩ := S_bounds D p z
  rw [abs_le]
  constructor <;> linarith

public theorem PhysicalMean : SKSharp.NormPhysicalMeanStatement := by
  unfold SKSharp.NormPhysicalMeanStatement
  intro D p
  have hE : ∫ z, selfOverlap D p z ∂physicalLaw D = expectedSelfOverlap D p :=
    E_eq D p
  have hI : Integrable (selfOverlap D p) (physicalLaw D) :=
    intP D (mSq D p) 1 (selfOverlap_abs_le_one D p)
  refine ⟨hI, ?_, hE⟩
  rw [hE]
  unfold SKSharp.realMean
  rw [projIcc_val]
  rfl

end SKSharp.Normalize.Proofs
