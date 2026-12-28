module
public import SX.EarlyShort.InterfaceProposed

@[expose] public section

open SKUpper
namespace SKSharp
noncomputable section
open UpperFlank

theorem esTransferOfReceiver {P : Prop}
    (prices : NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement → P)
    (receive : P → ShortGeometryStatement → ESSummableStatement) :
    EarlyShortProposedTransferStatement :=
  fun n x v e => receive (prices n x v e)

theorem esEarlyOfSummable (long : EarlyLongStatement) (short : ESSummableStatement) :
    EarlyStatement := by
  intro β hβ far hf
  have hfar := zero_lt_one.trans_le hf
  let K : Constants β := ⟨β/4,1,1,far,1,1,1,1,1,1,1,⟨by positivity,le_rfl⟩,by simp [hfar]⟩
  exact early_high_near_of_response_rows hβ K (long β hβ K) (short hβ K)

theorem esExactOfSummable (lower : LowerCavityStatement) (long : EarlyLongStatement)
    (short : ESSummableStatement) (mid : MidStatement) : ExactOrderStatement :=
  fun β hβ => exactOrder_of_joint β hβ (lower β hβ) (esEarlyOfSummable long short β hβ) (mid β hβ)

theorem esExactOfProposedTransfers
    (n : NormalizeStatement) (x : ExpandTransferStatement) (v : MoveTransferStatement)
    (e : ErrorsTransferStatement) (l : LowerTransferStatement) (g : LongTransferStatement)
    (s : EarlyShortProposedTransferStatement) (el : EarlyLongTransferStatement)
    (geo : ShortGeometryStatement) (mid : MidPreparationStatement) : ExactOrderStatement := by
  specialize x n
  specialize v n x
  specialize e n x v
  have inputs := g n x v e
  have long := long_of_prices inputs.2
  exact esExactOfSummable (lowerCavity_of_splitRows (l n x v e))
    (earlyLong_of_rows long (el n x v e inputs.1)) (s n x v e geo) (mid_of_geometry long mid)

end
end SKSharp
