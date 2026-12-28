module
public import SX.Long.Statements.TaylorParity
public import SX.Long.Assembly.TaylorBasic

@[expose] public section

namespace SKSharp.Long
open Taylor

def ParityPartsStatement : Prop :=
  ChildStatement ∧ ChildSquareStatement ∧ OddMomentStatement ∧ OddCoefficientStatement

theorem parity_of_parts (h : ParityPartsStatement) :
    Across fun d t => Base d → OddCoefficient d (t^3) := by
  obtain ⟨c,s,m,o⟩ := h
  refine across_mono (across_and across_one (across_and c s)) ?_
  rintro d t ⟨ht,hc,hs⟩ b
  have hp := pow_nonneg (zero_le_one.trans ht) 3
  exact o d _ hp (m d b _ hp (hs b (hc b)))

end SKSharp.Long
