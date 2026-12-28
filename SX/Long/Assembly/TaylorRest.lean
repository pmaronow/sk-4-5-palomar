module
public import SX.Long.Statements.TaylorRest
public import SX.Long.Assembly.TaylorBasic

@[expose] public section

namespace SKSharp.Long
open Taylor

def SitePartsStatement : Prop :=
  CutStatement ∧ FourthStatement ∧ SingleStatement ∧ SiteStatement

theorem site_of_parts (h : SitePartsStatement)
    (norm : NormalizeStatement) (ex : ExpandStatement) (err : JointErrorsStatement) :
    Across fun d t => Base d → Moments d t →
      SiteBound d t ∧ SingleBound d t ∧ Cut d t := by
  obtain ⟨c,f,s,e⟩ := h
  refine across_mono (across_and c (across_and (f norm)
    (across_and s (e ex.2.2.2.1 err.1)))) ?_
  rintro d t ⟨hc,hf,hs,he⟩ b m
  exact ⟨he b (hc b),hs b m (hc b) (hf b (hc b)),hc b⟩

end SKSharp.Long
