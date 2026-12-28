module
public import SX.Long.Statements.TaylorCubic
public import SX.Long.Assembly.TaylorParity

@[expose] public section

namespace SKSharp.Long
open Taylor

def CubicPartsStatement : Prop :=
  ParityPartsStatement ∧ PanelsStatement ∧ AssignmentsStatement ∧ BirthsStatement ∧
    OddBranchStatement ∧ AncestorStatement ∧ CoefficientStatement ∧ PhysicalStatement ∧
    WeightStatement ∧ PointwiseStatement ∧ SlotsStatement ∧ CubicStatement

theorem binary_of_parts (ho : OddBranchStatement) (ha : AncestorStatement) :
    ∀ T I u, Binary T I u := by
  intro T I u ord names unique fresh cross o J sub hJ
  obtain ⟨he,hb⟩ := ho T I u ord names unique fresh cross o J sub hJ
  exact ha T u _ ord he hb

theorem cubic_of_parts (h : CubicPartsStatement) :
    Across fun d t => Base d → Moments d t → Cut d t →
      StrictBound d (d.term 6) (fun z => d.H*basicMass d 3 z) (t^24) := by
  obtain ⟨par,pan,ass,birth,odd,anc,coef,phy,w,pt,s,c⟩ := h
  refine across_mono (across_and across_twenty (across_and (parity_of_parts par)
    (across_and coef (across_and w (c s))))) ?_
  rintro d t ⟨ht,hp,hc,hw,hcub⟩ b m cut
  have hW := hw b m
  have hC := hc b (birth d) (binary_of_parts odd anc) (hp b)
  have hP := pt d t ht b m hC (phy d b t cut) hW
  exact hcub b m (pan d b t cut) (ass d b) hW hP

end SKSharp.Long
