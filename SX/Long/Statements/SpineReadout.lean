module
public import SX.Long.Statements.Common

@[expose] public section

open Filter MeasureTheory Set QuantitativePaper SKUpper
open scoped Classical ENNReal

namespace SKSharp.Long.Spine
noncomputable section
open Heat Heat.Sites UpperFlank

def law (d : Row) (side : Bool) := if side then d.π.map diag else d.π

def Good (d : Row) (z : LongList) : Prop :=
  (args d.D d.H z).1 ∈ jointDomain d.D 1 (· ≤ ·) ∧
  z.2 ≤ z.1 ∧ (varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ) ≤ d.H ∧
  ∀ p ∈ ({z.1,z.2} : Set Level), p ∈ hardNear d.D d.i d.K.far ∧
    |imageMultiplier d.D (varianceMap d.D p)-1| ≤ d.D.ρ/4

structure Data (d : Row) : Prop where
  pos : 0 < d.H ∧ d.H ≤ d.B ∧ d.H ≤ 1 ∧ 0 < d.M ∧ 0 < d.v ∧ d.v ≤ 1
  rest : d.H/d.M ≤ d.restScale
  bounds : ∀ s, IsFiniteMeasure (law d s) ∧ (law d s).real univ ≤ 1 ∧
    (law d s).real univ ≤ 2*d.v ∧
    (law d s).map Prod.fst ≤ (2:ℝ≥0∞) • d.η ∧ (law d s).map Prod.snd ≤ d.η ∧
    ∀ᵐ z ∂law d s, Good d z

def LawStatement : Prop := NormalizeStatement → ∀ d : Row, Data d

def Y (d : Row) (z : LongList) :=
  let a := args d.D d.H z
  jointExpect d.D d.ht.1 (jointTree a.1) a.2

def X (d : Row) (z : LongList) :=
  let a := args d.D d.H z
  jointExpect d.D d.ht.1 (jointTree a.1) (timesOverlap a.2 (none,false) (none,true))

def NamedStatement : Prop :=
  ExpandStatement → JointErrorsStatement → ∀ d : Row, Data d → ∀ z, Good d z →
    Y d z = 0 ∧ X d z = clippedCovarianceAt d.D d.H z.1 z.2

def TraceStatement : Prop :=
  NormalizeStatement → ExpandStatement → ∀ d : Row, Data d → ∀ z, Good d z →
    d.term 0 z = imageGamma d.D (varianceMap d.D z.1) * Y d z ∧
    d.term 2 z = blend d.D * imageMultiplier d.D (varianceMap d.D z.1) *
      (X d z - expectedSelfOverlap d.D z.1 * Y d z)

def CorrectionStatement : Prop :=
  NormalizeStatement → ∀ d : Row, Data d →
    Integrable (shortCovarianceDifference d.D d.H (multiplierGap d.D)) d.π ∧
    Paid d.π (diff d.corr) (8*d.β^2*d.restScale)

end
end SKSharp.Long.Spine

namespace SKSharp.Long
open Spine

def SpineReadoutLeavesStatement : Prop :=
  LawStatement ∧ NamedStatement ∧ TraceStatement ∧ CorrectionStatement

end SKSharp.Long
