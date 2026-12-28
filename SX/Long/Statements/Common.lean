module
public import SX.Final.Interface

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.Long
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Cavity UpperFlank

def pool : Labels := Finset.range 4
abbrev Chart (D : Trial) := JointTimes 1 × JointTest 1 D.N → Fin 8 → ℝ

def args (D : Trial) (H : ℝ) (z : LongList) : JointTimes 1 × JointTest 1 D.N :=
  ((fun _ => z.2, z.1), fun w => centeredPairClipAt D H z.2 (w (some 0,false)) (w (some 0,true)))

def diag (z : LongList) : LongList := (z.2,z.2)
def diff (f : LongList → ℝ) (z : LongList) : ℝ := f (diag z) - f z

structure Row where
  β : ℝ
  hβ : 1 < β
  K : Constants β
  R : ℝ
  hR : 1 ≤ R
  D : Trial
  hDB : D.β = β
  i : ℕ
  η : Measure Level
  π : Measure LongList
  geo : LongGeometry K D hDB i R η π
  Δ : ℝ
  moment : MomentComparison D R Δ
  floorBound : Δ^2/D.s ≤ R*logSize D.N^R
  widthBound : Δ ≤ R*logSize D.N^R*(clockMass D.N D.β D.ρ)^(-(2/15:ℝ))
  m : ℕ
  hm : 0 < m
  size : D.N = m+1
  ht : D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock D
  T : Chart D
  cont : ContinuousOn T (jointDomain D 1 (· ≤ ·) ×ˢ univ)
  strict : ∀ x ∈ jointDomain D 1 (· < ·), ∀ G,
    T (x,G) = jointTerms D ht.1 (CompactRow.ofTrial D hm ht hc) pool 3 x G

namespace Row
variable (d : Row)
def Q := CompactRow.ofTrial d.D d.hm d.ht d.hc
def r := radius d.D.N
def A := d.D.ρ/hardStart d.D.N
def H := rankWidth d.r d.A
def B := nativeNearHeight d.D
def v := bandValue d.D.s d.i
def M := clockMass d.D.N d.D.β d.D.ρ
def L := logSize d.D.N
def term (j : Fin 8) (z : LongList) := d.T (args d.D d.H z) j
def rem (z : LongList) :=
  let a := args d.D d.H z
  jointExpect d.D d.ht.1 (jointTree a.1) (timesOverlap a.2 (none,false) (none,true)) -
    ∑ i, d.term i z
def corr (z : LongList) :=
  (multiplierGap d.D z.1 - oneSpinGap d.D z.1) * clippedCovarianceAt d.D d.H z.1 z.2
def linear := diff (d.term 1)
def quadratic := diff (d.term 3)
def mixed := diff (d.term 4)
def both := diff (d.term 5)
def tail := diff (fun z => d.term 6 z + d.term 7 z + d.rem z)
def remaining (z : LongList) := d.mixed z + d.both z + d.tail z + diff d.corr z
def linScale := d.H/d.M
def quadScale := pressureBudget d.D.N*d.A^(-(3/100:ℝ))
def restScale := pressureBudget d.D.N*d.A^(-(1/100:ℝ)) +
  d.B*d.H*integratedVariance d.D d.η + d.H/d.M
end Row

def Paid (μ : Measure LongList) (f : LongList → ℝ) (b : ℝ) : Prop :=
  Integrable f μ ∧ (∫ z, |f z| ∂μ) ≤ b

def Across (P : Row → ℝ → Prop) : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (K : Constants β) (R : ℝ), 1 ≤ R →
    ∃ C k : ℝ, 1 ≤ C ∧ 0 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
    ∀ d : Row, d.β = β → HEq d.K K → d.R = R → d.D.N = n →
    ∀ t : ℝ, C*logSize n^k ≤ t → P d t

def Inputs (P : Prop) : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    LongProjectionStatement → LongFreshStatement → P

def ReadoutStatement : Prop := Inputs (Across fun d t =>
  let F := shortCovarianceDifference d.D d.H (multiplierGap d.D)
  Integrable F d.π ∧ (∀ᵐ z ∂d.π, F z = d.linear z + d.quadratic z + d.remaining z) ∧
    Paid d.π (diff d.corr) (t*d.restScale))
def MovingStatement : Prop := Inputs (Across fun d t => Paid d.π d.linear (t*d.linScale))
def ExteriorStatement : Prop := Inputs (Across fun d t => Paid d.π d.quadratic (t*d.quadScale))
def MixedStatement : Prop := Inputs (Across fun d t => Paid d.π d.mixed (t*d.restScale))
def BothStatement : Prop := Inputs (Across fun d t => Paid d.π d.both (t*d.restScale))
def TaylorStatement : Prop := Inputs (Across fun d t => Paid d.π d.tail (t*d.restScale))

end
end SKSharp.Long
