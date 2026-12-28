module
public import SX.Long.Statements.SpineReadout
public import ShortMixedProjectedRun
public import ShortMixedLaterAverage
public import ShortMixedConditional
public import KNamedScalarCumulantMove

@[expose] public section

open Filter MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal Topology

namespace SKSharp.Long.Spine
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.CompactShape
open Thermal UpperFlank Scalar

abbrev Mode := Bool
def clockAt (d : Row) (b : Mode) (h : ℝ) (z : LongList) : Level :=
  if b then z.1 else
    (trialClockEquiv d.D d.hc).symm (kernelLevel
      ((1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ)))

def coef (d : Row) (b : Mode) : ℝ :=
  if b then d.Q.alpha^2/4 else d.Q.alpha*d.Q.scalarRate/4

abbrev O := JointName 1
abbrev N := Name O
abbrev Tree := CompactTree N
abbrev Rte := Route N

def left : O := (none,false)
def right : O := (none,true)
def stamp (j : Fin 6) : Level :=
  ⟨((j.val : ℝ)+1)/8, by
    have h : (j.val : ℝ) < 6 := by exact_mod_cast j.isLt
    constructor
    · positivity
    · linarith⟩
def initial : Tree := jointTree (fun _ : Fin 1 => stamp 0, stamp 1)
def insertions : List (N × Level) :=
  [(mark 0 false, stamp 2),(mark 0 true, stamp 3),
   (mark 1 false, stamp 4),(mark 1 true, stamp 5)]

def live (r : Rte) : Prop :=
  ¬ r.tree.shareLeaf (mark 0 false) (mark 0 true) ∧
    clockGateProduct (hardClockGate (stamp 1)) (mixedSplitGates 0 1) r.tree = 1

def panels := (routes 0 insertions initial).filter (fun r => decide (live r))
def split (r : Rte) := r.tree.sharedLevel (mark 0 false) (mark 0 true)
def old (r : Rte) : Prop := split r = stamp 0
def outerSlots (r : Rte) := r.freeSlots.toFinset.erase (split r)
abbrev Slots (r : Rte) := ↥(outerSlots r) → Level
def auxLaw (d : Row) (r : Rte) : Measure (Slots r) :=
  Measure.pi fun _ => freeMeasure d.D

def assign (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) : Times :=
  fun x => if x = stamp 0 then z.2 else if x = stamp 1 then clockAt d b h z
    else if x = split r then y else if hx : x ∈ outerSlots r then u ⟨x,hx⟩ else x

def scalar (d : Row) (b : Mode) (r : Rte) (σ : Times) :=
  coef d b * r.factor (.ofFree d.D.s (freeMeasure d.D)) σ *
    projectedScalarFactor d.D left right 0 1 (r.tree.retimeClocks σ)

def test (d : Row) (b : Mode) : LongTest :=
  fun z x y => if b then SKUpper.clip d.H x * SKUpper.clip (2*|x|+d.B) y -
    clipMeanAt d.D d.H z.2 * y else SKUpper.clip d.H x

def kept : Finset N := {.inl (some 0,false), .inl (some 0,true),mark 0 false,mark 0 true}
def pairOnly : Finset N := {mark 0 false,mark 0 true}

def raw (d : Row) (b : Mode) (z : LongList) (T : Tree) : ℝ :=
  productMoment d.D d.ht.1 (args d.D d.H z).2 (if b then {0,1} else {0}) (Rearranged.restore id 0 T)

def predict (d : Row) (b : Mode) (z : LongList) (T : Tree) : ℝ :=
  if b then mixedProjectedMoment d.D d.ht.1 (args d.D d.H z).2 z.1 left 0 kept T
  else raw d b z T

def prefixPayoff (d : Row) (b : Mode) (z : LongList) (atOld : Prop) (T : Tree) : ℝ :=
  let D := d.D
  let A := trialCompleted D d.ht.1
  let W := fun ω =>
    let x := anchorPredictor D d.ht.1 z.2 ω
    let y := anchorPredictor D d.ht.1 z.1 ω
    let f := nativePairRead D d.ht.1 z.2
      (fun s => centeredPairClipAt D d.H z.2 s.1 s.2)
      (anisotropicNativeObservation A D.profile.val z.2 ω)
    if atOld then f * (if b then y else 1)
    else test d b z x y - (if b then 0 else clipMeanAt D d.H z.2)
  clippedAnchorNamed A D.profile.val D.s (.inl left) T pairOnly
    (fun a => markedFluctuation D 0 T (readAssignment a)) W

inductive Stage
  | actual
  | currentError
  | clipError
  | reduced
  deriving DecidableEq

def payoff (d : Row) (b : Mode) (r : Rte) (z : LongList) (T : Tree) : Stage → ℝ
  | .actual => raw d b z T
  | .currentError => raw d b z T - predict d b z T
  | .clipError => predict d b z T - prefixPayoff d b z (old r) T
  | .reduced => prefixPayoff d b z (old r) T

def integrand (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (j : Stage) (z : LongList) (y : Level) : ℝ :=
  let σ := assign d b h r u z y
  scalar d b r σ * payoff d b r z (r.tree.retimeClocks σ) j

def slice (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (j : Stage) (z : LongList) : ℝ :=
  if old r then integrand d b h r u j z z.2
  else ∫ y, integrand d b h r u j z y ∂freeMeasure d.D

def piece (d : Row) (b : Mode) (h : ℝ) (r : Rte) (j : Stage) (z : LongList) : ℝ :=
  ∫ u, slice d b h r u j z ∂auxLaw d r

def total (d : Row) (b : Mode) (h : ℝ) (j : Stage) (z : LongList) : ℝ :=
  (panels.map fun r => piece d b h r j z).sum

def unitLaw : Measure ℝ := volume.restrict (Icc 0 1)
def width (d : Row) (z : LongList) := (varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ)

def StampedStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → ∀ d, Data d →
    ∀ z, Good d z →
      d.term 4 z = total d true 0 .actual z ∧
      Integrable (fun h => total d false h .actual z) unitLaw ∧
      d.linear z = -width d z * ∫ h, total d false h .actual z ∂unitLaw

end
end SKSharp.Long.Spine

namespace SKSharp.Long.Spine
noncomputable section
open Heat Heat.Sites Heat.Placement UpperFlank

def canonical (d : Row) (b : Mode) (z : LongList) (t : Level) : ℝ :=
  let x := args d.D d.H z
  if b then
    d.Q.alpha^2/4 * combGateResponse d.D d.ht.1 d.Q left right x.2
      (jointTree (x.1.1,t)) t 0 1 false true
  else jointSecond d.D d.ht.1 d.Q x.2 left right (jointPast x.1.1) 0 1 t

def Strict (d : Row) (z : LongList) :=
  (args d.D d.H z).1 ∈ jointDomain d.D 1 (· < ·)

def Carrier (d : Row) : Prop :=
  ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ z, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D →
    z.2 < clockAt d b h z → clockAt d b h z < 1 →
    canonical d b z (clockAt d b h z) = total d b h .actual z

def place (q t : Level) : Times :=
  fun x => if x = stamp 0 then q else if x = stamp 1 then t else x

def ProductStatement : Prop :=
  ∀ d b h (z : LongList), ∀ r ∈ panels, ∀ F : Times → ℝ, Placement.Regular F →
    let σ := place z.2 (clockAt d b h z)
    let ν := freeMeasure d.D
    let G := fun u y => F (assign d b h r u z y)
    let f := fun u => if old r then G u z.2 else ∫ y, G u y ∂ν
    (∀ u, Integrable (G u) ν) ∧ Integrable f (auxLaw d r) ∧
      integrateSlots ν F r.freeSlots σ = ∫ u, f u ∂auxLaw d r

def CarrierStatement : Prop :=
  ProductStatement → NormalizeStatement → ∀ d, Data d → Carrier d

def OrdersStatement : Prop :=
  NormalizeStatement → MoveStatement → ∀ d, Data d → ∀ z, Strict d z →
    d.term 4 z = canonical d true z z.1

def TieStatement : Prop :=
  NormalizeStatement → ExpandStatement → ∀ d, Data d →
    (∀ z, Strict d z → d.term 4 z = total d true 0 .actual z) →
    ∀ z, Good d z → d.term 4 z = total d true 0 .actual z

def MotionStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → ∀ d, Data d → Carrier d →
    ∀ z, Good d z →
      Integrable (fun h => total d false h .actual z) unitLaw ∧
      d.linear z = -width d z * ∫ h, total d false h .actual z ∂unitLaw

def Regular (d : Row) : Prop :=
  (∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ r ∈ panels, ∀ j,
    (∀ u z, Integrable (integrand d b h r u j z) (freeMeasure d.D)) ∧
    (∀ z, Integrable (fun u => slice d b h r u j z) (auxLaw d r)) ∧
    (∀ u s, Integrable (slice d b h r u j) (law d s)) ∧
    ∀ s, Integrable (fun w : Slots r × LongList => slice d b h r w.1 j w.2)
      ((auxLaw d r).prod (law d s))) ∧
  Integrable (fun w : ℝ × LongList => total d false w.1 .actual w.2) (unitLaw.prod d.π)

def RegularStatement : Prop := ∀ d, Data d → Regular d

def deletedSum (d : Row) (b : Mode) (z : LongList) (t : Level) : ℝ :=
  let F := fun r σ => scalar d b r σ * prefixPayoff d b z True (r.tree.retimeClocks σ)
  (panels.map fun r => if old r then
    integrateSlots (freeMeasure d.D) (F r) r.freeSlots (place z.2 t) else 0).sum

def StrictDeletionStatement : Prop :=
  NormalizeStatement → ∀ d, Data d → ∀ b z, Good d z →
    ∀ t : Level, z.2 < t → t < 1 → deletedSum d b z t = 0

def DeletionStatement : Prop :=
  ProductStatement → StrictDeletionStatement → NormalizeStatement → ∀ d, Data d → Regular d →
    ∀ b h, h ∈ Icc (0:ℝ) 1 → ∀ z, Good d z →
      (panels.map fun r => if old r then piece d b h r .reduced z else 0).sum = 0

end
end SKSharp.Long.Spine
