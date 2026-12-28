module
public import SX.Long.Statements.ExteriorData

@[expose] public section
open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long.Exterior
noncomputable section
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig

structure Job where
  f : Panel
  r : Route X
  mem : r ∈ f.rest
  l : LongList → Level
  lower : Lower l

def Job.shift (w : Job) (d : Row) := movement d w.f w.r w.l
def Job.error (w : Job) (d : Row) := residual d w.f w.r w.l
def Job.start (w : Job) (z : LongList) (σ : Times) :=
  rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ

def Job.charge (w : Job) (d : Row) (z : LongList) (σ : Times) : ℝ :=
  ∑ k ∈ ({w.f.i,w.f.j} : Labels),
    let v := w.r.tree.sharedLevel (markLeft k) (markRight k)
    if v ∈ w.r.freeSlots then replicaVariance d.D (σ v) else replicaVariance d.D z.2

def Job.near (w : Job) (z : LongList) (σ : Times) :=
  ∃ v ∈ w.r.freeSlots, σ v ∈ Icc z.2 z.1

def Job.loss (w : Job) (d : Row) (z : LongList) : ℝ :=
  integrateSlots (freeMeasure d.D) (fun σ =>
    (d.H + if w.near z σ then 1 else 0) * w.charge d z σ) w.r.freeSlots id

def ErrorBound (d : Row) (t : ℝ) (w : Job) :=
  ∀ᵐ z ∂d.π, |w.error d z| ≤ 4*t*d.H*w.loss d z
def LossBound (d : Row) (w : Job) :=
  Paid d.π (w.loss d) (40*d.H*paddedDefect d.D)

def RouteSplitStatement : Prop :=
  ∀ (d : Row) (w : Job), Support d →
    Integrable (w.shift d) d.π ∧ Integrable (w.error d) d.π ∧
    rise w.l (route d w.f w.r) = w.error d + w.shift d

def ErrorBoundStatement : Prop :=
  ∀ d t, Data d t → ∀ w, ErrorBound d t w
def LossBoundStatement : Prop :=
  ∀ d t, Data d t → ∀ w, LossBound d w

def Framed (w : Job) (S : Spine X) {k : ℕ} (T : Fin k → Tree) :=
  Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T
def Lateral (w : Job) (r s : Level) : Prop :=
  (r = w.f.old ∨ r ∈ w.r.freeSlots) ∧ (s = w.f.old ∨ s ∈ w.r.freeSlots)

def Idle (w : Job) : Prop :=
  (¬∃ σ : Times, StrictAt (σ 0) (w.r.tree.retimeClocks σ)) ∨
  ∃ (S : Spine X) (k : ℕ) (T : Fin k → Tree), Framed w S T ∧
    ¬∃ r s, TwoUsed T markLeft markRight w.f.i w.f.j r s

def Later (w : Job) : Prop :=
  ∃ (S : Spine X) (k : ℕ) (T : Fin k → Tree), Framed w S T ∧
    ∃ r s, BothInside T w.f.i w.f.j r s

def Mixed (w : Job) : Prop :=
  ∃ (S : Spine X) (k : ℕ) (T : Fin k → Tree), Framed w S T ∧
    ∃ r s x, r ≠ s ∧
      ((OutsideOne S T w.f.i r x ∧ Inside T w.f.j s) ∨
       (OutsideOne S T w.f.j r x ∧ Inside T w.f.i s)) ∧
      (exteriorDeparture 0 S x = w.f.old ∨ exteriorDeparture 0 S x ∈ w.r.freeSlots)

def Earlier (w : Job) (condition : Level → Level → Prop) : Prop :=
  ∃ (S : Spine X) (k : ℕ) (T : Fin k → Tree), Framed w S T ∧
    ∃ r s x y, r ≠ s ∧ OutsideOne S T w.f.i r x ∧ OutsideOne S T w.f.j s y ∧
      condition (exteriorDeparture 0 S x) (exteriorDeparture 0 S y)

def Separate (w : Job) := Earlier w fun x y => x ≠ y ∧ Lateral w x y
def Repeated (w : Job) := Earlier w fun x y => x = y ∧ x ∈ w.r.freeSlots
def Prescribed (w : Job) := Earlier w fun x y => x = w.f.old ∧ y = w.f.old

def ClassesStatement : Prop :=
  ∀ w, Idle w ∨ Later w ∨ Mixed w ∨ Separate w ∨ Repeated w ∨ Prescribed w

def Prior (d : Row) :=
  ∀ z, PriorTest a b {side false,side true} (oldClip d z) ∧
    (∀ y, |oldClip d z y| ≤ 2*d.H) ∧
    (∀ y, Measurable (fun z' => oldClip d z' y))
def PriorStatement : Prop := ∀ d t, Data d t → Prior d

def Charge (d : Row) (t : ℝ) (w : Job) :=
  Paid d.π (w.shift d) (t^4*cost d)
def ClassPrice (P : Job → Prop) : Prop :=
  ∀ d t, Data d t → Prior d → ∀ w, P w → Integrable (w.shift d) d.π → Charge d t w

def IdleStatement : Prop := ClassPrice Idle
def LaterStatement : Prop := ClassPrice Later
def MixedStatement : Prop := ClassPrice Mixed
def SeparateStatement : Prop := ClassPrice Separate
def RepeatedStatement : Prop := ClassPrice Repeated

def Gain (d : Row) (t : ℝ) (w : Job) :=
  ∀ z, Good d z → ∀ σ : Times,
    let τ := Function.update (w.start z σ) w.f.pivot z.1
    StrictAt 0 (w.r.tree.retimeClocks τ) → |coefficient d w.f w.r τ| ≤ t^2*d.v

def PrescribedGainStatement : Prop :=
  ∀ d t, Data d t → ∀ w, Prescribed w → Gain d t w
def PrescribedChargeStatement : Prop :=
  ∀ d t, Data d t → Prior d → ∀ w, Prescribed w → Gain d t w →
    Integrable (w.shift d) d.π → Charge d t w

def ResidualPriceStatement : Prop :=
  ∀ d t, Data d t → ∀ w : Job, Paid d.π (w.error d) (t^2*cost d)
def MovementPriceStatement : Prop := ∀ d t, Data d t → ∀ w, Charge d t w

def MotionStatement : Prop :=
  ∀ d t, Data d t → ∀ w : Job, Paid d.π (rise w.l (route d w.f w.r)) (t^5*cost d)
def MotionPartsStatement : Prop :=
  RouteSplitStatement ∧ ErrorBoundStatement ∧ LossBoundStatement ∧ ClassesStatement ∧
  PriorStatement ∧ IdleStatement ∧ LaterStatement ∧ MixedStatement ∧ SeparateStatement ∧
  RepeatedStatement ∧ PrescribedGainStatement ∧ PrescribedChargeStatement

end
end SKSharp.Long.Exterior
