module
public import SX.Long.Statements.ExteriorData
public import UQExteriorAverage

@[expose] public section
open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long.Exterior
noncomputable section
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig

def cName (u : Choice) : X := .inl (side u.1)
def xName (f : Panel) (u : Choice) : X := mark f.i u.2.2.1
def yName (f : Panel) (u : Choice) : X := mark f.j u.2.2.2
def hName (u : Choice) : X := .inl (current u.2.1)
def kName (u : Choice) : X := .inl (current (!u.2.1))
def xMate (f : Panel) (u : Choice) : X := mark f.i (!u.2.2.1)
def yMate (f : Panel) (u : Choice) : X := mark f.j (!u.2.2.2)

def Legal (f : Panel) (u : Choice) (q : Level) (U : Tree) : Prop :=
  U.orderedForks ∧ Before q U ∧ U.size ≤ 5 ∧
    U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)

def leaf (x y : X) : Tree := .leaf (y ::ₘ x ::ₘ 0)
def Arm (p : Level) (x y : X) (V : Tree) : Prop :=
  V = leaf x y ∨ ∃ r : Level, p < r ∧ V = CompactTree.branchAt r y (.twig x)

def outerRun (d : Row) (f : Panel) (u : Choice) (q : Level) :=
  (CompactTree.twig (cName u)).run (.ofFree d.D.s (freeMeasure d.D)) q
    [xName f u, yName f u]
def innerRun (d : Row) (f : Panel) (u : Choice) (p : Level) (F : Tree → Tree → ℝ) :=
  let w := CompactWeights.ofFree d.D.s (freeMeasure d.D)
  (CompactTree.twig (hName u)).run w p [xMate f u] fun V =>
    (CompactTree.twig (kName u)).run w p [yMate f u] (F V)

def physical (d : Row) (f : Panel) (u : Choice) (z : LongList) (U V W : Tree) :=
  productMoment d.D d.ht.1 (oldClip d z) {f.i,f.j} (pack z.1 z.2 u U V W)
def collapsed (d : Row) (f : Panel) (u : Choice) (z : LongList) (U : Tree) :=
  physical d f u z U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u))
def increment (d : Row) (f : Panel) (u : Choice) (z : LongList) :=
  sameChildPhysical d.D z.2 z.1 z.2 (cName u) (xName f u) (yName f u)
    (clippedExteriorWeight d.D d.H z.2)

def connected (d : Row) (f : Panel) (u : Choice) (z : LongList) (U : Tree) :=
  innerRun d f u z.1 fun V W =>
    scalarFactor d.Q d.D.profile.val (pair a b) {f.i,f.j} (pack z.1 z.2 u U V W)
def mask (f : Panel) := siteMask a b true {f.i,f.j}
def full (d : Row) (f : Panel) (u : Choice) (z : LongList) (U : Tree) :=
  innerRun d f u z.1 fun V W =>
    Scalar.scalarSelected (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D) (mask f)
      ((pack z.1 z.2 u U V W).retimeClocks (varianceMap d.D))
def scalarArm (d : Row) (f : Panel) (q : Level) (y : ℝ) (U : Tree) :=
  Scalar.maskedScalarTree (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D)
    (varianceMap d.D q) (mask f) (U.retimeClocks (varianceMap d.D)) y

def movingFull (d : Row) (f : Panel) (u : Choice) (z : LongList) :=
  outerRun d f u z.2 fun U => full d f u z U * increment d f u z U

def PhysicalReduction (d : Row) (f : Panel) (u : Choice) (z : LongList) :=
  ∀ U, Legal f u z.2 U →
    (∀ V W, Arm z.1 (hName u) (xMate f u) V → Arm z.1 (kName u) (yMate f u) W →
      physical d f u z U V W = collapsed d f u z U) ∧
    |collapsed d f u z U| ≤ 2*d.H*replicaVariance d.D z.2

def IncReduction (d : Row) (f : Panel) (u : Choice) (z : LongList) :=
  ∀ U, Legal f u z.2 U →
    collapsed d f u z U - collapsed d f u (diag z) U = increment d f u z U ∧
    |increment d f u z U| ≤ 8*d.H*physicalThermalSquare d.D z.2

def DisconnectedBound (d : Row) (f : Panel) (u : Choice) (z : LongList) :=
  ∀ U, Legal f u z.2 U →
    |connected d f u z U - full d f u z U| ≤ 20*d.β^2*d.K.far*d.v

def FrozenBound (d : Row) (t : ℝ) (f : Panel) (u : Choice) (z : LongList) :=
  ∀ U, Legal f u z.2 U →
    |connected d f u z U - connected d f u (diag z) U| ≤ t^2*d.H

def TwigPhysicalStatement : Prop :=
  ∀ d t, Data d t → ∀ f u z, Good d z →
    PhysicalReduction d f u z ∧ PhysicalReduction d f u (diag z)
def TwigIncrementStatement : Prop :=
  ∀ d t, Data d t → ∀ f u z, Good d z → IncReduction d f u z
def TwigDisconnectedStatement : Prop :=
  ∀ d t, Data d t → ∀ f u z, Good d z → DisconnectedBound d f u z
def TwigFreezeStatement : Prop :=
  ∀ d t, Data d t → ∀ f u z, Good d z → FrozenBound d t f u z

def TwigSplit (d : Row) (t : ℝ) (f : Panel) (u : Choice) (z : LongList) : Prop :=
  |diff (groupedAt d f u) z + movingFull d f u z| ≤
    t^3*(d.H^2*replicaVariance d.D z.2 + d.H*d.v*physicalThermalSquare d.D z.2)

def TwigSplitStatement : Prop :=
  ∀ d t, Data d t → ∀ f u z, Good d z →
    PhysicalReduction d f u z → PhysicalReduction d f u (diag z) →
    IncReduction d f u z → DisconnectedBound d f u z → FrozenBound d t f u z →
    TwigSplit d t f u z

def twigCap (d : Row) (z : LongList) :=
  let T := physicalThermalSquare d.D z.2
  let E := 4320*d.H/(d.M*d.v^2*uScale d)
  let J := 8*T+2*E
  if d.v ≤ 1/(8*d.R) then
    2*d.H*(J*(2*d.v+80000*d.R^2*(d.v+uScale d+d.Δ)) + 20000*Real.sqrt E*Real.sqrt J)
  else 64*d.H*T

def FieldBound (d : Row) (f : Panel) (u : Choice) (z : LongList) :=
  ∀ y : ℝ, |outerRun d f u z.2 (fun U =>
    increment d f u z U * scalarArm d f z.2 y U)| ≤ twigCap d z

def TwigFieldStatement : Prop :=
  LongTwig.TwigScalarStatement → ∀ d t, Data d t → ∀ f u z, Good d z →
    IncReduction d f u z → FieldBound d f u z
def TwigAverageStatement : Prop :=
  ∀ d t, Data d t → ∀ f u z, Good d z → FieldBound d f u z →
    |movingFull d f u z| ≤ 4*twigCap d z

def TwigIntegralStatement : Prop :=
  ∀ d t, Data d t → Integrable (twigCap d) d.π ∧
    (∫ z, twigCap d z ∂d.π) ≤ t^4*cost d

def TwigPayStatement : Prop :=
  LongTwig.TwigTraceStatement →
  ∀ d t, Data d t → ∀ f u,
    (∀ᵐ z ∂d.π, TwigSplit d t f u z ∧ |movingFull d f u z| ≤ 4*twigCap d z) →
    Integrable (twigCap d) d.π → (∫ z, twigCap d z ∂d.π) ≤ t^4*cost d →
    Paid d.π (diff (groupedAt d f u)) (t^5*cost d)

def TwigStatement : Prop :=
  ∀ d t, Data d t → ∀ f u, Paid d.π (diff (groupedAt d f u)) (t^5*cost d)

def TraceTwigStatement : Prop := LongTwig.TwigTraceStatement
def ScalarTwigStatement : Prop := LongTwig.TwigScalarStatement

def TwigPartsStatement : Prop :=
  TraceTwigStatement ∧ ScalarTwigStatement ∧ TwigPhysicalStatement ∧
  TwigIncrementStatement ∧ TwigDisconnectedStatement ∧ TwigFreezeStatement ∧
  TwigSplitStatement ∧ TwigFieldStatement ∧ TwigAverageStatement ∧ TwigIntegralStatement ∧
  TwigPayStatement

end
end SKSharp.Long.Exterior
