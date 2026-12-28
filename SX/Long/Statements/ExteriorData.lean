module
public import SX.Long.Statements.Common
public import SX.Long.Tests.Twig
public import HeatTwoFullPrice
public import HeatTwoPanelResidual
public import UQRepeatedComb
public import UQMixedFresh
public import UQPrescribedScalar
public import UQGlobalThermal
public import UPhysicalRoot

@[expose] public section
open MeasureTheory Set Filter SKUpper
open scoped Classical Topology

namespace SKSharp.Long.Exterior
noncomputable section
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig

abbrev a : O := current false
abbrev b : O := current true
abbrev history (q : Level) : Observations X := [(q,.inl (side false),.inl (side true))]
abbrev tree (p q : Level) := historyTree a b p (history q)

structure Panel where
  i : ℕ
  j : ℕ
  ne : i ≠ j
  old : Level
  pivot : Level
  slots : List (X × Level)
  comb : CombPanel a b pivot 0 (history old) slots {i,j}
  order : tags (marks (O := O)) {i,j} = marks i ++ marks j

def Panel.base (f : Panel) := tree f.pivot f.old
def Panel.all (f : Panel) := routes 0 f.slots f.base
def Panel.clocks (f : Panel) (z : LongList) : Times :=
  Function.update (Function.update id f.old z.2) f.pivot z.1
def Panel.atPair (f : Panel) (z : LongList) : Times :=
  rootPanelAt 0 f.base (f.clocks z) id

def Panel.hit (f : Panel) (r : Route X) (u : Choice) : Prop :=
  let x : X := mark f.i u.2.2.1
  let y : X := mark f.j u.2.2.2
  let x' : X := mark f.i (!u.2.2.1)
  let y' : X := mark f.j (!u.2.2.2)
  let c : X := .inl (side u.1)
  let h : X := .inl (current u.2.1)
  let k : X := .inl (current (!u.2.1))
  r.tree.sharedLevel c x ≠ f.old ∧ r.tree.sharedLevel h x = f.old ∧
  r.tree.sharedLevel c y ≠ f.old ∧ r.tree.sharedLevel h y = f.old ∧
  r.tree.sharedLevel h x' ≠ f.pivot ∧ r.tree.sharedLevel k x' = f.pivot ∧
  r.tree.sharedLevel k y' ≠ f.pivot ∧ r.tree.sharedLevel h y' = f.pivot

def Panel.off (f : Panel) (r : Route X) := OffPair r.tree f.pivot {f.i,f.j}
def Panel.rest (f : Panel) :=
  f.all.filter fun r => decide (f.off r ∧ ¬∃ u, f.hit r u)
def strict (z : LongList) := 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1

def oldClip (d : Row) (z : LongList) := LongTwig.seed d.D d.H z.2
def response (d : Row) (f : Panel) (z : LongList) :=
  offResponse d.D d.ht.1 d.Q a b (oldClip d z) f.i f.j z.1 (tree z.1 z.2)
def route (d : Row) (f : Panel) (r : Route X) (z : LongList) :=
  pairRoute d.D d.ht.1 d.Q a b (oldClip d z) f.i f.j r (f.atPair z)
def regular (d : Row) (f : Panel) (z : LongList) :=
  (f.rest.map fun r => route d f r z).sum
def groupedAt (d : Row) (f : Panel) (u : Choice) (z : LongList) : ℝ :=
  grouped d.D d.ht.1 d.Q d.H f.i f.j u z.1 z.2
def block (d : Row) (f : Panel) (z : LongList) :=
  ∑ u : Choice, groupedAt d f u z

def Lower (l : LongList → Level) : Prop :=
  Measurable l ∧ ∀ z, strict z → z.2 < l z ∧ l z ≤ z.1
def bottom (l : LongList → Level) (z : LongList) : LongList := (l z,z.2)
def rise (l : LongList → Level) (g : LongList → ℝ) (z : LongList) := g z - g (bottom l z)
def movement (d : Row) (f : Panel) (r : Route X) (l : LongList → Level) (z : LongList) :=
  integrateSlots (freeMeasure d.D)
    (pairMovement d.D d.ht.1 d.Q a b (oldClip d z) r f.i f.j f.pivot z.1)
    r.freeSlots (f.atPair (bottom l z))
def residual (d : Row) (f : Panel) (r : Route X) (l : LongList → Level) (z : LongList) :=
  integrateSlots (freeMeasure d.D)
    (routeResidual d.D d.ht.1 d.Q a b (oldClip d z) r f.i f.j f.pivot z.1)
    r.freeSlots (f.atPair (bottom l z))

def uScale (d : Row) := d.r^(1/10:ℝ)
def cost (d : Row) :=
  d.H^2 * paddedDefect d.D + d.H^2/(d.M*d.D.s) + d.H/d.M +
    d.H/(d.M*d.v)*(d.v+d.Δ+uScale d+Real.sqrt (d.H/uScale d))

def Good (d : Row) (z : LongList) : Prop :=
  strict z ∧ z.1 ∈ hardNear d.D d.i d.K.far ∧ z.2 ∈ hardNear d.D d.i d.K.far ∧
    z.1 ∈ freeSupport d.D ∧ z.2 ∈ freeSupport d.D ∧
    |expectedSelfOverlap d.D z.1 - expectedSelfOverlap d.D z.2| ≤ d.H ∧
    (varianceMap d.D z.1 : ℝ) - varianceMap d.D z.2 ≤ d.H ∧
    cdf d.D z.1 - cdf d.D z.2 ≤ d.H ∧ (freeMeasure d.D).real (Icc z.2 z.1) ≤ d.H

structure Support (d : Row) : Prop where
  finite : IsFiniteMeasure d.π
  good : ∀ᵐ z ∂d.π, Good d z
  mass : d.π.real univ ≤ 2*d.v
  sweep : ∀ y : Level, d.π.real {z | z.2 ≤ y ∧ y ≤ z.1} ≤ d.H
  marginal : d.π.map Prod.snd ≤ d.η
  variance : Integrable (fun z => replicaVariance d.D z.2) d.π ∧
    (∫ z, replicaVariance d.D z.2 ∂d.π) ≤ paddedDefect d.D
  full : Integrable (replicaVariance d.D) (freeMeasure d.D) ∧
    (∫ q, replicaVariance d.D q ∂freeMeasure d.D) ≤ paddedDefect d.D

structure Scales (d : Row) (t : ℝ) : Prop where
  large : 10^12 ≤ t
  par : d.R^2 ≤ t ∧ d.β^8 ≤ t ∧ d.β^2*d.K.far ≤ t ∧ d.Q.alpha^2 ≤ t
  pos : 0 < d.M ∧ 0 < d.v ∧ 0 < d.H ∧ 0 < uScale d ∧ 0 ≤ d.Δ ∧ 0 ≤ paddedDefect d.D
  ratio : d.H ≤ uScale d
  away : d.v ≤ 1/(8*d.R) → 2*d.R*d.v+d.R*d.Δ+uScale d < 1
  rate : 0 ≤ cost d ∧ cost d ≤ t*d.quadScale

structure ThermalData (d : Row) (t : ℝ) : Prop where
  old : let T (z : LongList) := physicalThermalSquare d.D z.2
        Integrable T d.π ∧ (∫ z, T z ∂d.π) ≤ t/(d.M*d.v) ∧
        Integrable (fun z => Real.sqrt (T z)) d.π ∧
        (∫ z, Real.sqrt (T z) ∂d.π) ≤ t/Real.sqrt d.M
  free : let T := physicalThermalSquare d.D
         Integrable T (freeMeasure d.D) ∧ (∫ q, T q ∂freeMeasure d.D) ≤ t/(d.M*d.D.s) ∧
         Integrable (fun q => Real.sqrt (T q)) (freeMeasure d.D) ∧
         (∫ q, Real.sqrt (T q) ∂freeMeasure d.D) ≤ t/Real.sqrt d.M

def Score (d : Row) (t : ℝ) :=
  Integrable (Thermal.scoreEnergy d.D) (freeMeasure d.D) ∧
  Thermal.bandScoreEnergy d.D 0 ≤ t/d.M ∧
  Integrable (Moving.scoreRate d.D) (freeMeasure d.D) ∧
  (∫ q, Moving.scoreRate d.D q ∂freeMeasure d.D) ≤ t/d.M

def coefficient (d : Row) (f : Panel) (r : Route X) :=
  panelCoefficient d.D d.Q a b {f.i,f.j} r

structure Caps (d : Row) (t : ℝ) : Prop where
  slope : Scalar.scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 ≤ t
  rect : routePairCap d.Q 14 4 2 ≤ t
  uniform : ∀ f : Panel, ∀ r ∈ f.all, ∀ σ, |coefficient d f r σ| ≤ t
  change : ∀ f : Panel, ∀ r ∈ f.all, ∀ z, Good d z → ∀ σ : Times,
    z.2 ≤ σ f.pivot → σ f.pivot ≤ z.1 →
    StrictAt 0 (r.tree.retimeClocks σ) →
    StrictAt 0 (r.tree.retimeClocks (Function.update σ f.pivot z.1)) →
    |coefficient d f r (Function.update σ f.pivot z.1) - coefficient d f r σ| ≤ t*d.H

structure Data (d : Row) (t : ℝ) : Prop where
  support : Support d
  scale : Scales d t
  thermal : ThermalData d t
  score : Score d t
  cap : Caps d t

def SupportStatement : Prop := ∀ d, Support d
def ScalesStatement : Prop := Across Scales
def ThermalStatement : Prop := Across fun d t => Support d → Scales d t → ThermalData d t
def ScoreStatement : Prop := Across Score
def CapsStatement : Prop := Across fun d t => Scales d t → Caps d t
def DataStatement : Prop := Across Data
def DataPartsStatement : Prop :=
  SupportStatement ∧ ScalesStatement ∧ ThermalStatement ∧ ScoreStatement ∧ CapsStatement

end
end SKSharp.Long.Exterior
