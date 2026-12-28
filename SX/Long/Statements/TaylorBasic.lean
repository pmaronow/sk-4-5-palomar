module
public import SX.Long.Statements.Common
public import ULongLocalPrice
public import USecondRangePrices

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical ENNReal Topology

namespace SKSharp.Long.Taylor
noncomputable section
open UpperFlank

abbrev Law (d : Row) := freeMeasure d.D
abbrev m (d : Row) (k : ℕ) (x : Level) := momentPower d.D x .overlap k
abbrev therm (d : Row) := physicalThermalSquare d.D
def variance (d : Row) (x : Level) := ∫ w, (centeredSelf d.D x w)^2 ∂physicalLaw d.D
def curv (d : Row) (p : Level) := rightCurvature d.D (varianceMap d.D p)
def gain (d : Row) (p : Level) := cdf d.D p + (varianceMap d.D p : ℝ)

def At (d : Row) (x : Level) := x ∈ Ioo (0:Level) 1 ∩ freeSupport d.D
def Near (d : Row) (p : Level) :=
  At d p ∧ p ∈ hardNear d.D d.i d.K.far ∧ |curv d p| ≤ 2*d.B
def Weak (d : Row) (z : LongList) := z.2 ≤ z.1 ∧ Near d z.1 ∧ Near d z.2

def Strict (d : Row) (z : LongList) := z.2 < z.1 ∧ At d z.1 ∧ At d z.2 ∧
  d.v/2 < cdf d.D z.1 ∧ d.v/2 < cdf d.D z.2

structure Base (d : Row) : Prop where
  signs : 0 < d.M ∧ 0 < d.v ∧ d.v ≤ 1 ∧ 0 < d.H ∧ 0 ≤ d.B ∧ 0 ≤ d.Δ
  noAtoms : ∀ x, Law d {x} = 0
  finite : IsFiniteMeasure d.π
  size : d.π.real univ ≤ 2*d.v
  earlier : d.π.map Prod.snd ≤ d.η
  later : d.π.map Prod.fst ≤ (2:ℝ≥0∞) • d.η
  near : ∀ᵐ p ∂d.η, Near d p
  pair : ∀ᵐ z ∂d.π, Weak d z ∧ Weak d (diag z)
  varianceInt : Integrable (variance d) d.η

def basicMass (d : Row) (k : ℕ) (z : LongList) := 1/d.M + m d k z.1 + m d k z.2
def doubleCost (d : Row) (z : LongList) :=
  d.H * (|curv d z.1| * variance d z.1 + gain d z.1 * therm d z.1)
def tailCost (d : Row) (z : LongList) :=
  d.H * (basicMass d 3 z + basicMass d 4 z) + 1/(d.D.N:ℝ)
def tailValue (d : Row) (z : LongList) := d.term 6 z + d.term 7 z + d.rem z

def StrictBound (d : Row) (f g : LongList → ℝ) (t : ℝ) : Prop :=
  ∀ z, Strict d z → |f z| ≤ t * g z

structure Regular (d : Row) : Prop where
  mean : ContinuousOn (clipMeanAt d.D d.H) (Set.ofPred (At d))
  curve : ContinuousOn (curv d) (Set.ofPred (At d))
  thermal : ContinuousOn (therm d) (Set.ofPred (At d))
  self : ContinuousOn (variance d) (Set.ofPred (At d))
  power : ∀ k : ℕ, ContinuousOn (m d k) (Set.ofPred (At d))

structure Trace (d : Row) (f g : LongList → ℝ) : Prop where
  left : AEStronglyMeasurable (fun z => f (diag z)) d.π
  right : AEStronglyMeasurable f d.π
  limits : ∀ z, Weak d z → ∃ y : ℕ → LongList,
    (∀ n, Strict d (y n)) ∧
    Tendsto (fun n => f (y n)) atTop (𝓝 (f z)) ∧
    Tendsto (fun n => g (y n)) atTop (𝓝 (g z))

structure Moments (d : Row) (t : ℝ) : Prop where
  variance : 0 ≤ integratedVariance d.D d.η
  thermal : Integrable (therm d) d.η ∧ (∫ p, therm d p ∂d.η) ≤ t/(d.M*d.v)
  bound : ∀ k : ℕ, Measurable (m d k) ∧ ∀ p, 0 ≤ m d k p ∧ m d k p ≤ 2^k
  cube : ∀ i : ℕ, (∫ x in cdfBand d.D i, m d 3 x ∂Law d) ≤
    t*(1+d.Δ/bandValue d.D.s i)/d.M
  upper : ∀ w : ℝ, 0 < w →
    (∫ x in {u : Level | w ≤ cdf d.D u}, m d 3 x ∂Law d) ≤ t*(1+d.Δ/w)/d.M
  fourth : Integrable (m d 4) (Law d) ∧ (∫ p, m d 4 p ∂Law d) ≤ t/d.M

structure Envelope (d : Row) (g : LongList → ℝ) (t : ℝ) : Prop where
  left : Integrable (fun z => g (diag z)) d.π
  right : Integrable g d.π
  price : (∫ z, g (diag z) + g z ∂d.π) ≤ t * d.restScale

def BaseStatement : Prop := ∀ d : Row, Base d
def RegularStatement : Prop := ExpandStatement → ∀ d : Row, Base d → Regular d
def TraceStatement : Prop :=
  ExpandStatement → ∀ d : Row, Base d → Regular d →
    Trace d (d.term 5) (doubleCost d) ∧ Trace d (tailValue d) (tailCost d)
def MomentsStatement : Prop :=
  Across fun d t => Base d → Moments d t

def DoubleStrictStatement : Prop :=
  SeedParityStatement → Across fun d t => Base d → StrictBound d (d.term 5) (doubleCost d) t

def DoubleEnvelopeStatement : Prop :=
  Across fun d t => Base d → Regular d → Moments d t → Envelope d (doubleCost d) (t^2)

def ScaleStatement : Prop :=
  Across fun d t => Base d →
    d.H * ((1+d.Δ/d.v)/d.M) + 1/(d.D.N:ℝ) ≤ t * (pressureBudget d.D.N*d.A^(-(1/100:ℝ)))

def TailEnvelopeStatement : Prop :=
  ∀ d : Row, ∀ t : ℝ, 20 ≤ t → Base d → Moments d t →
    d.H * ((1+d.Δ/d.v)/d.M) + 1/(d.D.N:ℝ) ≤ t * (pressureBudget d.D.N*d.A^(-(1/100:ℝ))) →
    Envelope d (tailCost d) (t^3)

end
end SKSharp.Long.Taylor
