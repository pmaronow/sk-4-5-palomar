module
public import SX.Lower.Statements.Inputs

@[expose] public section
open Filter Set MeasureTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites LowerFork

def AdmissionStatement : Prop :=
  ∀ P : Parameters, ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    let r := radius n
    let L := r*b^4
    1 ≤ b ∧ 2 ≤ n ∧ ∀ D : Trial, D.N = n → D.β = P.β → D.ρ = r^2 →
      D.s = (r^4/b^10)/P.β → ∀ v : Fin (countTiles P.J L) → Bool,
      Formula D.profile (P.J.spreadCDF D.s (r/b^3)) (tileLeft P.J L) L (1/b^11) v →
      defect D ≤ P.A*(r/b^3)^2 →
      D.ρ ∈ Ioo (0:ℝ) 1 ∧ WeakClock D ∧ VarianceClockMassTransport D

def Large (p : ∀ {P : Parameters}, Sample P → ℕ → Prop) : Prop :=
  ∀ P : Parameters, ∃ C : ℕ, ∀ K ≥ C, Along P (fun X => p X K)

def DesignStatement : Prop :=
  ∀ P : Parameters, Along P fun X =>
    Tiling P.J X.t X.L ∧ IsFiniteMeasure X.χ ∧ X.χ.real univ ≤ 1 ∧
    Sides.Fits X.r X.d P.η ∧ Real.sqrt (3*X.r) ≤ P.η ∧
    ∃ B M, Design X.D P.J X.t B M X.L (1/X.b^11) (X.r/X.b^3)

def SupportStatement : Prop :=
  DesignStatement → ∀ P : Parameters, Along P fun X =>
    ∀ x ∈ X.region, ∀ z ∈ Icc x (x+2*shift X.r X.d),
      z ∈ Ioo P.J.a P.J.c ∧ Path.level z ∈ freeSupport X.D ∧
        clock X.D X.D.profile z ∈ Ioo P.J.a P.J.c

def LocalStatement : Prop :=
  DesignStatement → Large fun X C =>
    ∀ j ≤ X.d, ∀ u w, Sides.Stage X.r j u w → ∀ x ∈ X.region,
    ∀ k : ℕ, 2 ≤ k → Path.replicaMoment X.D (translatedMark u x) w k ≤
      ((2:ℝ)^C * (k:ℝ)^7)^k

def StabilityStatement : Prop :=
  Large fun {P} X C =>
    (∃ v, 0 < v ∧ TrialScalarControl X.D P.J (X.r/X.b^3) X.r (2^C) v) ∧
    ∀ a b : ℝ, P.J.a ≤ a → a ≤ b → b ≤ P.J.c →
      cdf X.D b - cdf X.D a ≤ 2^C*(b-a)

def OrderStatement : Prop :=
  GeometryStatement → ∀ P : Parameters, Along P fun X =>
    (∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
      X.times s e x ∈ jointDomain X.D s.length (· < ·)) ∧
    (∀ s : History.Word, depth s ≤ X.d →
      (∀ i, Sides.Stage X.r (depth s) (X.offsets s i) (X.widths s i)) ∧
      (∀ e, Sides.Stage X.r (depth s) (X.offset s e) (X.width s))) ∧
    (∀ s : History.Word, depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false)

def CastStatement : Prop :=
  ∀ (P : Parameters) (X : Sample P),
    (∀ s x, IgnoresMovingPair (D := X.D) (X.test s x) (none,false) (none,true)) ∧
    (∀ s x, Casts X.D (show X.D.N = X.n - 1 + 1 by rw [X.hN]; have := X.hn; omega)
      (X.atSize (X.n - 1 + 1) s x) (X.test s x) ∧ Invariant (X.atSize (X.n - 1 + 1) s x)) ∧
    ∀ s, ∃ M : ℝ, ∀ x w, |X.test s x w| ≤ M

def CenteringStatement : Prop :=
  Shared → GeometryStatement → OrderStatement → CastStatement →
  ∀ P, Along P fun X => ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
    X.Y s e x = if s = [] then 1 else 0

def ContinuityStatement : Prop :=
  Shared → GeometryStatement → OrderStatement → CastStatement →
  ∀ P, Along P fun X =>
    (∀ s : History.Word, depth s ≤ X.d → ∀ w, ContinuousOn (fun x => X.test s x w) X.region) ∧
    ∀ s : History.Word, depth s ≤ X.d → ∀ i e, Integrable (X.slot s i e) X.χ

def RestrictStatement : Prop :=
  Shared → GeometryStatement → ChartsStatement → ∀ P, Along P fun X =>
    ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
    let T := jointTree (X.times s e x)
    (∀ i (k : ℕ), jointExpect X.D X.ht.1 T (fun w => |X.charge s i x w|^k) =
      Path.replicaMoment X.D (X.past s x i) (X.widths s i) k) ∧
    ∀ a t : History.Word, ∀ h : s = a ++ t, ∀ k : ℕ,
      jointExpect X.D X.ht.1 T (fun w =>
        |X.test t x (fun o => w (o.1.map (Fin.castLE (by rw [h, List.length_append]; omega : t.length ≤ s.length)),o.2))|^k) =
      jointExpect X.D X.ht.1 (jointTree (X.times t false x)) (fun w => |X.test t x w|^k)

def HolderStatement : Prop :=
  Shared → GeometryStatement → ChartsStatement → RestrictStatement →
  Large fun X C => ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
    ∀ k : ℕ, 1 ≤ k → k ≤ 64 →
    jointExpect X.D X.ht.1 (jointTree (X.times s e x)) (fun w => |X.test s x w|^k) ≤
      Sides.price (depth s) C

def EnvelopeStatement : Prop :=
  Shared → GeometryStatement → ChartsStatement → RestrictStatement → HolderStatement →
  Large fun X C => ∀ s : History.Word, depth s ≤ X.d → ∀ x ∈ X.region, ∀ w,
    |X.test s x w| ≤ Sides.price (depth s) C * ∏ i, (1+|X.charge s i x w|)

variable {P : Parameters}
namespace Sample
variable (X : Sample P)

def sidePower (s : History.Word) (e : Bool) (k : ℕ) (x : ℝ) :=
  jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z|^k)

def thermalForm (a : Bool) (p : Level) (ω : Path.Point X.D) : ℝ :=
  if a then Path.covarianceForm X.D p (Path.x X.D p ω) ω else Energy.V X.D p ω

def oneCharge (a : Bool) (j : ℕ) (u v W x : ℝ) :=
  ∫ ω, pairProjection X.D (translatedMark u x) (translatedMark v x) W (4*(j+1)) ω *
    X.thermalForm a (translatedMark u x) ω ∂Path.law X.D

def unary (a : Bool) (u x : ℝ) :=
  ∫ ω, X.thermalForm a (translatedMark u x) ω ∂Path.law X.D

end Sample

def PairThermalStatement : Prop :=
  GeometryStatement → Uniform fun X C =>
    ∀ j ≤ X.d, ∀ u w, Sides.Stage X.r j u w → ∀ a,
    Moving.Majorant X.χ (X.unary a u) (Sides.price j C * X.r^3) ∧
    ∀ v W, Sides.Stage X.r j v W →
      Moving.Majorant X.χ (X.oneCharge a j u v W) (Sides.price j C * X.r^3)

def TraceProjectionStatement : Prop :=
  Shared → GeometryStatement → ChartsStatement → ∀ P, Along P fun X =>
    ∀ s : History.Word, depth s ≤ X.d → ∀ e, ∀ j ≤ X.d, ∀ u w, Sides.Stage X.r j u w →
    depth s ≤ j → ∀ a i, ∀ x ∈ X.region,
      (∫ ω, jointSideAverage X.D (X.times s e x)
        (fun z => |X.charge s i x z|^(4*(j+1))) ω *
        X.thermalForm a (translatedMark u x) ω ∂Path.law X.D) =
        X.oneCharge a j u (X.offsets s i) (X.widths s i) x

def CombineThermalStatement : Prop :=
  Shared → GeometryStatement → ChartsStatement → MomentsStatement →
    PairThermalStatement → TraceProjectionStatement → ThermalStatement

def InputsStatement : Prop := Shared → Inputs

end
end SKSharp.Low
