module
public import SX.EarlyLong.Statements.MixedCharts
public import SX.EarlyLong.Statements.Variation

@[expose] public section
open Filter MeasureTheory Set SKUpper
open scoped Classical
namespace SKSharp.EL
noncomputable section
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity

inductive Cut
  | pivot
  | fresh
  | fixed (u : Option Level)

namespace Cut
def time (w : Cut) (p z : Level) : Option Level :=
  match w with
  | .pivot => some p
  | .fresh => some z
  | .fixed u => u

def external : Cut → Option Level
  | .fixed u => u
  | _ => none

def residual (s : Site) (w : Cut) (p : Level) : Path.Point s.D → ℝ :=
  match w with
  | .pivot => fun _ => 0
  | .fresh => Thermal.longitudinalResidual s.D p
  | .fixed u => project s u (Thermal.longitudinalResidual s.D p)

def second (s : Site) (w : Cut) (p z : Level) : ℝ :=
  match w with
  | .fresh => 0
  | _ => pathPair s w.external true p z

def main (s : Site) (w : Cut) (p z : Level) : ℝ :=
  pathPair s w.external false p z + second s w p z

def cross (s : Site) (w : Cut) (p z : Level) : ℝ :=
  ∫ ω, residual s w p ω * centeredSelf s.D z ω ∂Path.law s.D

def difference (s : Site) (w : Cut) (p z : Level) : ℝ :=
  armProduct s (w.time p z) p z - (main s w p z + cross s w p z)
end Cut

def thermRoot (s : Site) (p : Level) := Real.sqrt (physicalThermalSquare s.D p)

def ResidualIdentity (s : Site) (w : Cut) (p : Level) : Prop :=
    ∀ z : Level, Cut.difference s w p z =
      match w with
      | .fixed _ => ∫ ω, Cut.residual s w p ω * Thermal.longitudinalResidual s.D z ω ∂Path.law s.D
      | _ => 0
def MixedSplitStatement : Prop :=
  ∀ (s : Site) (w : Cut) (p : Level),
    Integrable (fun ω => (Cut.residual s w p ω)^2) (Path.law s.D) ∧
    (∫ ω, (Cut.residual s w p ω)^2 ∂Path.law s.D) ≤ physicalThermalSquare s.D p ∧
    ResidualIdentity s w p

def MixedResidualStatement : Prop :=
  ∀ (s : Site) (w : Cut) (p : Level),
    Integrable (fun ω => (Cut.residual s w p ω)^2) (Path.law s.D) →
    (∫ ω, (Cut.residual s w p ω)^2 ∂Path.law s.D) ≤ physicalThermalSquare s.D p →
    ∀ z, |∫ ω, Cut.residual s w p ω * Thermal.longitudinalResidual s.D z ω ∂Path.law s.D| ≤
      thermRoot s p * thermRoot s z

def MixedSliceStatement : Prop :=
  ∀ (s : Site) (w : Cut) (p : Level) (a : Level → ℝ), weightBV a 1 →
    ResidualIdentity s w p →
    let ν := freeMeasure s.D
    Integrable (fun z => a z * pathPair s w.external false p z) ν ∧
    Integrable (fun z => a z * Cut.second s w p z) ν ∧
    Integrable (fun z => a z * Cut.cross s w p z) ν ∧
    Integrable (fun z => a z * Cut.difference s w p z) ν ∧
    (∫ z, a z * Cut.cross s w p z ∂ν) =
      ∫ ω, Cut.residual s w p ω * prefixIntegral s a ω ∂Path.law s.D

def MixedCrossStatement : Prop :=
  ∀ (s : Site) (w : Cut) (p : Level) (a : Level → ℝ) (d : ℝ), 0 ≤ d → weightBV a 1 →
    Integrable (fun ω => (Cut.residual s w p ω)^2) (Path.law s.D) →
    (∫ ω, (Cut.residual s w p ω)^2 ∂Path.law s.D) ≤ physicalThermalSquare s.D p →
    Integrable (fun ω => (prefixIntegral s a ω)^2) (Path.law s.D) →
    (∫ ω, (prefixIntegral s a ω)^2 ∂Path.law s.D) ≤ d^2 →
    |∫ ω, Cut.residual s w p ω * prefixIntegral s a ω ∂Path.law s.D| ≤ d * thermRoot s p

def mixedInner (s : Site) (w : Cut) (a : Level → Level → ℝ) (p : Level) :=
  ∫ z, a p z * armProduct s (w.time p z) p z ∂freeMeasure s.D

def mixedMain (s : Site) (w : Cut) (a : Level → Level → ℝ) (p : Level) :=
  pathTerm s w.external false a p +
    match w with
    | .fresh => 0
    | _ => pathTerm s w.external true a p

def MixedLocalStatement : Prop :=
  ∀ (s : Site) (w : Cut) (p : Level) (a : Level → Level → ℝ) (d : ℝ), 0 ≤ d →
    weightBV (a p) 1 → Paid (freeMeasure s.D) (thermRoot s) d →
    Integrable (fun ω => (prefixIntegral s (a p) ω)^2) (Path.law s.D) →
    (∫ ω, (prefixIntegral s (a p) ω)^2 ∂Path.law s.D) ≤ d^2 →
    |mixedInner s w a p - mixedMain s w a p| ≤ 2*d*thermRoot s p

def mixedCost (s : Site) (d c : ℝ) : ℝ := (8*c+2*d^2)/s.M

def MixedIntegrateStatement : Prop :=
  ∀ {β R far : ℝ} (x : Band β R far) (d c : ℝ), 0 ≤ d → 0 ≤ c →
    ∀ (f g : Level → ℝ), AEStronglyMeasurable f x.η →
    Paid (freeMeasure x.s.D) (thermRoot x.s) (d/Real.sqrt x.s.M) →
    Paid x.η g (8*c/x.s.M) →
    (∀ p, |f p - g p| ≤ 2*(d/Real.sqrt x.s.M)*thermRoot x.s p) →
    Paid x.η f (mixedCost x.s d c)

def MixedKernelStatement : Prop :=
  ∀ {β R far : ℝ} (x : Band β R far) (d c : ℝ), 0 ≤ d → 0 ≤ c →
    PathControl x d → FreshAt x.s.D x.i c →
    ∀ (w : Cut) (a : Level → Level → ℝ), Measurable (Function.uncurry a) →
    (∀ p, weightBV (a p) 1) → AEStronglyMeasurable (mixedInner x.s w a) x.η →
    Paid x.η (mixedInner x.s w a) (mixedCost x.s d c)

def MixedGates (s : Site) (i j : ℕ) : Prop :=
  ∀ b : Bool, ∃ rows : List MixRoute, rows.length ≤ 22^4 ∧
    ∀ p : Level, physicalInterior.indicator
      (fun q => combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
        (jointTree (emptyTimes q)) q i j b (!b)) p =
          (rows.map fun r => r.value s p).sum

def MixedGateStatement : Prop := ∀ (s : Site) (i j : ℕ), i ≠ j → MixedGates s i j

def MixedRows (s : Site) : Prop :=
  ∃ rows : List MixRoute, rows.length ≤ 12 * 22^4 ∧
    ∀ p : Level, physicalInterior.indicator (s.term 4) p =
      (incidentVariance s.D ^ 2 / 8) * ((6:ℝ)⁻¹ * (rows.map fun r => r.value s p).sum)

def MixedPoolStatement : Prop :=
  ∀ s : Site, (∀ i j : ℕ, i ≠ j → MixedGates s i j) → MixedRows s

def MixedRowsStatement : Prop := ∀ s : Site, MixedRows s

def MixedSlotsStatement : Prop := ∀ r : MixRoute, r.Valid

def MixedRegularStatement : Prop :=
  ∀ (s : Site) (r : MixRoute), r.Valid →
    Measurable (Function.uncurry (r.panel s)) ∧
    (∃ b : ℝ, 0 ≤ b ∧ ∀ p σ, ‖r.panel s p σ‖ ≤ b) ∧
    ∀ σ : Times, Measurable (Function.uncurry (r.slice s σ))

namespace MixRoute
variable (r : MixRoute)
def fiber (σ : Times) (p : Level) : Set Level :=
  {z | r.cell (Function.update σ r.birth z) p}
def factor (s : Site) (σ : Times) (p z : Level) : ℝ :=
  r.path.multiplier (.ofFree s.D.s (freeMeasure s.D)) (r.assign (Function.update σ r.birth z) p)
def scalar (s : Site) (σ : Times) (p z : Level) : ℝ :=
  scalarFactor s.Q s.D.profile.val (pair mLeft mRight) {r.i,r.j}
    (r.tree (Function.update σ r.birth z) p)
end MixRoute

def MixedWeightStatement : Prop :=
  ∃ W : ℝ, 1 ≤ W ∧ ∀ (s : Site) (r : MixRoute), r.Valid → ∀ (σ : Times) (p : Level),
    (r.fiber σ p).OrdConnected ∧ VBound (r.fiber σ p) (r.factor s σ p) W

def MixedScalarStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ B : ℝ, 1 ≤ B ∧ ∀ s : Site, s.D.β = β →
    ∀ r : MixRoute, r.Valid → ∀ (σ : Times) (p : Level),
      VBound (r.fiber σ p) (r.scalar s σ p) B

def MixedCoefficientStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A : ℝ, 1 ≤ A ∧ ∀ s : Site, s.D.β = β →
    ∀ r : MixRoute, r.Valid → ∀ (σ : Times) (p : Level), weightBV (r.slice s σ p) A

def MixedSingleStatement : Prop :=
  ∀ (s : Site) (r : MixRoute), r.Valid → ∀ u : Option Level,
    (∀ (σ : Times) (p : Level), r.cell σ p →
       r.phys s σ p = armProduct s (u.map (r.assign σ p)) p (σ r.birth)) →
    ∀ (σ : Times) (A : ℝ), 1 ≤ A →
    Measurable (Function.uncurry (r.slice s σ)) →
    (∀ p, weightBV (r.slice s σ p) A) →
    ∃ (w : Cut) (a : Level → Level → ℝ), Measurable (Function.uncurry a) ∧
      (∀ p, weightBV (a p) 1) ∧ ∀ p,
      integrateSlots (freeMeasure s.D) (r.panel s p) [r.birth] σ = A * mixedInner s w a p

def MixedOuterStatement : Prop :=
  ∀ (s : Site) (r : MixRoute), r.Valid →
    Measurable (Function.uncurry (r.panel s)) →
    (∃ b : ℝ, 0 ≤ b ∧ ∀ p σ, ‖r.panel s p σ‖ ≤ b) →
    ∀ (η : Measure Level) [IsFiniteMeasure η] (A D : ℝ), 1 ≤ A → 0 ≤ D →
    (∀ σ : Times, ∃ (f : Level → ℝ),
      (∀ p, integrateSlots (freeMeasure s.D) (r.panel s p) [r.birth] σ = A*f p) ∧
      (AEStronglyMeasurable f η → Paid η f D)) →
    Paid η (r.value s) (A*D)

def MixedSumStatement : Prop :=
  ∀ {β R far : ℝ} (x : Band β R far) (A d c : ℝ), 1 ≤ A → 0 ≤ d → 0 ≤ c →
    ∀ rows : List MixRoute, rows.length ≤ 12 * 22^4 →
    (∀ p : Level, physicalInterior.indicator (x.s.term 4) p =
      (incidentVariance x.s.D ^ 2 / 8) * ((6:ℝ)⁻¹ * (rows.map fun r => r.value x.s p).sum)) →
    (∀ r ∈ rows, Paid x.η (r.value x.s) (A*mixedCost x.s d c)) →
    Paid x.η (x.s.term 4) ((β^4*22^4*A)*mixedCost x.s d c)

def MixedArithmeticStatement : Prop :=
  ∀ (β A k c e : ℝ), 1 < β → 1 ≤ A → 1 ≤ k → 0 ≤ c →
    ∃ b : ℝ, 1 ≤ b ∧ ∀ s : Site,
      (β^4*22^4*A)*mixedCost s (rate s k) (c*s.L^e) ≤ rate s b / s.M

def MixedStatement : Prop :=
  ∀ c e : ℝ, 0 ≤ c → Uniform fun x b =>
    FreshAt x.s.D x.i (c*x.s.L^e) → Paid x.η (x.s.term 4) (b/x.s.M)

end
end SKSharp.EL
