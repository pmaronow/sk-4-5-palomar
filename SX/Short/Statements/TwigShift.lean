module
public import SX.Short.Statements.TwigCore
public import SX.Short.Statements.GrowthThermal

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

namespace SKSharp.Twig
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

variable {f : Fixed} {l a : ℕ} {Z : Type} [MeasurableSpace Z] {b : Band f} (s : Shift b Z a)

def Ready : Prop :=
  s.χ.real univ ≤ 1 ∧ Measurable s.p ∧ Measurable s.p' ∧ Measurable s.δ ∧
  s.χ.map s.p ≤ b.η ∧ (∀ i, Measurable (fun z => s.τ z i) ∧ s.χ.map (fun z => s.τ z i) ≤ b.η) ∧
  (∀ᵐ z ∂s.χ, s.h ≤ s.δ z ∧ s.p z < s.p' z ∧ s.t z < s.p z ∧ b.v ≤ cdf b.D (s.t z) ∧
    b.slope (s.p z) (s.p' z) ≤ 3*b.A^(52/100:ℝ)*s.δ z)

def ReadyStatement : Prop :=
  ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a), Ready s

def Word (b : Band f) (τ : Fin l → Level) (y : Record b.D l) : ℝ :=
  ∏ i, (1+|Y b.D τ i y|/b.W)

def WordBound (k : ℕ) : Prop :=
  ∀ᵐ z ∂s.χ, ∀ K, PastLaw b.D s.e (s.τ z) K →
    integrated K (fun _ y => Word b (s.τ z) y ^ 2) ≤ rate k s.m

def WordStatement : Prop :=
  ∀ f, ∃ k, ∀ (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
    Trim b → Pruned b → Ready s → WordBound s k

abbrev cubes (z : Z) := ∑ i, replicaMoment b.D (s.τ z i) 1 3

def RawScale (k : ℕ) : Prop :=
  ∀ᵐ z ∂s.χ, ∀ U, s.e.valid (s.o z) U →
    let P := raw b s.e (s.τ z) (s.G z) (s.p z) U
    (s.m = 0 → s.S * |P| ≤ rate k s.m * s.Θ * cubes s z) ∧
    |P| ≤ rate k s.m * b.W^2

def RawScaleStatement : Prop :=
  ∀ f a k, ∃ j, ∀ (b : Band f) (Z : Type) [MeasurableSpace Z] (s : Shift b Z a),
    Trim b → Stencils b → Pruned b → Ready s → WordBound s k → RawScale s j

def Scaled (C : ℝ) (k : ℕ) : Prop :=
  Integrable s.L s.χ ∧
  (s.m = 0 → s.S * listAbs s.χ s.L ≤ C * s.Θ * b.r^3 * b.A^(-(1/10:ℝ))) ∧
  (1 ≤ s.m → listAbs s.χ s.L ≤ s.K k * b.A^4 * b.r^2)

def ScaledStatement : Prop :=
  ∀ f (C : ℝ) (k j : ℕ), 1 ≤ C → ∃ (G : ℝ) (k' : ℕ), 1 ≤ G ∧
    ∀ (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
      Cube b C → Slope b k → Borel b → SumControl b → Ready s → RawScale s j → Scaled s G k'

abbrev J (D : Trial) (p : Level) (ω : Point D) :=
  covarianceForm D p (Path.x D p ω) ω

def psi (s : Shift b Z a) (z : Z) (ω : Point b.D) :=
  1 + ∑ i, sidePair b.D (s.τ z i) b.W (2*(s.m+2)) ω

def energy (s : Shift b Z a) (z : Z) (p : Level) :=
  ∫ ω, psi s z ω * (J b.D p ω + Energy.V b.D p ω) ∂Path.law b.D

def allEnergy (z : Z) :=
  energy s z (s.o z) + energy s z (s.t z) + energy s z (s.p z)

def PairPrices (c : ℕ) : Prop :=
  ∀ p, (p = s.o ∨ p = s.t ∨ p = s.p) → ∀ i,
    let k := 2*(s.m+2)
    Moving.Majorant s.χ (fun z => weightedJ b.D (p z) (s.τ z i) b.W k) (rate c s.m * b.A^13/b.M) ∧
    Moving.Majorant s.χ (fun z =>
      ∫ ω, pairProjection b.D (p z) (s.τ z i) b.W k ω*Energy.V b.D (p z) ω ∂Path.law b.D)
      (rate c s.m * b.A^6/b.M)

def PairPricesStatement : Prop :=
  GrowthReady growthPair → ∀ (Z : Type) [MeasurableSpace Z] (f : Fixed), ∃ c : ℕ,
    Often f (fun b => ∀ a (s : Shift b Z a), Ready s → PairPrices s c)

def EnergyCost (k : ℕ) : Prop :=
  Moving.Majorant s.χ (allEnergy s) (rate k s.m * b.A^14/b.M)

def EnergyCostStatement : Prop :=
  ∀ (k : ℕ) (C : ℝ), 1 ≤ C →
    ∃ j, ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
      Therm b C → Ready s → PairPrices s k → EnergyCost s j

def Resolution (b : Band f) : Prop :=
  ∀ t p p' : Level, t < p → p ≤ p' → b.v ≤ cdf b.D t →
    ∀ (u : Point b.D → Field b.D.N) (Y : Point b.D → ℝ),
    Measurable[past b.D t] u → Measurable[past b.D t] Y → (∀ ω, ‖u ω‖ ≤ 2) →
    (∀ ω, 0 ≤ Y ω) → (∃ c, ∀ ω, Y ω ≤ c) →
    (∫ ω, Y ω*⟪u ω,Path.x b.D p' ω-Path.x b.D p ω⟫_ℝ^2 ∂Path.law b.D) ≤
      4320/(b.M*b.v^2*((p:ℝ)-t)) * ∫ ω, Y ω*‖u ω‖^2 ∂Path.law b.D

def ResolutionStatement : Prop := ∀ (f : Fixed) (b : Band f), Resolution b

abbrev Direction (s : Shift b Z a) := Point b.D → Record b.D s.l → Field b.D.N

abbrev dx (s : Shift b Z a) (z : Z) (ω : Point b.D) :=
  Path.x b.D (s.p' z) ω - Path.x b.D (s.p z) ω

def payDir (s : Shift b Z a) (z : Z) (K : Weight b.D s.l) (u : Direction s) :=
  integrated K (fun ω y => Word b (s.τ z) y * ⟪u ω y,dx s z ω⟫_ℝ^2)

abbrev along (s : Shift b Z a) (z : Z) : Direction s := fun ω _ => Path.x b.D (s.t z) ω
abbrev drift (s : Shift b Z a) (z : Z) : Direction s :=
  fun ω _ => Path.x b.D (s.o z) ω - Path.x b.D (s.t z) ω
abbrev rest (s : Shift b Z a) (z : Z) (j : Bool) : Direction s :=
  fun ω y => unitSpin b.D (y.2 j) - Path.x b.D (s.o z) ω

abbrev driftBase := b.F*(b.W+s.spanMax)/(b.M*b.v^2*s.h)
abbrev restBase (z : Z) :=
  b.F*physicalThermalSquare b.D (s.o z)/(b.M*b.v^2*s.h*b.W^2)

def Axial (k : ℕ) : Prop :=
  ∀ᵐ z ∂s.χ, ∀ K, PastLaw b.D s.e (s.τ z) K →
    payDir s z K (along s z) ≤ rate k s.m * energy s z (s.t z)

def AxialStatement : Prop :=
  ∃ k, ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
    Ready s → Axial s k

def Drift (k : ℕ) : Prop :=
  ∀ᵐ z ∂s.χ, ∀ K, PastLaw b.D s.e (s.τ z) K →
    payDir s z K (drift s z) ≤ rate k s.m * driftBase s

def DriftStatement : Prop :=
  ∀ f k, ∃ j, ∀ (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
    Ready s → Trim b → Resolution b → WordBound s k → Drift s j

def residualTerm (z : Z) (K : Weight b.D s.l) (j : Bool) :=
  integrated K (fun ω y =>
    ((Y b.D (s.τ z) s.e.slot y - (‖Path.x b.D (s.o z) ω‖^2 -
       expectedSelfOverlap b.D (s.o z)))/b.W)^2 * ⟪rest s z j ω y,dx s z ω⟫_ℝ^2)

def centeredTerm (z : Z) :=
  ∫ ω, psi s z ω * covarianceForm b.D (s.o z) (dx s z ω) ω ∂Path.law b.D

def Remove (k : ℕ) : Prop :=
  ∀ᵐ z ∂s.χ, ∀ K, PastLaw b.D s.e (s.τ z) K → ∀ j,
    payDir s z K (rest s z j) ≤ rate k s.m * centeredTerm s z + residualTerm s z K j

def RemoveStatement : Prop :=
  ∃ k, ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
    Ready s → Remove s k

def Trace : Prop :=
  ∀ᵐ z ∂s.χ, centeredTerm s z ≤ energy s z (s.o z) + energy s z (s.p z)

def TraceStatement : Prop :=
  ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
    Ready s → Trace s

def Residual : Prop :=
  ∀ᵐ z ∂s.χ, ∀ K, PastLaw b.D s.e (s.τ z) K → ∀ j,
    residualTerm s z K j ≤ 17280 * restBase s z

def ResidualStatement : Prop :=
  ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
    Ready s → Resolution b → Residual s

def Physical (k : ℕ) : Prop :=
  ∀ᵐ z ∂s.χ, |s.E z| ≤ rate k s.m * (allEnergy s z + driftBase s + restBase s z)

def PhysicalStatement : Prop :=
  ∀ a k j i, ∃ k', ∀ (f : Fixed) (b : Band f) (Z : Type) [MeasurableSpace Z] (s : Shift b Z a),
    Stencils b → Increment b → SumControl b → (∃ c, Slope b c) → Ready s →
    Axial s k → Drift s j → Remove s i → Trace s → Residual s → Physical s k'

def Unscaled (k : ℕ) : Prop := Pay s.χ s.E (s.K k * b.A^100 / b.M)

def UnscaledStatement : Prop :=
  ∀ (f : Fixed) (C : ℝ) (k j : ℕ), 1 ≤ C → ∃ k',
    ∀ (b : Band f) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
      Borel b → Therm b C → Ready s → EnergyCost s k → Physical s j → Unscaled s k'

def ShiftEndStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (f : Fixed) (a : ℕ), ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧
    Often f (fun b => ∀ s : Shift b Z a, Scaled s C k ∧ Unscaled s k)

end
end SKSharp.Twig
