module
public import SX.EarlyLong.Statements.Path

@[expose] public section

open Filter Set MeasureTheory SKUpper
namespace SKSharp.EL
noncomputable section

def rootCap (s : Site) (A k : ℝ) : ℝ := A * s.L^k * (-Real.log s.D.s) / Real.sqrt s.M

def plantedIntegral (s : Site) (a : Level → ℝ) (ω : Path.Point s.D) : ℝ :=
  ∫ z, a z * (2 * spinScore s.D z ω - expectedSelfOverlap s.D z) ∂freeMeasure s.D

def PairingThermalStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    ∀ s : Site, s.D.β = β → MomentTrial s.D →
    Paid (freeMeasure s.D) (fun q => Real.sqrt (physicalThermalSquare s.D q)) (rootCap s A k) ∧
    Paid (freeMeasure s.D) (fun q => Real.sqrt (longitudinal s.D q)) (rootCap s A k)

def PairingScoreStatement : Prop :=
  ∀ (s : Site) (a : Level → ℝ), Measurable a → (∀ z, |a z| ≤ 1) →
    Integrable (fun ω => (plantedIntegral s a ω)^2) (Path.law s.D) ∧
    (∫ ω, (plantedIntegral s a ω)^2 ∂Path.law s.D) ≤ 64 * (-Real.log s.D.s) / s.M

def PairingPrefixStatement : Prop :=
  ∀ (s : Site) (a : Level → ℝ), Measurable a → (∀ z, |a z| ≤ 1) →
    ∀ u : ℝ, Paid (freeMeasure s.D) (fun q => Real.sqrt (longitudinal s.D q)) u →
    Integrable (fun ω => (plantedIntegral s a ω)^2) (Path.law s.D) →
    Integrable (fun ω => (prefixIntegral s a ω)^2) (Path.law s.D) ∧
    (∫ ω, (prefixIntegral s a ω)^2 ∂Path.law s.D) ≤
      2 * (∫ ω, (plantedIntegral s a ω)^2 ∂Path.law s.D) + 8 * u^2

def PairingScaleStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ A k : ℝ, 0 < A → 0 ≤ k →
    ∃ c : ℝ, 1 ≤ c ∧ ∀ s : Site, s.D.s = scheduledFloor s.D.N β →
      rootCap s A k ≤ rate s c / Real.sqrt s.M ∧
      2 * (64 * (-Real.log s.D.s) / s.M) + 8 * (rootCap s A k)^2 ≤
        (rate s c / Real.sqrt s.M)^2

def PairingDiagonalStatement : Prop := DiagonalTestStatement

def TailPrice (η ν : Measure Level) (G : Level → Level → ℝ) (d : ℝ) : Prop :=
  Measurable (Function.uncurry G) ∧ Integrable (Function.uncurry G) (η.prod ν) ∧
  ∀ l : Level → Level, Measurable l →
    Paid η (fun p => ∫ z in Icc (l p) 1, G p z ∂ν) d

def PairingVersionStatement : Prop :=
  ∀ (s : Site) (η : Measure Level) [IsFiniteMeasure η] (t : Option Level) (b : Bool) (d : ℝ),
    Pairing s.D (η.map fun p => (p,p)) (fun _ x _ => x) (t.map fun y _ => y) d →
    ∃ G, TailPrice η (freeMeasure s.D) G d ∧
      ∀ᵐ p ∂η, ∀ z, G p z = pathPair s t b p z

def PairingSelectorStatement : Prop :=
  ∀ (η ν : Measure Level) [IsFiniteMeasure η] [IsFiniteMeasure ν] (G : Level → Level → ℝ)
    (d : ℝ), TailPrice η ν G d →
    ∃ S : Level → ℝ, Integrable S η ∧ (∫ p, S p ∂η) ≤ d ∧
      ∀ᵐ p ∂η, ∀ y, |∫ z in Icc y 1, G p z ∂ν| ≤ S p

def PairingVariationStatement : Prop :=
  ∀ (ν : Measure Level) [IsFiniteMeasure ν], (∀ z, ν {z} = 0) →
    ∀ (g a : Level → ℝ) (S : ℝ), Integrable g ν → weightBV a 1 →
    (∀ y, |∫ z in Icc y 1, g z ∂ν| ≤ S) →
    |∫ z, a z * g z ∂ν| ≤ 2*S

def PairingWeightedStatement : Prop :=
  ∀ (s : Site) (η : Measure Level) [IsFiniteMeasure η] (t : Option Level) (b : Bool) (d : ℝ),
    Pairing s.D (η.map fun p => (p,p)) (fun _ x _ => x) (t.map fun y _ => y) d →
    ∀ a : Level → Level → ℝ, Measurable (Function.uncurry a) → (∀ p, weightBV (a p) 1) →
    Paid η (pathTerm s t b a) (2*d)

end
end SKSharp.EL
