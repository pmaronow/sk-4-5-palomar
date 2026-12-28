module
public import SX.EarlyLong.Tests.Geometry

@[expose] public section
open Filter Set MeasureTheory SKUpper
namespace SKSharp.EL
noncomputable section

def prefixIntegral (s : Site) (a : Level → ℝ) (ω : Path.Point s.D) : ℝ :=
  ∫ z, a z * centeredSelf s.D z ω ∂freeMeasure s.D

def weightBV (a : Level → ℝ) (d : ℝ) : Prop :=
  Measurable a ∧ (∀ z, |a z| ≤ d) ∧ eVariationOn a univ ≤ ENNReal.ofReal d

def projected (s : Site) (t : Option Level) (p : Level) :=
  longProjection s.D (fun _ x _ => x) (t.map fun y _ => y) (p,p)

def pathPair (s : Site) (t : Option Level) (b : Bool) (p z : Level) : ℝ :=
  ∫ ω, projected s t p ω * longFreshObservation s.D b z ω ∂Path.law s.D

def pathTerm (s : Site) (t : Option Level) (b : Bool) (a : Level → Level → ℝ)
    (p : Level) : ℝ := ∫ z, a p z * pathPair s t b p z ∂freeMeasure s.D

def PathControl {β R far : ℝ} (x : Band β R far) (d : ℝ) : Prop :=
  Paid (freeMeasure x.s.D) (fun q => Real.sqrt (physicalThermalSquare x.s.D q))
      (d / Real.sqrt x.s.M) ∧
  (∀ a : Level → ℝ, Measurable a → (∀ z, |a z| ≤ 1) →
    Integrable (fun ω => (prefixIntegral x.s a ω)^2) (Path.law x.s.D) ∧
    (∫ ω, (prefixIntegral x.s a ω)^2 ∂Path.law x.s.D) ≤ (d / Real.sqrt x.s.M)^2) ∧
  ∀ (c : ℝ), 0 ≤ c → FreshAt x.s.D x.i c →
    ∀ (t : Option Level) (b : Bool) (a : Level → Level → ℝ),
      Measurable (Function.uncurry a) → (∀ p, weightBV (a p) 1) →
      Paid x.η (pathTerm x.s t b a) (4*c / x.s.M)

def PathStatement : Prop := Uniform fun x d => PathControl x d

end
end SKSharp.EL
