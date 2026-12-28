module
public import SX.Lower.Statements.Costs
@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.MarkedNames LowerFork

namespace Sample
variable {P : Parameters} (X : Sample P)

def coeff (s : History.Word) (e : Bool) (x : ℝ) :=
  (blend X.D)^2/2 * rightCurvature X.D (varianceMap X.D (X.mark s e x))

def prefixPay (s : History.Word) (e : Bool) (x : ℝ) (ω : Path.Point X.D) :=
  jointSideAverage X.D (X.times s e x) (X.test s x) ω * (centeredSelf X.D (X.mark s e x) ω)^2

def prefixSq (s : History.Word) (e : Bool) (x : ℝ) :=
  ∫ ω, X.prefixPay s e x ω ∂Path.law X.D

def bothPay (s : History.Word) (e : Bool) (x : ℝ) (ω : Path.Point X.D) :=
  jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z|) ω *
    (Energy.V X.D (X.mark s e x) ω + 2*Path.covarianceForm X.D (X.mark s e x)
      (Path.x X.D (X.mark s e x) ω) ω)

def bothNoise (s : History.Word) (e : Bool) (x : ℝ) :=
  ∫ ω, X.bothPay s e x ω ∂Path.law X.D

end Sample

def CurrentCurvatureStatement : Prop :=
  Inputs → Uniform fun X C =>
    ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      |X.coeff s e x| ≤ Sides.price (depth s) C * X.r

def CurrentPrefixStatement : Prop :=
  Inputs → Uniform fun X C =>
    ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      Integrable (X.prefixPay s e x) (Path.law X.D) ∧
      |X.prefixSq s e x| ≤ Sides.price (depth s) C * X.r^2

def CurrentTraceStatement : Prop :=
  Inputs → ∀ B : ℕ, Uniform fun X C =>
    ∀ s : History.Word, s.length ≤ X.d → ∀ e,
      (∀ x ∈ X.region, Integrable (X.bothPay s e x) (Path.law X.D)) ∧
      Moving.Majorant X.χ (fun x => Sides.price s.length B * X.bothNoise s e x)
        (Sides.price (depth s) C * X.r^3)

def CurrentSignedStatement : Prop :=
  ∀ P : Parameters, ∃ B : ℕ, Along P fun X =>
    ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    |X.slot s 5 e x - X.coeff s e x * X.prefixSq s e x| ≤
      Sides.price s.length B * X.bothNoise s e x

def CurrentStatement : Prop := Uniform fun X C => X.Absolute (fun s => X.slot s 5) C

end
end SKSharp.Low
