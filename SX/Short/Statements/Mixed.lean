module
public import SX.Short.Statements.Local
public import UQExteriorEnergy
public import UShortUnaryPin

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open Heat Heat.Sites Heat.MarkedNames Cavity History QuantitativePaper QuantitativeFollowup

def ShortLaterPath (D : Trial) (p : Level) (L : ℝ) : Prop :=
  ∀ g : Level → ℝ, Measurable g → (∀ q, |g q| ≤ 1) →
    let F := fun ω => ∫ q in Ioi p, g q*centeredSelf D q ω ∂freeMeasure D
    (∀ᵐ ω ∂physicalLaw D, IntegrableOn (fun q => g q*centeredSelf D q ω) (Ioi p) (freeMeasure D)) ∧
    Integrable (fun ω => (F ω)^2) (physicalLaw D) ∧ (∫ ω, (F ω)^2 ∂physicalLaw D) ≤ L

def shortEnergy (D : Trial) {h : ℕ} (t : JointTimes h) (G : JointTest h D.N) :=
  ∫ ω, jointSideAverage D t (fun y => (G y)^2) ω *
    (Energy.V D t.2 ω+2*Path.covarianceForm D t.2 (Path.x D t.2 ω) ω) ∂Path.law D

def shortArm (D : Trial) {h : ℕ} (t : JointTimes h) (L : ℝ) : ShortLocation → ℝ
  | .prescribed => ∑ i, Real.sqrt (physicalThermalSquare D (t.1 i))
  | .added => (cdf D t.2 + (varianceMap D t.2:ℝ))*Real.sqrt (physicalThermalSquare D t.2)
  | .freshBefore => ∫ z in Iio t.2, Real.sqrt (exteriorResidualEnergy D z t.2) ∂freeMeasure D
  | .after => Real.sqrt L + ∫ z in Ioi t.2, Real.sqrt (physicalThermalSquare D z) ∂freeMeasure D

def ShortArmKernel (c : ShortLocation) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ a : ℕ,
    ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), x.D.β = β →
    ∀ (h : ℕ) (t : JointTimes h), t ∈ jointDomain x.D h (· ≤ ·) → (∀ i, t.1 i < t.2) →
    ∀ G, shortTieIgnores x.D G → ∀ L, 0 ≤ L → ShortLaterPath x.D t.2 L →
    ∀ i ∈ shortTiePool, ∀ j ∈ shortTiePool, i ≠ j → ∀ aug,
    |shortResidual f t G i j aug c| ≤
      (2:ℝ)^(a*(h+1)^2) * Real.sqrt (shortEnergy x.D t G) * shortArm x.D t L c

def ShortResidualBorelStatement : Prop :=
  ShortReplacementLimitStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (h : ℕ)
    (i j : ℕ), i ≠ j → ∀ aug c,
    let U := {t ∈ jointDomain x.D h (· ≤ ·) | ∀ l, t.1 l < t.2}
    let V := {G : JointTest h x.D.N | shortTieIgnores x.D G}
    Measurable (fun y : ↥(U ×ˢ V) => shortResidual f y.val.1 y.val.2 i j aug c)

def ShortOldArmStatement : Prop := ShortReplacementLimitStatement → ShortArmKernel .prescribed
def ShortNewArmStatement : Prop := ShortReplacementLimitStatement → ShortArmKernel .added
def ShortBeforeArmStatement : Prop := ShortReplacementLimitStatement → ShortArmKernel .freshBefore
def ShortAfterArmStatement : Prop := ShortReplacementLimitStatement → ShortArmKernel .after

namespace ShortCase
variable {s n} (x : ShortCase s n)

def pathScale (k : ℕ) := (k:ℝ)*x.A^(6/5:ℝ)/x.M
def shock (k : ℕ) := (k:ℝ)*x.A^(1/10:ℝ)/(x.M*x.v)
def PathEst (k : ℕ) :=
  ∀ᵐ p ∂x.η₀, ShortLaterPath x.D p (x.pathScale k)
def AfterEst (k : ℕ) :=
  ∀ᵐ p ∂x.η₀, IntegrableOn (fun z => Real.sqrt (physicalThermalSquare x.D z))
    (Ioi p) (freeMeasure x.D) ∧
    (∫ z in Ioi p, Real.sqrt (physicalThermalSquare x.D z) ∂freeMeasure x.D) ≤
      Real.sqrt (x.pathScale k)

def BeforeEst (k : ℕ) :=
  ∀ᵐ p ∂x.η₀, IntegrableOn (fun z => Real.sqrt (exteriorResidualEnergy x.D z p))
    (Iio p) (freeMeasure x.D) ∧
    (∫ z in Iio p, Real.sqrt (exteriorResidualEnergy x.D z p) ∂freeMeasure x.D) ≤
      Real.sqrt (x.pathScale k)

def ShockEst (k : ℕ) := ShortBill x.η₀ (physicalThermalSquare x.D) (x.shock k)
def arms (k : ℕ) := x.ShockEst k ∧ x.BeforeEst k ∧ x.AfterEst k ∧ x.PathEst k
end ShortCase

def ShortShockStatement : Prop :=
  Twig.ThermStatement → ShortFrequently (fun x _ k => x.ShockEst k)

def ShortFutureStatement : Prop := ShortFrequently (fun x _ k => x.AfterEst k)

def ShortPastStatement : Prop := ShortFrequently (fun x _ k => x.BeforeEst k)

def ShortPathStatement : Prop :=
  ∀ s : ShortScope, ∀ a : ℕ, ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
  ∀ x : ShortCase s n, (k:ℝ) ≤ x.A → x.AfterEst a → x.PathEst k

def ShortArmsStatement : Prop := ShortFrequently (fun x _ k => x.arms k)

def shortEnergyRule : ShortRule := fun u f w k => ∀ b,
  Moving.Majorant u.χ (fun z => shortEnergy _ (u.upper w b z) (u.centered f w z)) (u.rate w k 20)

def ShortWeightedCurrentStatement : Prop := ShortInputs → ShortThen shortLocalRule shortEnergyRule

def shortResidualRule (c : ShortLocation) : ShortRule := fun u f w k => u.Residual f w k c

def ShortMixedTransferStatement : Prop :=
  ShortResidualBorelStatement → ShortReplacementLimitStatement → ShortArmsStatement →
  ∀ c, ShortArmKernel c → ShortThen (shortAnd shortLocalRule shortEnergyRule) (shortResidualRule c)

def ShortMeanTransferStatement : Prop :=
  ShortResidualBorelStatement → ShortReplacementLimitStatement → ShortArmsStatement →
  ∀ c, ShortArmKernel c → ShortFrequently (fun x f k => x.Residual f k c)

def ShortShiftPoolStatement : Prop :=
  ShortReplacementLimitStatement → ShortReplacementIdentityStatement → ShortReplacementWeakStatement →
    ShortInputs → ShortAlong shortLocalRule → (∀ c, ShortAlong (shortResidualRule c)) →
    ShortAlong (fun u f w k => ∀ b, u.Cost (u.mixedError f w b) (u.unscaled k w.length))

def ShortMeanPoolStatement : Prop :=
  ShortReplacementLimitStatement → ShortReplacementIdentityStatement →
    ShortInputs → (∀ c, ShortFrequently (fun x f k => x.Residual f k c)) →
    ShortFrequently (fun x f k => ShortBill x.η₀ f.meanMixed ((k:ℝ)*x.r^3*x.A^(-(1/20:ℝ))))

def ShortArmKernelsStatement : Prop := ∀ c, ShortArmKernel c
def ShortLanesStatement : Prop := ShortInputs → ∀ c, ShortLane c

end
end SKSharp
