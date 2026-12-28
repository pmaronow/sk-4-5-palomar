module
public import SX.Errors.Statements.Current
public import ShortThermalReassembly
public import SitesCombPartition
public import SKUpper.Assemblies.IV.ActualCurvatureNative
public import SKUpper.W.K_IV_3_3_5f5b64f6ef10.Main

@[expose] public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Heat.CompactRow Cavity Scalar

namespace ErrRow
variable (r : ErrRow)
def pathPaid : Prop :=
  Integrable (fun ω => jointSideAverage r.D r.x r.G ω * (centeredSelf r.D r.p ω)^2)
    (Path.law r.D) ∧
  Integrable (fun ω => jointSideAverage r.D r.x (fun z => |r.G z|) ω *
    (Energy.V r.D r.p ω + 2*Path.covarianceForm r.D r.p (Path.x r.D r.p ω) ω))
    (Path.law r.D)

def prediction := errMain r.D r.x r.G
def thermal := errThermal r.D r.x r.G
def pooled := combTwoCurrent r.D r.ht.1 r.Q r.a r.b r.G r.tree r.p
def k := rightCurvature r.D (varianceMap r.D r.p)
end ErrRow

def ErrPathIntegrableStatement : Prop := ∀ r : ErrRow, r.pathPaid

def ErrPathStatement : Prop :=
  ∀ r : ErrRow, r.Frame → r.pathPaid ∧
    r.I = errPredictor r.D r.x r.G ∧ r.V = r.thermal ∧ 0 ≤ r.thermal

def ErrScalarRunStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l →
    r.scalarRun i l = (4/(scalarSpeed r.D)^2)*r.k

def ErrPrefactorStatement : Prop :=
  ∀ (β α d c g v t k I : ℝ), 1 < β → 0 ≤ α → α ≤ β^2 → 0 < d →
    0 ≤ c → 0 ≤ g → 0 ≤ v →
    |t - I*((4/d^2)*k)| ≤ 512^4*(c*v)*g →
    |α^2/8*t - (α/d)^2/2*k*I| ≤ β^4/8*(512^4*c)*g*v

def ErrOnePairStatement : Prop :=
  ∀ r : ErrRow, r.Frame → ∀ i l : ℕ, i ≠ l →
    |r.Q.alpha^2/8 * r.response i l - r.prediction| ≤
      errCurrentCost r.D.β * r.g * r.thermal

def ErrPoolStatement : Prop :=
  ∀ (pool : Labels), 2 ≤ pool.card → ∀ (f : ℕ → ℕ → ℝ) (b t z : ℝ),
    (∀ i l, i ≠ l → |b*f i l - t| ≤ z) →
    |b * poolAverage pool 2 (fun A => f (combMark A) (combMark (A.erase (combMark A)))) - t| ≤ z

def ErrRowPriceStatement : Prop :=
  ∀ r : ErrRow, r.pathPaid ∧ 0 ≤ r.thermal ∧ r.g ∈ Icc (0:ℝ) 2 ∧
    ∀ pool : Labels, 2 ≤ pool.card →
    |r.pooled pool - r.prediction| ≤ errCurrentCost r.D.β * r.g * r.thermal

def ErrBothPricesStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℕ, ∀ r : ErrRow, r.D.β = β →
    ∀ pool : Labels, 2 ≤ pool.card →
    let B := (2:ℝ)^(C*(r.j+1)^2)
    |r.pooled pool - r.prediction| ≤ B * 1 * r.thermal ∧
    |r.pooled pool - r.prediction| ≤ B * r.g * r.thermal

def ErrAllParityStatement : Prop := TwoCurrentEstimate (fun _ => True) errGain

def ErrOrderedPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℕ,
    ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 → D.β = β →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
    let Q := ofTrial D hm ht hc
    let V := jointDomain D j (· ≤ ·)
    let U := jointDomain D j (· < ·)
    ∃ R : JointTimes j × JointTest j D.N → Fin 8 → ℝ,
      ContinuousOn R (V ×ˢ univ) ∧
      (∀ x ∈ U, ∀ G, R (x,G) = jointTerms D ht.1 Q pool k x G) ∧
      ∀ x ∈ V, ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
        |R (x,G) 5 - errMain D x G| ≤
          (2:ℝ)^(C*(j+1)^2) * errGain D x.2 * errThermal D x G

end
end SKSharp
