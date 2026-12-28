module
public import SX.Errors.Interface
public import UQScalarArm
public import KCompactTrialClock

@[expose] public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.Sites Heat.MarkedNames Heat.Placement Cavity Scalar

def errPredictor (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) : ℝ :=
  ∫ ω, jointSideAverage D x G ω * (centeredSelf D x.2 ω)^2 ∂Path.law D

def errThermal (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) : ℝ :=
  ∫ ω, jointSideAverage D x (fun z => |G z|) ω *
    (Energy.V D x.2 ω + 2*Path.covarianceForm D x.2 (Path.x D x.2 ω) ω) ∂Path.law D

def errMain (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) : ℝ :=
  (blend D)^2/2 * rightCurvature D (varianceMap D x.2) * errPredictor D x G

def errGain (D : Trial) (p : Level) : ℝ := cdf D p + (varianceMap D p : ℝ)

def ErrTraceTestStatement : Prop :=
  ∀ (D : Trial), D.ρ ∈ Ioo (0:ℝ) 1 → 1 < D.β → 2 ≤ D.N →
    WeakClock D → VarianceClockMassTransport D →
    ∀ (j : ℕ) (G : JointTest j D.N),
    IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let U := jointDomain D j (· < ·)
    let V := jointDomain D j (· ≤ ·)
    V ⊆ closure U →
    ∀ (R : JointTimes j → ℝ) (L : Level → ℝ), ContinuousOn R V → Continuous L →
    (∀ x ∈ U, |R x - errMain D x G| ≤ L x.2 * errThermal D x G) →
    ∀ x ∈ V, |R x - errMain D x G| ≤ L x.2 * errThermal D x G

def ErrRepeatedTestStatement : Prop :=
  ∀ (D : Trial), WeakClock D → VarianceClockMassTransport D →
    ∀ (X : Type) (q : Level) (old x y : X) (keep : X → Bool),
    keep old = false → keep x = true → keep y = true →
    ∀ v : ℝ,
    let b := Real.sqrt (scalarSpeed D)
    let p := varianceMap D q
    let a := cdf D q
    let Z := (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
      (fun U => maskedScalarTree b (imageProfile D) p keep (U.retimeClocks (varianceMap D)) v)
    Z = a*Paper.parisiHessian b (imageProfile D) (p,v) +
        a^2*(scalarMagnetization b (imageProfile D) p v)^2 ∧ Z ∈ Icc 0 a

def ErrCurrentTestStatement : Prop := TwoCurrentStatement ∧ SeedParityStatement

end
end SKSharp
