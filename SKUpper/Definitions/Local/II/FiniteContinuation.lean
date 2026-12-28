module
public import SKUpper.Definitions.Local.II.FinitePin
public import SKUpper.Definitions.Local.II.PinMarkedLimit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup
open scoped ENNReal BigOperators InnerProductSpace
namespace SKUpper

def FinitePinGrid.level {N k : ℕ} (G : FinitePinGrid N k) (i : Fin (k+2)) : Level :=
  projIcc 0 1 zero_le_one (G.scheme.q (i.val+1))

def FinitePinGrid.fullMass {N k : ℕ} (G : FinitePinGrid N k) (i : Fin (k+2)) : ℝ :=
  if i.val = k+1 then 1 else G.scheme.m (i.val+1)

def FinitePinGrid.profileMatches {k : ℕ} (D : Trial) (G : FinitePinGrid D.N k) : Prop :=
  G.β = D.β ∧ G.ρ = D.ρ ∧ G.s = D.s ∧
  ∀ r : ℝ, cdf D r = (if 0 ≤ r then G.s else 0) +
    ∑ i : Fin (k+2), if (G.level i : ℝ) ≤ r then G.freeMass i else 0

def FinitePinGrid.continuationField {N k : ℕ} (G : FinitePinGrid N k)
    (i j : Fin (k+2)) (x : Field N) (z : VectorGaussianSpace N k) : Field N :=
  x + (G.field 0 j z - G.field 0 i z)

def FinitePinGrid.statePotential {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (j : Fin (k+2)) (x : Field N) : ℝ :=
  vectorRecursion G.scheme G.β (1-G.ρ) g (k+1-j.val) x

def FinitePinGrid.continuationLogWeight {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k+2)) (x : Field N)
    (z : VectorGaussianSpace N k) (σ : Configuration N) : ℝ :=
  let terminal := Fin.last (k+1)
  (∑ j : Fin (k+1), if i ≤ j.castSucc then
    G.fullMass j.castSucc *
      (G.statePotential g j.succ (G.continuationField i j.succ x z) -
        G.statePotential g j.castSucc (G.continuationField i j.castSucc x z)) else 0) +
  vectorTerminalExponent N G.β (1-G.ρ) g (G.continuationField i terminal x z) σ -
  G.statePotential g terminal (G.continuationField i terminal x z)

def FinitePinGrid.continuationLaw {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k+2)) (x : Field N) :
    Measure (VectorGaussianSpace N k × Configuration N) :=
  ((SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)).prod Measure.count).withDensity
    (fun (z,σ) => ENNReal.ofReal (Real.exp (G.continuationLogWeight g i x z σ)))

def pinSpinVector {N : ℕ} (σ : Configuration N) : Field N :=
  WithLp.toLp 2 (fun i => Paper.spinSign (σ i))

def MarkedLimitFiniteTransitionsStatement : Prop :=
  (∀ (N k : ℕ) (G : FinitePinGrid N k) (g : Couplings N × ℝ)
    (i : Fin (k+2)) (x : Field N), 0 < N →
    let P := G.continuationLaw g i x
    let u := G.statePotential g i
    let mean := gradient u x
    IsProbabilityMeasure P ∧
    mean = (∫ w, pinSpinVector w.2 ∂P) ∧
    (∀ z σ, gradient (fun y => G.continuationLogWeight g i y z σ) x =
      pinSpinVector σ - G.fullMass i • mean -
        ∑ j : Fin (k+2), if i < j then G.freeMass j •
          gradient (G.statePotential g j) (G.continuationField i j x z) else 0) ∧
    (∀ v : Field N,
      let spin := fun w : VectorGaussianSpace N k × Configuration N => inner ℝ v (pinSpinVector w.2)
      let projected := fun j (w : VectorGaussianSpace N k × Configuration N) =>
        inner ℝ v (gradient (G.statePotential g j) (G.continuationField i j x w.1))
      directionalHessian u x v = variance spin P -
        ∑ j : Fin (k+2), if i < j then G.freeMass j * variance (projected j) P else 0) ∧
    (∀ v : Field N,
      let var := variance (fun w => inner ℝ v (pinSpinVector w.2)) P
      G.fullMass i * var ≤ directionalHessian u x v ∧ directionalHessian u x v ≤ var)) ∧
  ∀ (D : Trial) (k : ℕ) (G : FinitePinGrid D.N k), 2 ≤ D.N → 0 < D.ρ →
    G.profileMatches D →
    ((G.markedLaw 0).map (fun z => ((vectorEuclideanCoordinates D.N k z.1).1,
      (fun i : Fin (k+2) => G.field 0 i z.1), z.2)) =
      (physicalLaw D).map (fun z => (z.1.1, (fun i : Fin (k+2) =>
        vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
          (G.level i : ℝ).toNNReal z.1), z.2))) ∧
    ∀ g (i : Fin (k+2)) (x : Field D.N),
      (G.continuationLaw g i x).map Prod.snd = pinRestartSpin D g (G.level i) x ∧
      ∀ j : Fin (k+2), i ≤ j →
        (G.continuationLaw g i x).map (fun z => G.continuationField i j x z.1) =
          pinRestartTransition D g (G.level i) (G.level j) x

end SKUpper
