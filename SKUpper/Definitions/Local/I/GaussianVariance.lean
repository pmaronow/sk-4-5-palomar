module
public import QuantitativePaper.FiniteSpin
public import QuantitativeFollowup.FinitePosteriorBL
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SKUpper

inductive GaussianSpinCharacter (N : ℕ) where
  | constant
  | site (i : Fin N)
  | bond (i j : Fin N)

def GaussianSpinCharacter.eval {N : ℕ} (χ : GaussianSpinCharacter N)
    (σ : QuantitativePaper.Configuration N) : ℝ :=
  match χ with
  | .constant => 1
  | .site i => Paper.spinSign (σ i)
  | .bond i j => Paper.spinSign (σ i) * Paper.spinSign (σ j)

structure GaussianVarianceGrid (N J K : ℕ) where
  mass : ℕ → ℝ
  monotoneMass : Monotone mass
  oldMass : mass 0 ∈ Ioc (0 : ℝ) (1 / 2)
  spinMass : mass (K + 1) = 1
  block : Fin J → Fin (K + 1)
  character : Fin J → GaussianSpinCharacter N
  left : ℝ
  right : ℝ
  orderedEndpoints : left ≤ right
  intercept : Fin J → ℝ
  slope : Fin J → ℝ
  nonnegativeVariance : ∀ θ ∈ Icc left right, ∀ k, 0 ≤ intercept k + slope k * θ

namespace GaussianVarianceGrid

abbrev Drivers (J : ℕ) := EuclideanSpace ℝ (Fin J)
abbrev PairDrivers (J : ℕ) := EuclideanSpace ℝ (Fin J ⊕ Fin J)

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K)

def varianceAt (θ : ℝ) (k : Fin J) : ℝ := G.intercept k + G.slope k * θ

def energyCoefficient (θ : ℝ) (k : Fin J) : ℝ :=
  if G.slope k = 0 then 0 else G.slope k / (2 * Real.sqrt (G.varianceAt θ k))

def energy (θ : ℝ) (z : Drivers J) (σ : QuantitativePaper.Configuration N) : ℝ :=
  ∑ k, Real.sqrt (G.varianceAt θ k) * z k * (G.character k).eval σ

def energyDerivative (θ : ℝ) (z : Drivers J) (σ : QuantitativePaper.Configuration N) : ℝ :=
  ∑ k, G.energyCoefficient θ k * z k * (G.character k).eval σ

def energySecondDerivative (θ : ℝ) (z : Drivers J)
    (σ : QuantitativePaper.Configuration N) : ℝ :=
  ∑ k, if G.slope k = 0 then 0 else
    -(G.energyCoefficient θ k) ^ 2 / Real.sqrt (G.varianceAt θ k) *
      z k * (G.character k).eval σ

def replaceBlock (i : ℕ) (z fresh : Drivers J) : Drivers J :=
  WithLp.toLp 2 fun k => if (G.block k).val = i then fresh k else z k

def reversePotential (G : GaussianVarianceGrid N J K) (θ : ℝ) : ℕ → Drivers J → ℝ
  | 0 => fun z => Real.log (∑ σ : QuantitativePaper.Configuration N, Real.exp (G.energy θ z σ))
  | n + 1 => fun z =>
      Real.log (∫ y, Real.exp
        (G.mass (K - n) * reversePotential G θ n (G.replaceBlock (K - n) z y))
        ∂stdGaussian (Drivers J)) / G.mass (K - n)

def node (θ : ℝ) (i : Fin (K + 2)) (z : Drivers J) : ℝ :=
  G.reversePotential θ (K + 1 - i.val) z

def root (θ : ℝ) : ℝ := G.node θ 0 0

def previousMass (i : Fin (K + 2)) : ℝ := if i.val = 0 then 0 else G.mass (i.val - 1)

def weight (i : Fin (K + 2)) : ℝ := G.mass i.val - G.previousMass i

def singleExpectation (θ : ℝ) (f : Drivers J → QuantitativePaper.Configuration N → ℝ) : ℝ :=
  ∑ σ, ∫ z, f z σ * Real.exp (G.energy θ z σ -
      ∑ i : Fin (K + 2), G.weight i * G.node θ i z)
    ∂stdGaussian (Drivers J)

def suffixPath (i : Fin (K + 2)) (z fresh : Drivers J) : Drivers J :=
  WithLp.toLp 2 fun k => if (G.block k).val < i.val then z k else fresh k

def prefixExpectation (θ : ℝ) (i : Fin (K + 2)) (z : Drivers J)
    (f : Drivers J → QuantitativePaper.Configuration N → ℝ) : ℝ :=
  ∑ σ, ∫ fresh,
    let y := G.suffixPath i z fresh
    f y σ * Real.exp (G.energy θ y σ - G.mass i.val * G.node θ i y -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => i < j), G.weight j * G.node θ j y)
    ∂stdGaussian (Drivers J)

def firstPath (z : PairDrivers J) : Drivers J := WithLp.toLp 2 fun k => z (Sum.inl k)

def secondPath (i : Fin (K + 2)) (z : PairDrivers J) : Drivers J :=
  WithLp.toLp 2 fun k => if (G.block k).val < i.val then z (Sum.inl k) else z (Sum.inr k)

def pairLogWeight (θ : ℝ) (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) : ℝ :=
  let x := firstPath z
  let y := G.secondPath i z
  G.energy θ x σ + G.energy θ y τ -
    (∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j < i), G.weight j * G.node θ j x) -
    (2 * G.mass i.val - G.previousMass i) * G.node θ i x -
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => i < j),
      G.weight j * (G.node θ j x + G.node θ j y)

def pairExpectation (θ : ℝ) (i : Fin (K + 2))
    (f : QuantitativePaper.Configuration N → QuantitativePaper.Configuration N →
      PairDrivers J → ℝ) : ℝ :=
  ∑ σ, ∑ τ, ∫ z, f σ τ z * Real.exp (G.pairLogWeight θ i σ τ z)
    ∂stdGaussian (PairDrivers J)

def contrast (θ : ℝ) (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) : ℝ :=
  G.energyDerivative θ (firstPath z) σ - G.energyDerivative θ (G.secondPath i z) τ

def contrastGradientSq (θ : ℝ) (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) : ℝ :=
  ‖gradient (G.contrast θ i σ τ) z‖ ^ 2

def pinEnergy (θ : ℝ) (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) : ℝ :=
  ‖z‖ ^ 2 / 2 - G.pairLogWeight θ i σ τ z

def pinPotential (θ : ℝ) (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) : ℝ :=
  G.pinEnergy θ i σ τ z + Real.log (∫ y : PairDrivers J, Real.exp (-G.pinEnergy θ i σ τ y))

end GaussianVarianceGrid
end SKUpper
