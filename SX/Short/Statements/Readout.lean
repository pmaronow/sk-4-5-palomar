module
public import SX.Short.Statements.Charges
public import SX.Short.Statements.Ordered

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open History

def shortMeanC (k : ℕ) := 16*((k:ℝ) + shortSeedConstant (4*k) k)
def shortMeanJ {s n} (x : ShortCase s n) (k : ℕ) := 4*(k:ℝ)*x.r^3*x.A^(-(1/20:ℝ))

namespace ShortCase
variable {s n} (x : ShortCase s n)

def meanRun (ζ : Measure Level) (j : ℕ) : ShortRun x Level :=
  ⟨ζ,x.θ ζ j,retainedRank ζ,id,j,false,false,false⟩

def pairRun (π : Measure (Level × Level)) (mixed later : Bool) : ShortRun x (Level × Level) :=
  ⟨x.η,x.χ π,pairRank x.η,Prod.snd,0,true,mixed,later⟩

def meanSeed (f : ShortFrame x) (ζ : Measure Level) (j k : ℕ) :=
  ShortSeedPrice x.D ζ (retainedRank ζ) (x.θ ζ j) f.meanValue x.r x.A x.W 1 (4*k) j k x.d

def linear (f : ShortFrame x) (z : Level × Level) := shortTieLinearValue x.D f.T x.H z.2
def signed (f : ShortFrame x) := shortTieSignedValue x.D f.T x.H x.W
def J (f : ShortFrame x) := shortTieSignedRemainder x.D f.hc f.T x.H

def pairSeeds (f : ShortFrame x) (π : Measure (Level × Level)) (k : ℕ) :=
  ShortSeedPrice x.D x.η (pairRank x.η) (x.χ π) (x.linear f) x.r x.A x.H 1 (4*k) 0 k x.d ∧
  ShortSeedPrice x.D x.η (pairRank x.η) (x.χ π) (x.signed f) x.r x.A (x.H*x.W) x.H (4*k) 0 k x.d

def meanCorrect (f : ShortFrame x) (P : Level → ℝ) (ζ : Measure Level) (j k : ℕ) (b : ℝ) : Prop :=
  let θ := x.θ ζ j
  Integrable f.meanL θ ∧ Integrable f.meanU θ ∧ Integrable f.meanC θ ∧
  (earlyCorrectedMean x.D P =ᵐ[θ] fun q => f.meanL q+f.meanU q+f.meanC q) ∧
  listAbs θ f.meanU ≤ shortMeanC k*earlyMeanLog x.D true j 200*
    (b*integratedVariance x.D θ + earlyMeanScale x.D true j) ∧
  listAbs θ f.meanL + listAbs θ f.meanC ≤ shortMeanJ x k + x.W*listAbs θ f.meanValue ∧
  shortMeanJ x k + shortSeedConstant (4*k) k*shortPolynomial j*1*x.r^3*
    (x.A^(-(1/100:ℝ))+x.A^(-(10:ℝ))*(shortDyadic j)^2) ≤
    shortMeanC k * earlyMeanLog x.D true j 200 * earlyMeanScale x.D true j

def signedRead (f : ShortFrame x) (π : Measure (Level × Level)) :=
  let χ := x.χ π
  Integrable (x.linear f) χ ∧ Integrable (x.signed f) χ ∧ Integrable (x.J f) χ ∧
  (∫ z, shortCovarianceDifference x.D x.H (multiplierGap x.D) z ∂χ) ≤
    x.H*(x.H*listAbs χ (x.linear f))+(x.H*x.W)*listAbs χ (x.signed f)+(∫ z, x.J f z ∂χ)

def remainder (f : ShortFrame x) (π : Measure (Level × Level)) (k : ℕ) :=
  (∫ z, x.J f z ∂x.χ π) ≤
    (k:ℝ)*(1+Real.log x.A)^k*(x.r^4*x.A^(-(3/100:ℝ))+x.b₀*x.H*integratedVariance x.D x.η+x.H/x.M)
end ShortCase

def ShortFrameStatement : Prop :=
  ShortTieTraceStatement → ShortInputs → ∀ {s n} (x : ShortCase s n), Nonempty (ShortFrame x)

def ShortMeanListStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) ζ j b, x.Caps ζ j b → (x.meanRun ζ j).Valid

def ShortSurvivorStatement : Prop :=
  ∀ {s n} (x : ShortCase s n), x.Caps x.η 0 (2*x.b₀)

def ShortPairListsStatement : Prop :=
  ∀ {s n} (x : ShortCase s n), x.Caps x.η 0 (2*x.b₀) →
    ∀ π, x.Pair π → ∀ a b : Bool, (b → a) → (x.pairRun π a b).Valid

def ShortSeedChangeStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (D : Trial) (ζ : Measure Level) (o : Z → ℝ)
    (χ : Measure Z) (a b : Z → ℝ) (r A S Θ C₀ : ℝ) (j k d : ℕ),
    a =ᵐ[χ] b → ShortSeedPrice D ζ o χ a r A S Θ C₀ j k d →
      ShortSeedPrice D ζ o χ b r A S Θ C₀ j k d

def ShortInitialStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) (f : ShortFrame x),
    (∀ ζ j, (x.meanRun ζ j).value f [] = f.meanValue) ∧
    ∀ π, x.Pair π →
      (x.pairRun π false false).value f [] = x.linear f ∧
      ((x.pairRun π true false).value f [] - (x.pairRun π true true).value f []) =ᵐ[x.χ π] x.signed f

def ShortPairUseStatement : Prop :=
  ShortInputs → ShortTiePairStatement → ∀ {s n} (x : ShortCase s n) (f : ShortFrame x) π,
    x.Pair π → x.signedRead f π

def ShortPrimitiveUseStatement : Prop :=
  ShortPrimitiveProbeStatement → ShortFrequently (fun x f k =>
    ∃ P, x.Primitive P (shortMeanC k) ∧ f.matchesP P)

def ShortMeanPricesStatement : Prop :=
  ShortInputs → ShortFrequently (fun x f k => ∀ P, f.matchesP P →
    ∀ ζ j b, x.Caps ζ j b → x.meanCorrect f P ζ j k b)

def ShortSeedFamilyStatement : Prop :=
  ShortInputs → ShortFrequently (fun x f k =>
    (∀ ζ j b, x.Caps ζ j b → x.meanSeed f ζ j k) ∧
    (∀ π, x.Pair π → x.pairSeeds f π k))

def ShortReadoutStatement : Prop :=
  ShortInputs → ShortFrequently (fun x _ k => x.Prices (shortMeanC k) 200 k (4*k) k k)

def ShortProofPlanStatement : Prop :=
  ShortGrowthStatement → ShortStripProbeStatement → ShortDirectionProbeStatement →
    ShortReadoutStatement → ShortTieTraceStatement → ShortTransferProposedStatement

end
end SKSharp
