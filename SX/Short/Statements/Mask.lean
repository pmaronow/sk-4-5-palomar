module
public import SX.Short.InterfaceProposed
public import UEarlyCutBudget
public import UEarlyHeightParts

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

namespace ShortCase
variable {s : ShortScope} {n : ℕ} (x : ShortCase s n)

def Correct (P : Level → ℝ) (C k : ℝ) (ζ : Measure Level) (j : ℕ) (b : ℝ) : Prop :=
  let θ := x.θ ζ j
  Integrable (earlyCorrectedMean x.D P) θ ∧
    listAbs θ (earlyCorrectedMean x.D P) ≤
      C*earlyMeanLog x.D true j k*(earlyMeanScale x.D true j+b*integratedVariance x.D θ)

structure Source (P : Level → ℝ) (C k : ℝ) : Prop where
  primitive : x.Primitive P C
  total : ∀ ζ j b, x.Caps ζ j b → x.Correct P C k ζ j b

def shells : Finset ℕ := (Finset.Icc 1 ⌊2*ell x.D.N⌋₊).filter (fun m => (2:ℝ)^m ≤ 2/x.r)
def levelSet (m : ℕ) : Set Level :=
  {q | varianceMap x.D q ∈ scalarNearBand x.D x.i s.K.far ∧ x.D.ρ*((2:ℝ)^m)^2/4 < |imageMultiplier x.D (varianceMap x.D q)-1| ∧
    q ∈ x.good m ∧ |rightCurvature x.D (varianceMap x.D q)| ≤ x.ceiling m/2}
def removed := ⋃ m ∈ x.shells, x.levelSet m
def slice (m : ℕ) := x.η₀.restrict (x.levelSet m)
def take (E : Set Level) (j : ℕ) := (x.η₀.restrict E).restrict (x.good j)
def pv (ν : Measure Level) := x.D.ρ*integratedVariance x.D ν
def baseLoss := pressureBudget x.D.N*x.A^(-(1/2000:ℝ))
def rankLoss (T : ℝ) (j : ℕ) := T*x.baseLoss/((j:ℝ)+1)^2
def loss (T : ℝ) (j : ℕ) :=
  let ν := x.η₀.restrict x.removed
  x.rankLoss T j + x.pv (ν.restrict (varianceMap x.D ⁻¹' earlyCurvatureTest x.D x.i s.K.far j)) +
    if j = 0 then x.pv (ν.restrict (varianceMap x.D ⁻¹' earlyHeightTest x.D x.i s.K.far)) else 0

def Tests (j : ℕ) (E : Set Level) (b : ℝ) : Prop :=
  shortMeanTestAt x.D x.i s.K.far j E ∧ MeasurableSet E ∧ E.Nonempty ∧
  0 ≤ b ∧ b ≤ x.ceiling j ∧
  ∀ᵐ q ∂x.η₀.restrict E, |rightCurvature x.D (varianceMap x.D q)| ≤ b

def Rank (T : ℝ) : Prop :=
  ∀ ζ : Measure Level, ζ ≤ x.η₀ → ∀ j, x.rangeJ j →
    x.pv (ζ-x.θ ζ j) ≤ x.rankLoss T j

def Tail (T : ℝ) : Prop :=
  Integrable (clipTailAt x.D x.H) x.η₀ ∧
  x.D.ρ*(∫ q, clipTailAt x.D x.H q ∂x.η₀) ≤ T*x.baseLoss

def Near (V : ℝ) : Prop :=
  ScalarNearBandOn x.D x.i s.K.far V ∧
  HeightBandGeometryOn x.D (scalarNearBand x.D x.i s.K.far) x.v V

structure Partition : Prop where
  meas : ∀ m, MeasurableSet (x.levelSet m) ∧ MeasurableSet (x.good m)
  disj : Pairwise (fun a b => Disjoint (x.levelSet a) (x.levelSet b))
  caps : ∀ m ∈ x.shells, x.Caps (x.slice m) m (x.ceiling m/2)
  cover : ∀ j E b, x.Tests j E b →
    x.Caps (x.take E j) j b ∧ (∀ᵐ q ∂x.η₀.restrict E, q ∉ x.good j → q ∈ x.removed)

def height (m : ℕ) :=
  signedHeightTest x.D (scalarNearBand x.D x.i s.K.far) (x.b₀*(2:ℝ)^m) (x.D.ρ*((2:ℝ)^m)^2)
def y (m : ℕ) := min ((2:ℝ)^m) (x.v/Real.sqrt x.D.ρ)
def ratio (m : ℕ) := (2:ℝ)^m/x.y m
def countH (V : ℝ) (m : ℕ) :=
  (25+40*V)*(1+x.v/(x.b₀*(2:ℝ)^m)+x.v/Real.sqrt (x.D.ρ*((2:ℝ)^m)^2))
def tau (m : ℕ) := x.r^3*x.A^(499/500:ℝ)*(x.y m)^(5/2:ℝ)*(x.ratio m)^2
def hull (P : Level → ℝ) (V : ℝ) (m : ℕ) :=
  8/(x.D.ρ*((2:ℝ)^m)^2)*(2*x.tau m*x.countH V m+cutVariation P univ)
def piece (m : ℕ) := x.θ (x.slice m) m
def err (P : Level → ℝ) (m : ℕ) := ∫ q, cutMeanError x.D P q ∂x.piece m
def bill (C k : ℝ) (m : ℕ) := earlyCutStationarityFactor x.D true m C k
def excess (B C k : ℝ) (m : ℕ) :=
  earlyCutCoefficient (B*x.bill C k m)*pressureBudget x.D.N*earlyCutDecay x.A (x.y m)

def Cut (P : Level → ℝ) (C k : ℝ) (m : ℕ) : Prop :=
  let F := x.bill C k m
  let Z := (2:ℝ)^m
  let X := x.pv (x.piece m)/pressureBudget x.D.N
  Integrable (cutMeanError x.D P) (x.piece m) ∧
  cutVariation P univ ≤ F*x.r^2*x.A^(-(2/3:ℝ)) ∧
  0 ≤ x.err P m ∧ x.err P m ≤ F*x.r^3*
    (x.A^(-(7/1000:ℝ))+x.A^(-(1/50:ℝ))*Z*X+x.A^(-(10:ℝ))*Z^2)

def Clip (P : Level → ℝ) (V : ℝ) (m : ℕ) : Prop :=
  let c := x.countH V m
  let M := x.M*x.v
  Integrable (clippedPhysicalVarianceAt x.D (x.H^2)) (x.piece m) ∧
  (∫ q, clippedPhysicalVarianceAt x.D (x.H^2) q ∂x.piece m) ≤ earlyCutNoise x.v x.H x.M c+
    earlyCutUniversal*M^(-(2/3:ℝ))*((x.hull P V m)^(2/3:ℝ)*(2*x.v)^(1/3:ℝ)+
      (s.K.far*x.v)^(2/3:ℝ)*(x.err P m/x.tau m)^(1/3:ℝ))

def Scales (P : Level → ℝ) (V C k : ℝ) (m : ℕ) : Prop :=
  let F := x.bill C k m
  let Y := x.y m
  let L := x.hull P V m
  let X := x.pv (x.piece m)/pressureBudget x.D.N
  let c₁ := 3*(25+40*V)
  1 ≤ Y ∧ Y ≤ 2/x.r ∧ 1 ≤ x.ratio m ∧
  x.v/(x.r*x.A^(1/2:ℝ)*Y) ≤ x.countH V m ∧ x.countH V m ≤ c₁*x.v/(x.r*x.A^(1/2:ℝ)*Y) ∧
  0 ≤ L ∧ 2*x.A*L^2/x.v ≤ 1280*(c₁+1)^2*F^2*(x.A^(-(1/250:ℝ))*Y^(-(1/3:ℝ))) ∧
  x.err P m/(x.ratio m)^2 ≤ F*x.r^3*
    (x.A^(-(7/1000:ℝ))+x.A^(-(1/50:ℝ))*Y*X+x.A^(-(10:ℝ))*Y^2)

def Paid (B C k : ℝ) (m : ℕ) : Prop :=
  x.pv (x.piece m) ≤ 2*(x.D.ρ*(∫ q, clipTailAt x.D x.H q ∂x.piece m))+x.excess B C k m

end ShortCase

def ShortMaskRowsStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) (C k G C₀ : ℝ) (a p : ℕ),
    1 ≤ C → 0 ≤ C₀ → x.Prices C k G C₀ a p → ∃ P, x.Source P (2*C) k

def ShortMaskGeometryStatement : Prop :=
  ∀ s : ShortScope, ∃ V : ℝ, 0 < V ∧ ∀ᶠ n in atTop, ∀ x : ShortCase s n, x.Near V

def ShortMaskRankStatement : Prop :=
  ∀ s : ShortScope, ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop, ∀ x : ShortCase s n, x.Rank T

def ShortMaskTailStatement : Prop :=
  ∀ s : ShortScope, ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop, ∀ x : ShortCase s n, x.Tail T

def ShortMaskCapStatement : Prop :=
  ∀ s : ShortScope, ∀ᶠ n in atTop, ∀ x : ShortCase s n, ∀ᵐ q ∂x.η₀,
    |imageMultiplier x.D (varianceMap x.D q)-1| ≤ 1

def ShortMaskPartitionStatement : Prop :=
  ∀ {s n} (x : ShortCase s n), (∀ᵐ q ∂x.η₀, |imageMultiplier x.D (varianceMap x.D q)-1| ≤ 1) →
    x.Partition

def ShortMaskHeightStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) (V : ℝ), 0 < V → x.Near V → ∀ m ∈ x.shells,
    ∀ᵐ q ∂x.piece m, varianceMap x.D q ∈ x.height m

def ShortMaskCutStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) P C k, 1 ≤ C → 0 ≤ k → x.Source P C k →
    ∀ m, x.Caps (x.slice m) m (x.ceiling m/2) → x.Cut P C k m

def ShortMaskClipStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) P V C k, 0 < V → x.Near V → x.Primitive P C →
    ∀ m ∈ x.shells, (∀ᵐ q ∂x.piece m, varianceMap x.D q ∈ x.height m) →
    x.Cut P C k m → x.Clip P V m

def ShortMaskScalesStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) P V C k, 0 < V → 1 ≤ C → 0 ≤ k →
    ∀ m ∈ x.shells, x.Cut P C k m → x.Scales P V C k m

def ShortMaskBudgetStatement : Prop :=
  ∀ (s : ShortScope) (V : ℝ), 0 < V → ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ x : ShortCase s n,
    ∀ P C k, 1 ≤ C → 0 ≤ k → ∀ m ∈ x.shells,
    x.Cut P C k m → x.Clip P V m → x.Scales P V C k m → x.Paid B C k m

def ShortMaskSeriesStatement : Prop :=
  ∀ B C k : ℝ, 1 ≤ B → 1 ≤ C → 0 ≤ k → ∃ J : ℝ, 0 ≤ J ∧
    ∀ {s n} (x : ShortCase s n), (∑ m ∈ x.shells, x.excess B C k m) ≤ J*x.baseLoss

def ShortMaskDisjointStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) T J B C k, 0 ≤ T → x.Partition → x.Rank T → x.Tail T →
    (∀ m ∈ x.shells, x.Paid B C k m) → (∑ m ∈ x.shells, x.excess B C k m) ≤ J*x.baseLoss →
    x.pv (x.η₀.restrict x.removed) ≤ (4*T+J)*x.baseLoss

def ShortMaskParityStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) T J, 0 ≤ T → x.Partition →
    x.pv (x.η₀.restrict x.removed) ≤ (4*T+J)*x.baseLoss →
    ∀ I : Finset ℕ, (∑ j ∈ I, x.loss T j) ≤ (14*T+3*J)*x.baseLoss

def ShortMaskOmissionStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) T, 0 ≤ T → x.Partition → x.Rank T →
    ∀ j E b, x.Tests j E b → x.pv (x.η₀.restrict E-x.θ (x.take E j) j) ≤ x.loss T j

def ShortMaskPackageStatement : Prop :=
  ∀ {s n} (x : ShortCase s n) T J P C k, 0 ≤ T → 0 ≤ J → 1 ≤ C → 0 ≤ k →
    x.Source P C k → x.Partition →
    (∀ I : Finset ℕ, (∑ j ∈ I, x.loss T j) ≤ (14*T+3*J)*x.baseLoss) →
    (∀ j E b, x.Tests j E b → x.pv (x.η₀.restrict E-x.θ (x.take E j) j) ≤ x.loss T j) →
    ShortMeanSummableInput x.D x.η₀ x.i s.K.far (C+(14*T+3*J)) k P (x.loss T)

def ShortMaskConversionStatement : Prop :=
  ∀ (s : ShortScope) (C k : ℝ), 1 ≤ C → 0 ≤ k → ∃ G : ℝ, 1 ≤ G ∧
    ∀ᶠ n in atTop, ∀ x : ShortCase s n, ∀ P, x.Source P C k → ∃ loss,
      ShortMeanSummableInput x.D x.η₀ x.i s.K.far G k P loss

def ShortMaskReceiverStatement : Prop :=
  ShortMaskRowsStatement → ShortMaskConversionStatement → ShortReceiverStatement

end
end SKSharp
