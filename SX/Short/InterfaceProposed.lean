module
public import SX.Final.Interface

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

structure ShortScope where
  β : ℝ
  K : Constants β
  B : ℕ
  top : ℝ
  C : ℝ
  Cw : ℝ
  Q : ℝ
  Cv : ℝ
  beta : 1 < β
  interior : top ∈ Ioo (0:ℝ) 1
  c : 1 ≤ C
  cw : 1 ≤ Cw
  q : 1 ≤ Q
  cv : 0 < Cv

structure ShortCase (s : ShortScope) (n : ℕ) where
  ρ : ℝ
  hρ : hardStart n ≤ ρ
  ht : ρ ≤ 1/2
  O : Trial
  time : AtTimeSumNode n s.β ρ O
  ordinary : Ordinary O
  μ : Profile O.s
  penalty : Penalized (atProfile O μ) (trialCenter O)
  i : ℕ
  U : Finset (ℝ × ℝ)
  size : 2 ≤ n
  controls : let D := atProfile O μ
             CDFControls D s.top s.C (s.Cw*pressureWidth D)
  delta : s.Cw*pressureWidth (atProfile O μ) ≤ s.Q*(root n)^40
  cap : O.ρ/hardStart O.N ≤ (radius n)^(-(7/20:ℝ))
  poly : O.ρ/hardStart O.N ≤ (ell n)^s.B
  high : (O.ρ/hardStart O.N)^(-(501/500:ℝ)) ≤ bandValue O.s i
  band : bandValue O.s i ≤ 1
  near : ScalarNearBandOn (atProfile O μ) i s.K.far s.Cv
  coarse :
    let D := atProfile O μ
    let A := D.ρ/hardStart D.N
    ∀ y ∉ coarseDiscard U, ∀ a b : ℝ, y ∈ Icc a b →
      (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
        (Icc a b) ≤ upperSlope A (bandValue D.s i)*(b-a+rankWidth (radius D.N) A)
  geometry : ShortBandGeometry O (atProfile O μ) s.top i s.K.far s.Cv U

namespace ShortCase
variable {s : ShortScope} {n : ℕ} (x : ShortCase s n)
abbrev D := atProfile x.O x.μ
abbrev r := radius x.D.N
abbrev A := x.D.ρ/hardStart x.D.N
abbrev d := shortResponseDepth x.D.N
abbrev v := bandValue x.D.s x.i
abbrev H := rankWidth x.r x.A
abbrev W := UpperFlank.width x.r x.A
abbrev M := clockMass x.D.N x.D.β x.D.ρ
abbrev b₀ := x.r*x.A^(49/50:ℝ)
abbrev η₀ := earlyLongOriginal x.O x.D s.top x.i s.K.far x.U
abbrev S := earlyLongKeep x.D x.i s.K.far s.C
abbrev η := earlyLongBand x.O x.D s.top s.C x.i s.K.far x.U
abbrev χ (π : Measure (Level × Level)) := selectedPairList π (pairRank x.η) x.η x.r x.A x.d 0
abbrev θ (ζ : Measure Level) (j : ℕ) := shortMeanSelected ζ x.r x.A x.d j
abbrev rangeJ (j : ℕ) : Prop := (j:ℝ) ≤ (2*(s.Cv+1))*ell x.D.N
abbrev ceiling (j : ℕ) := (9/4)*x.r*x.A^(49/50:ℝ)*(2:ℝ)^j
abbrev good (j : ℕ) := {q | |imageMultiplier x.D (varianceMap x.D q)-1| ≤ x.D.ρ*((2:ℝ)^j)^2}

theorem one : 1 ≤ x.A := (by norm_num : (1:ℝ) ≤ 16).trans x.geometry.1

theorem finiteBase : IsFiniteMeasure x.η₀ := by
  let _ := freeMeasure_finite_reserve x.D
  exact isFiniteMeasure_of_le (freeMeasure x.D)
    (x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self)

instance finiteBand : IsFiniteMeasure x.η := by
  let _ := x.finiteBase
  exact isFiniteMeasure_of_le x.η₀ Measure.restrict_le_self

structure Caps (ζ : Measure Level) (j : ℕ) (b : ℝ) : Prop where
  index : x.rangeJ j
  sub : ζ ≤ x.η₀
  lower : 0 ≤ b
  upper : b ≤ x.ceiling j
  curv : ∀ᵐ q ∂ζ, |rightCurvature x.D (varianceMap x.D q)| ≤ b
  height : ∀ᵐ q ∂ζ, q ∈ x.good j

structure Pair (π : Measure (Level × Level)) : Prop where
  generated : ∃ j < recoveryDepth x.A, π = orderedGeneration x.η
    (actualCurvaturePairCell x.D x.i x.S (3*s.C) s.K.far s.Cv x.H x.W (nativeNearHeight x.D)) j
  actual : ActualOrderedGeometry x.D x.η x.S x.H x.W (nativeNearHeight x.D) π
  history : SelectedHistoryGeometry x.η π (x.χ π) x.r x.A x.W x.d 0

structure Primitive (P : Level → ℝ) (C : ℝ) : Prop where
  meas : Measurable P
  bdd : BddAbove (range fun q => |P q|)
  bv : eVariationOn P univ < ⊤
  price : scalarPrimitiveBV P ≤ C*x.M^(-(2/3:ℝ))

structure Prices (Cm km G₀ C₀ : ℝ) (k p : ℕ) : Prop where
  mean : ∃ P : Level → ℝ, x.Primitive P Cm ∧
    ∀ ζ j b, x.Caps ζ j b → ShortMeanReadout x.D P ζ j b Cm km C₀ k
  covariance : ∀ π, x.Pair π → ShortOrderedReadout x.D x.η x.A G₀ C₀ k p π

end ShortCase

def ShortResponseProposedStatement : Prop :=
  ∀ s : ShortScope, ∃ (L Cm km G₀ C₀ : ℝ) (k p : ℕ),
    16 ≤ L ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ G₀ ∧ 0 ≤ C₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, L ≤ x.A → x.Prices Cm km G₀ C₀ k p

def ShortTransferProposedStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    ShortResponseProposedStatement

def ShortSummableStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ K : Constants β, ∀ B : ℕ, ∀ (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ (L Cm km Cr : ℝ) (p : ℕ), 1 ≤ L ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
      EarlyShortSummableRowsOn K B p top C Cw Q Cv L Cm km Cr

def ShortReceiverStatement : Prop :=
  ShortResponseProposedStatement → ShortGeometryStatement → ShortSummableStatement

end
end SKSharp
