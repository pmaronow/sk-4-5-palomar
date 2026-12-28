module
public import SX.EarlyLong.Tests.Seed
public import SX.EarlyLong.Interface
public import UEarlyLongRecovery

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank BudgetScale

structure Band (β R far : ℝ) where
  s : Site
  temp : s.D.β = β
  i : ℕ
  η : Measure Level
  Δ : ℝ
  floor_eq : s.D.s = scheduledFloor s.D.N β
  cmp : MomentComparison s.D R Δ
  square : Δ^2/s.D.s ≤ R
  small : Δ ≤ R*s.M^(-(2/15:ℝ))
  defect_le : paddedDefect s.D ≤ R*s.M^(-(2/3:ℝ))
  start : hardStart s.D.N ≤ s.D.ρ
  span : s.D.ρ/hardStart s.D.N ≤ (radius s.D.N)^(-(7/20:ℝ))
  high : (s.D.ρ/hardStart s.D.N)^(-(501/500:ℝ)) ≤ bandValue s.D.s i
  last : bandValue s.D.s i ≤ 1
  dom : η ≤ (freeMeasure s.D).restrict (hardNear s.D i far ∩ physicalInterior)
  mass : η.real univ ≤ 2*bandValue s.D.s i
  regular : ∃ Cv : ℝ, 0 < Cv ∧ ScalarNearBandOn s.D i far Cv

def rate (s : Site) (c : ℝ) := c*s.L^c

def Paid (η : Measure Level) (f : Level → ℝ) (b : ℝ) : Prop :=
  Integrable f η ∧ (∫ q, |f q| ∂η) ≤ b

def Uniform (goal : {β R far : ℝ} → Band β R far → ℝ → Prop) : Prop :=
  ∀ β : ℝ, 1 < β → ∀ R far : ℝ, 1 ≤ R → 0 < far →
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Band β R far, x.s.D.N = n → goal x (rate x.s c)

structure Row {β : ℝ} (K : Constants β) where
  O : Trial
  μ : Profile O.s
  hn : 2 ≤ O.N
  node : AtTimeSumNode O.N β O.ρ O
  start : hardStart O.N ≤ O.ρ
  stop : O.ρ ≤ 1/2
  ord : Ordinary O
  pen : Penalized (atProfile O μ) (trialCenter O)
  top : ℝ
  C : ℝ
  Cv : ℝ
  i : ℕ
  U : Finset (ℝ×ℝ)
  c_ge : 1 ≤ C
  cv_pos : 0 < Cv
  span : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ))
  high : (O.ρ/hardStart O.N)^(-(501/500:ℝ)) ≤ bandValue O.s i
  last : bandValue O.s i ≤ 1
  regular : ScalarNearBandOn (atProfile O μ) i K.far Cv

namespace Row
variable {β : ℝ} {K : Constants β} (x : Row K)
abbrev D := atProfile x.O x.μ
def site : Site where
  D := x.D
  m := x.O.N-1
  hm := Nat.sub_pos_of_lt x.hn
  size := (Nat.sub_add_cancel (show 1 ≤ x.O.N from le_trans (by decide) x.hn)).symm
  time := ⟨x.pen.1,x.stop.trans_lt (by norm_num)⟩
  clock := (trialCenterClock x.O x.D x.start x.hn x.stop x.pen).1
  transport := (trialCenterClock x.O x.D x.start x.hn x.stop x.pen).2
def A := x.D.ρ/hardStart x.D.N
def H := rankWidth (radius x.D.N) x.A
def W := UpperFlank.width (radius x.D.N) x.A
def B := nativeNearHeight x.D
def v := bandValue x.D.s x.i
def original := earlyLongOriginal x.O x.D x.top x.i K.far x.U
def keep := earlyLongKeep x.D x.i K.far x.C
def survivor := earlyLongBand x.O x.D x.top x.C x.i K.far x.U
def gen (j : ℕ) := orderedGeneration x.survivor
  (actualCurvaturePairCell x.D x.i x.keep (3*x.C) K.far x.Cv x.H x.W x.B) j

def Geometry (R : ℝ) : Prop :=
  ∀ j < recoveryDepth x.A,
    ActualOrderedGeometry x.D x.survivor x.keep x.H x.W x.B (x.gen j) →
    x.B/x.site.M+x.H*Real.sqrt (x.v*actualCone x.D x.B (x.gen j)/x.site.M) ≤
      (1+Real.sqrt 2)*(pressureBudget x.D.N*x.A^(-(1/100:ℝ))) →
    LongGeometry K x.D x.node.2.1 x.i R x.survivor (x.gen j)
end Row

def GeometryTestStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ R : ℝ, 1 ≤ R ∧
    ∀ C k : ℝ, 1 ≤ C → 0 ≤ k → ∀ᶠ n : ℕ in atTop,
    ∀ x : Row K, x.D.N = n → logSize n^(2000*(k+1)) ≤ x.A →
      (∃ y : Band β R K.far, y.s = x.site ∧ y.η = x.original ∧ y.i = x.i) ∧
      (∀ P, EarlyNearMeanInput x.D x.original x.i K.far false C k P → x.Geometry R)
end
end SKSharp.EL
