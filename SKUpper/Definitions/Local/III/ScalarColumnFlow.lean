module
public import SKUpper.Definitions.Physical
public import QuantitativeFollowup.ScalarRestartKernel
public import HexagonPaper.CurrentScalarBasics

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace SKUpper

def scalarColumnGradient (D : Trial) (w x : ℝ) : ℝ :=
  Paper.parisiGradient (Real.sqrt (scalarSpeed D)) (imageProfile D) (w, x)

def scalarColumnDrift (D : Trial) (w x : ℝ) : ℝ :=
  scalarSpeed D * Paper.parisiCDF (imageProfile D) w * scalarColumnGradient D w x

def scalarColumnGenerator (D : Trial) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  scalarSpeed D / 2 * deriv (deriv f) x + scalarColumnDrift D w x * deriv f x

def scalarColumnTransition (D : Trial) (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let l := projIcc (0 : ℝ) 1 (by norm_num) a
  let r := projIcc (0 : ℝ) 1 (by norm_num) b
  if h : (l : ℝ) ≤ r then
    QuantitativeFollowup.scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D)
      l r h f x
  else 0

def ScalarColumnTimeTest (f dt : ℝ → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  (∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    (∀ w ∈ Icc lo hi, ContDiff ℝ j (f w) ∧ ∀ x, ‖iteratedDeriv j (f w) x‖ ≤ B) ∧
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv j (f z.1) z.2) (Icc lo hi ×ˢ univ)) ∧
  Measurable (Function.uncurry dt) ∧
  (∀ w ∈ Icc lo hi, Continuous (dt w)) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ Icc lo hi, ∀ x, ‖dt w x‖ ≤ B) ∧
  ∀ a b : ℝ, lo ≤ a → a ≤ b → b ≤ hi → ∀ x,
    IntervalIntegrable (fun w => dt w x) volume a b ∧
    f b x - f a x = ∫ w in a..b, dt w x

end SKUpper
