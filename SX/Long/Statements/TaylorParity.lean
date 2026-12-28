module
public import SX.Long.Statements.TaylorRest
public import UQScalarOddBound
public import KTransitionLipBound
public import ShortThermalParity

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp.Long.Taylor
noncomputable section
open Heat Heat.CompactRow Heat.MarkedNames Heat.Sites Cavity Scalar

def oddOn (keep : X → Bool) (T : PTree) :=
  Odd (T.labels.filter (fun x => keep x = true)).card

def OddPair (T : PTree) (u : Level) (keep : X → Bool) : Prop :=
  ∃ (q : Level) (S : Heat.Spine X) (k : ℕ) (U : Fin k → PTree) (i j : Fin k),
    q ≤ u ∧ T = S.plug (Thermal.indexedFork q U) ∧ i ≠ j ∧
    oddOn keep (U i) ∧ oddOn keep (U j)

def OddBlocks (T : PTree) (A : Labels) (u : Level) : Prop :=
  ∀ (o : Bool) (J : Labels), J ⊆ A → Odd J.card → OddPair T u (siteMask a b o J)

def Child (d : Row) (t : ℝ) : Prop :=
  let b₀ := Real.sqrt (scalarSpeed d.D)
  let μ := imageProfile d.D
  ∀ (T : PTree) (s : Level) (keep : X → Bool), T.size ≤ 18 → T.forward s →
    oddOn keep T →
    let f := maskedScalarTree b₀ μ s keep T
    Function.Odd f ∧ LipschitzWith t.toNNReal f

def ChildSquare (d : Row) (t : ℝ) : Prop :=
  let b₀ := Real.sqrt (scalarSpeed d.D)
  let μ := imageProfile d.D
  ∀ (T : PTree) (s : Level) (keep : X → Bool), T.size ≤ 18 → T.forward s →
    oddOn keep T →
    let f := maskedScalarTree b₀ μ s keep T
    compactTransition b₀ μ 0 s (fun y => f y ^ 2) 0 ≤ t * (s:ℝ)

def OddMoment (d : Row) (t : ℝ) : Prop :=
  ∀ (T : PTree) (A : Labels), T.size ≤ 18 → T.forward 0 → T.labels = (active A).val →
    ∀ (o : Bool) (J : Labels), J ⊆ A → ∀ u : Level, OddPair T u (siteMask a b o J) →
    |d.Q.m d.D.profile.val (pair a b) o J T| ≤ t * (varianceMap d.D u : ℝ)

def OddCoefficient (d : Row) (t : ℝ) : Prop :=
  ∀ (T : PTree) (A : Labels), A.card = 3 → T.size ≤ 18 → T.forward 0 →
    T.labels = (active A).val → ∀ u : Level, OddBlocks T A u →
      |scalarFactor d.Q d.D.profile.val (pair a b) A T| ≤
        26 * t * (varianceMap d.D u : ℝ)

def ChildStatement : Prop := Across fun d t => Base d → Child d t
def ChildSquareStatement : Prop :=
  Across fun d t => Base d → Child d t → ChildSquare d (t^3)
def OddMomentStatement : Prop :=
  ∀ d : Row, Base d → ∀ t : ℝ, 0 ≤ t → ChildSquare d t → OddMoment d t
def OddCoefficientStatement : Prop :=
  ∀ d : Row, ∀ t : ℝ, 0 ≤ t → OddMoment d t → OddCoefficient d t

end
end SKSharp.Long.Taylor
