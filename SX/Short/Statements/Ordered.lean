module
public import SX.Short.InterfaceProposed
public import SX.Short.Tests.Ties
public import SX.Short.Statements.TwigTargets
public import SX.Short.Tests.Fresh

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

def ShortOrderedRemainderStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    ShortTieExteriorStatement → ShortTwigOrderedStatement →
    ∀ s : ShortScope, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    ∀ (m : ℕ) (hm : 0 < m), x.D.N = m+1 →
    ∀ (ht : x.D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock x.D) (T : ShortTieCharts x.D),
    ShortTieReady x.D m hm ht hc T → ∀ π, x.Pair π →
    Integrable (shortTieSignedRemainder x.D hc T x.H) (x.χ π) ∧
      (∫ z, shortTieSignedRemainder x.D hc T x.H z ∂x.χ π) ≤
        (k:ℝ)*(1+Real.log x.A)^k*(x.r^4*x.A^(-(3/100:ℝ))+
          x.b₀*x.H*integratedVariance x.D x.η+x.H/x.M)

end
end SKSharp
