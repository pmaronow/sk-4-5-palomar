module
public import SX.Short.Statements.Sweep

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

namespace Twig
variable {a : ℕ} {g : Fixed} {b : Band g} {Z : Type} [MeasurableSpace Z]

def Directions (s : Shift b Z a) (k : ℕ) :=
  ∃ F : Z → ℝ, Pay s.χ F (s.K k*b.A^100/b.M) ∧
    ∀ᵐ z ∂s.χ, 0 ≤ F z ∧ ∀ K, PastLaw b.D s.e (s.τ z) K → ∀ j : Bool,
      payDir s z K (fun _ y => unitSpin b.D (y.2 j)) ≤ F z

def DirectionsStatement : Prop :=
  ∀ (g : Fixed) (C : ℝ) (i j l o : ℕ), 1 ≤ C → ∃ k,
    ∀ (b : Band g) (Z : Type) [MeasurableSpace Z] (a : ℕ) (s : Shift b Z a),
      Therm b C → Ready s → EnergyCost s i → Axial s j → Drift s l →
      Remove s o → Trace s → Residual s → Directions s k

def RaysStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (g : Fixed), ∃ k,
    Often g (fun b => ∀ a (s : Shift b Z a), Directions s k)

end Twig

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

abbrev rayPrice (k : ℕ) := Sides.price w.length k * shortPolynomial u.j * x.A^150/x.M

def OldCover (U : Z → ℝ) : Prop :=
  ∀ᵐ z ∂u.χ, 0 ≤ U z ∧
    ∀ (e : Twig.Arm (u.len w)) (K : Twig.Weight x.D (u.len w)),
    Twig.PastLaw x.D e (u.past w z) K → ∀ j : Bool,
    Twig.integrated K (fun ω y =>
      |u.centered f w z (Twig.lifted y)| *
        ⟪unitSpin x.D (y.2 j), Path.x x.D (u.p w.length true z) ω -
          Path.x x.D (u.p w.length false z) ω⟫_ℝ^2) ≤ U z

def OldRays (k : ℕ) := ∃ U, u.Cost U (u.rayPrice w k) ∧ u.OldCover f w U

end ShortRun

def shortShiftOld : ShortRule := fun u f w k => u.OldRays f w k

def ShortShiftOldStatement : Prop :=
  Twig.RaysStatement → ShortThen shortLocalRule shortShiftOld

end
end SKSharp
