module

public import SX.Short.Statements.MeanCore

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

theorem core (base : BaseStatement) (point : PointStatement) (strict : StrictStatement)
    (trace : TraceStatement) (spin : SpinStatement) (physical : PhysicalStatement)
    (off : OffStatement) (fresh : FreshStatement) (identity : IdentityStatement) : CoreStatement := by
  intro u s n x f
  have h := base x
  obtain ⟨hu,hr⟩ := trace u.exp.2.2.2.2 f h
  have dom (p : Level) (hp : p ∈ carrier x) : Point f p ∧ Strict f p := by
    have a := point u.exp.2.2.1 f p hp
    exact ⟨a,strict u.exp.2.2.2.1 f p a⟩
  refine ⟨h,dom,hu,hr,?_⟩
  intro P hP
  filter_upwards [h.2.2] with p hp
  obtain ⟨a,b⟩ := dom p hp.1
  exact identity u.norm.1 f P hP p hp.1 b (fresh f p (off spin physical f p a b))

end Mean

end
end SKSharp
