module
public import SX.Short.Statements.TiesExterior

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

theorem shortTieExterior_of_parts (scalar : ShortTwigScalarStatement)
    (borel : ShortTieScalarBorelStatement) (freeze : ShortTieFrozenStatement)
    (physical : ShortTiePhysicalStatement) : ShortTieExteriorStatement := by
  intro X D hN hρ clock mass atom q p b u v H L hqp hqb hu hv hus hvc hH hL
    old x y keep ho hx hy z R T S
  have hS := (scalar X D clock mass q keep old x y ho hx hy z).2
  obtain ⟨hB,hbound⟩ := borel X D clock q keep z
  obtain ⟨hT,hF,hf,hCold,hGood⟩ :=
    physical X D hN hρ q p b u v H L hqp hqb hu hv hus hvc hH hL old x y
  change 0 ≤ T at hT
  have hp := freeze X D atom q old x y (Ioc q b) measurableSet_Ioc S
    (sameChildPhysical D q p b old x y (clippedExteriorWeight D L q))
    (frozenExteriorPayoff D q p b (clippedExteriorWeight D L q))
    (2*(2*L)*T) (2*(2*L)*Real.sqrt R*Real.sqrt T) (by positivity) (by positivity)
    hB hbound hS hF hCold hGood
  have ha : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  refine hp.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hf ha) _).trans_eq ?_)
  change |frozenExteriorPayoff D q p b (clippedExteriorWeight D L q)| ≤ 2*L*T at hf
  dsimp [R,T]
  ring

end
end SKSharp
