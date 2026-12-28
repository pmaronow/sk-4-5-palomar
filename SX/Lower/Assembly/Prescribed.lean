module
public import SX.Lower.Statements.Prescribed
public import SX.Lower.Statements.Cubic
public import SX.Lower.Assembly.Current

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section

theorem prescribedBound_of_parts (h : Inputs) (gate : PrescribedGateStatement)
    (route : PrescribedRouteStatement) (frame : PrescribedFrameStatement)
    (power : PrescribedPowerStatement) (localPair : PrescribedLocalStatement)
    (reg : CoverRegularStatement) (slot : CoverSlotsStatement)
    (point : PrescribedPointStatement) (sum : PrescribedSumStatement) :
    PrescribedBoundStatement :=
  sum h gate route (point h power localPair frame reg) reg slot

theorem prescribed_of_bound (h : Inputs) (reg : FreshRegularStatement)
    (cover : CoverRegularStatement) (tr : CoverTraceStatement)
    (fubini : CoverFubiniStatement) (bound : PrescribedBoundStatement) :
    PrescribedStatement := by
  intro P
  obtain ⟨G,hG⟩ := h.geo P
  obtain ⟨A,hA⟩ := bound P
  obtain ⟨B,hB⟩ := fubini h cover tr P
  refine ⟨A+B, Along.mono (Along.and hG (Along.and (h.charts P) (Along.and hA hB))) ?_⟩
  rintro X ⟨g,c,a,b⟩ s hs e
  have hd : depth s ≤ X.d := (Nat.sub_le _ _).trans hs
  have hi : Integrable (X.prescribed s e) X.χ :=
    (c.regular s hd 6 e).sub (reg P G X g c s hd e)
  have bp := b s hs e
  let K := Sides.price (depth s) A * X.r
  have hk : 0 ≤ K := mul_nonneg (Sides.price_pos _ _).le X.rpos.le
  refine ⟨hi,(integral_mono_ae hi.abs (bp.1.abs.const_mul K) ?_).trans ?_⟩
  · filter_upwards [X.inRegion] with x hx
    exact (a s hs e x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hk)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left bp.2 hk).trans_eq ?_
  unfold K Sides.price
  rw [Nat.add_mul,pow_add]
  ring

end
end SKSharp.Low
