module
public import SX.Short.Statements.Budget

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem shortDelay (square : ShortSquareDataStatement) (higher : ShortBigDataStatement)
    (rates : ShortSquareRateStatement) : ShortDelayStatement := by
  intro Z inst s a
  obtain ⟨b,h⟩ := (square Z s a).exists
  filter_upwards [higher Z s, rates Z s b, eventually_ge_atTop b] with k hk hr hb
  filter_upwards [h,hk,hr] with n p q r
  intro x hx g
  exact r x hx (p x ((Nat.cast_le.mpr hb).trans hx) g) (q x hx)

theorem shortSupport (variance : Primitive.VarianceRateStatement) (moments : TwigMomentsStatement)
    (h : ShortPanelInputs) : ShortSupportStatement := by
  intro Z inst s
  have defect := h.scale variance
  have delay := shortDelay h.square h.higher h.rates
  obtain ⟨a,ha⟩ := (defect s).exists
  obtain ⟨b,hb,hba⟩ := ((delay Z s a).and (eventually_ge_atTop a)).exists
  filter_upwards [defect s, h.third moments s, h.far Z s b, eventually_ge_atTop b] with k d c g bk
  filter_upwards [ha,hb,d,c,g] with n p q d' c' g'
  intro x hx f
  have hb' := (Nat.cast_le.mpr bk).trans hx
  exact ⟨d' x hx f,c' x hx f,g' x hx (q x hb' (p x ((Nat.cast_le.mpr hba).trans hb') f))⟩

end
end SKSharp
