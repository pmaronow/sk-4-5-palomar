module
public import SX.Short.Statements.Rows

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open History

theorem shortOne : ShortOneStatement := by
  intro s n x Z inst u f w child step b
  filter_upwards [child b,step] with z hChild hStep
  rw [hChild]
  exact (hStep.1 b).2.2.2

private theorem splitZero (a b c d L E : ℝ) (h : 0 < E+d*L) :
    (a+c)-(b+c) = E*((a-b)/(E+d*L))+d*(L*((a-b)/(E+d*L))) := by
  rw [← mul_assoc d,← add_mul, mul_div_cancel₀ _ h.ne']
  ring

theorem shortEquations (marks : ShortMarksStatement) (stage : ShortStageStatement)
    (law : ShortHistoryLawStatement) (child : ShortChildStatement)
    (boundary : ShortBoundaryStatement) (step : ShortStepStatement)
    (adm : ShortAdmissibleStatement) (stat : ShortStationaryStatement) :
    ShortEquationsStatement := by
  intro h s n x Z inst u hu f k
  have a (w : Word) (hw : w.length ≤ x.d) := marks u hu w (by omega)
  have t (w : Word) (hw : w.length ≤ x.d) := stage u hu w hw (a w hw)
  have l (w : Word) (hw : w.length ≤ x.d) := law h.exp u hu f w (a w hw) (t w hw)
  have v (w : Word) (hw : w.length ≤ x.d) := step h.move u hu f w (a w hw) (t w hw) (l w hw)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro w hw
    exact stat u f w (boundary h.norm h.exp u hu f w (a w hw) (t w hw) (l w hw))
  · intro w hw
    exact (v w hw).mono fun _ hStep => hStep.2
  · intro w hw
    filter_upwards [(adm u hu k w (t w hw)).2.2.2] with z hz
    exact splitZero (u.entry f w true z 3) (u.entry f w false z 3) (u.refTerm f w z)
      (u.δ w.length z) (u.scaled k w.length) (u.unscaled k w.length) hz.2
  · intro w hw
    exact shortOne u f w (child h.exp u hu f w (a w hw) (t w hw) (l w hw)) (v w hw)
  · intro m hm
    have z := (t (List.replicate m false) (by simpa using hm)).2.2.mono fun _ h' => h'.1
    simpa only [List.length_replicate] using z

theorem shortPrices (moving : ShortMovingStatement) (zero : ShortZeroStatement)
    (left : ShortLeftStatement) (mix : ShortMixedStatement) (two : ShortTwoStatement)
    (higher : ShortHigherStatement) : ShortPriceStatement := by
  intro h Z inst s
  filter_upwards [moving h Z s,zero h Z s,left h Z s,mix h Z s,two h Z s,higher h Z s]
    with k h₁ h₂ h₃ h₄ h₅ h₆
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆] with n a b c d e g
  intro x hx u hu f w hw
  have hz := b x hx u hu f w hw
  exact ⟨a x hx u hu f w hw,hz.1,c x hx u hu f w hw,hz.2,d x hx u hu f w hw,
    e x hx u hu f w hw,g x hx u hu f w hw⟩

theorem shortComplete (marks : ShortMarksStatement) (terminal : ShortTerminalStatement)
    (eqns : ShortEquationsStatement) (price : ShortPriceStatement) : ShortCompleteStatement := by
  intro h Z inst s
  filter_upwards [terminal h marks Z s,price h Z s] with k t p
  filter_upwards [t,p] with n a b
  exact fun x hx u hu f => ⟨eqns h u hu f k,a x hx u hu f,b x hx u hu f⟩

end
end SKSharp
