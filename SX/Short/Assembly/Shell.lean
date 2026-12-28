module
public import SX.Short.Statements.ShellBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Shell

theorem shell_both {P Q : Shell.Rule} (p : Shell.Uniform P) (q : Shell.Uniform Q) :
    Shell.Uniform (Shell.both P Q) := by
  intro s
  filter_upwards [p s,q s] with k a b
  filter_upwards [a,b] with n f g
  exact fun x h t => ⟨f x h t,g x h t⟩

theorem shell_step {P Q : Shell.Rule} (p : Shell.Uniform P) (q : Shell.Step P Q) :
    Shell.Uniform Q := by
  intro s
  obtain ⟨j,f⟩ := (p s).exists
  filter_upwards [q s j,eventually_ge_atTop j] with k g h
  filter_upwards [f,g] with n a b
  exact fun x hA t => b x hA t (a x ((Nat.cast_le.mpr h).trans hA) t)

theorem shell_of_leaves (m : ShortMarksStatement) (t : ShortStageStatement)
    (v : TwigMomentsStatement)
    (j01 : ShellBaseStatement) (j02 : ShellRatesStatement)
    (j03 : ShellComparisonStatement) (j04 : ShellBinsStatement)
    (j05 : ShellDyadicStatement) (j06 : ShellSumStatement)
    (j07 : ShellPredictorStatement) (j08 : ShellThermalStatement)
    (j09 : ShellTransferStatement) (j10 : ShellTrimStatement)
    (j11 : ShellInterpolateStatement) (j12 : ShellHighStatement)
    (j13 : ShellWindowStatement) : ShortShellStatement := by
  have a := shell_step j01 j02
  have b := shell_step j01 j03
  have c := shell_step j01 j04
  have d := shell_step j01 j05
  have sum := shell_step (shell_both a d) j06
  have pred := shell_step (shell_both (shell_both j01 b) (shell_both c sum)) j07
  have th := shell_step j01 j08
  have core := shell_both j01 a
  have low := shell_step (shell_both (shell_both core b) (shell_both pred th)) j09
  have trim := shell_step j01 (j10 v)
  have est := shell_step (shell_both (shell_both j01 b) trim) j11
  have hi := shell_step (shell_both core est) j12
  intro Z i s
  filter_upwards [shell_both j01 (shell_both low hi) s] with k h
  filter_upwards [h] with n g
  intro x hA u hu f w hw
  obtain ⟨hx,⟨hl,hν⟩,hh⟩ := g x hA f
  have hs := t u hu w hw (m u hu w (hw.trans (Nat.le_succ _)))
  obtain ⟨hmeas,hsub⟩ := j13 u hu w hs hx
  exact ⟨hh,hl,cdfBand x.D x.i,hmeas,hsub,hν⟩

end
end SKSharp
