module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem shellBin_bill {s : SKSharp.ShortScope} {n : ℕ}
    (x : SKSharp.ShortCase s n) (hB : SKSharp.Shell.Base x) (i : ℕ) :
    SKSharp.ShortBill (SKSharp.Shell.ν x)
      (SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i))
      (SKSharp.Shell.binCost x i) := by
  have hrad : 0 < x.radiusV := hB.rad.1
  have hu : 0 < SKSharp.Shell.y x i := by
    unfold SKSharp.Shell.y
    have h2 : (0:ℝ) < (2:ℝ) ^ i := by positivity
    exact mul_pos hrad h2
  have hv : 0 < x.v := hB.pos
  have hC0 : (0:ℝ) ≤ s.C := by linarith [s.c]
  have hG : 0 ≤ 12 * s.C * x.v :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) hv.le
  have hη : SKSharp.Shell.ν x ≤ (SKUpper.freeMeasure x.D).restrict (SKUpper.cdfBand x.D x.i) := by
    unfold SKSharp.Shell.ν
    exact le_refl _
  have hL := SKSharp.physicalSquareShell_on_range x.D hB.trial x.i
    (SKSharp.Shell.ν x) hη hu hG hB.range
  have hnn : ∀ q, 0 ≤ SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q :=
    fun q => (SKSharp.physicalSquareShellAt_bounds x.D (SKSharp.Shell.y x i) hu.le q).1
  have hmeas := SKSharp.physicalSquareShellAt_measurable x.D (SKSharp.Shell.y x i)
  have hfin : IsFiniteMeasure (SKSharp.Shell.ν x) := by
    have := SKUpper.freeMeasure_finite_reserve x.D
    unfold SKSharp.Shell.ν
    infer_instance
  have hint : Integrable (SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i))
      (SKSharp.Shell.ν x) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (8 * (SKSharp.Shell.y x i) ^ 2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hnn q)]
    exact (SKSharp.physicalSquareShellAt_bounds x.D (SKSharp.Shell.y x i) hu.le q).2
  have hsame : (fun q => |SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q|)
      = SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) :=
    funext fun q => abs_of_nonneg (hnn q)
  unfold SKSharp.ShortBill
  refine ⟨hint, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  rw [hsame]
  exact hL

public theorem ShellBins : SKSharp.Shell.ShellBinsStatement := by
  unfold SKSharp.Shell.ShellBinsStatement SKSharp.Shell.Step
  intro s j
  refine Filter.Eventually.of_forall fun k =>
    Filter.Eventually.of_forall fun n x _ _ hB => ?_
  unfold SKSharp.Shell.binsPaid
  intro i _
  exact shellBin_bill x hB i

end SKSharp.Short.Proofs
