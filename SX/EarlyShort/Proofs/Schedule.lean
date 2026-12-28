module
public import SX.EarlyShort.Statements.Rank
import UShortResponseDepth
import ULongWindowEventual
import ULongWindowCutoff

namespace SKSharp.EarlyShort.Proofs

open Filter

public theorem Schedule : SKSharp.ESScheduleStatement := by
  intro B top C Q Cv hTop hC hQ hCv
  filter_upwards [eventually_ge_atTop (2:ℕ),
    SKSharp.UpperFlank.long_trial_window_scales hC hQ hTop,
    SKSharp.UpperFlank.shortResponseDepth_geometry B (J := 2*(Cv+1)) (by linarith)]
    with n hn hScale hGeom
  refine ⟨hn, ?_⟩
  intro A v hA hAr hAB hlow hv₁
  have hA₁ : 1 ≤ A := by linarith
  have hA₀ : 0 < A := by linarith
  have hv₀ : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA₀ _) hlow
  have hn₀ : 0 < n := by omega
  have hk : (1:ℝ) ≤ (SKSharp.BudgetScale.root n)⁻¹ :=
    (one_le_inv₀ (SKSharp.BudgetScale.root_pos hn₀)).mpr (SKSharp.BudgetScale.root_le hn₀)
  intro r d
  refine ⟨?_, fun j hj => ?_⟩
  · exact ((hScale A v hA₁ hAr hlow hv₁).2.2.2.2.2 1 le_rfl hk).2.trans
      (SKSharp.UpperFlank.longWindowCutoff_bounds hC hA₁ hv₀.le hv₁ le_rfl).2.2.2
  · obtain ⟨_, hSpan, hEnd⟩ := hGeom j hj A v hA₁ hAB hlow
    exact ⟨hEnd, hSpan⟩

end SKSharp.EarlyShort.Proofs
