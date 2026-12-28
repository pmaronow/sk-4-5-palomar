module
public import SKUpper.Statements.I.OrdinaryShell
public import SKUpper.Native.PhysicalDictionary
import HexagonPaper.MomentsVariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SKUpper

theorem ordinaryShellSmallClock : OrdinaryShellSmallClockStatement := by
  intro D _
  let : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hbound (q : Level) := QuantitativePaper.vectorConditionalReplicaDefect_bounds
    D.positiveSize D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hi := integral_mono_of_nonneg (μ := freeMeasure D)
    (Eventually.of_forall fun q => (hbound q).1) (integrable_const (4 : ℝ))
    (Eventually.of_forall fun q => (hbound q).2)
  change defect D ≤ _ at hi
  rw [integral_const, Measure.real, freeMeasure,
    QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2]), smul_eq_mul] at hi
  linarith [D.floorRange.1]

theorem ordinaryShellRankVarianceNative : OrdinaryRankVarianceStatement := by
  intro D hρ hOrd I hI hDom u hu hLen hThreshold
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hs : D.s ∈ Ioo (0 : ℝ) 1 := ⟨D.floorRange.1, by linarith [D.floorRange.2]⟩
  have hclk : (D.N : ℝ) * ((1 - oldTime D) * D.β ^ 2) =
      clockMass D.N D.β D.ρ := by unfold oldTime clockMass fieldSpeed; ring
  have h := HexagonPaper.vector_quantile_interval_variance_128 D.positiveSize
    D.profile.val D.s D.β (oldTime D) D.positiveBeta.ne' ht hs D.profile.property
    (fun μ hμ => hOrd ⟨μ, hμ⟩) I hI hDom (volume.real I) u hLen rfl hu hThreshold
  simpa only [hclk, one_div, selfOverlap, freeQuantile, physicalLaw] using h

theorem ordinaryShellRankSum_of_deps :
    OrdinaryShellVarianceSumStatement → OrdinaryShellThermalSplitStatement →
      OrdinaryShellRankSumStatement := by
  intro hSum hSplit β hβ
  obtain ⟨C, hC, h⟩ := hSum β hβ
  refine ⟨C + 683, by positivity, ?_⟩
  intro D hDb hN hρ hOrd M hM
  have hPos : 0 < M := zero_lt_one.trans_le hM
  have h := h D hDb hN hρ hOrd hM
  have hsplit := hSplit D hρ hOrd
  rw [hDb] at hsplit
  have hsplit := hsplit hM
  have hLog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hNoise : (1 + Real.log M) / (M * D.s) ≤ (1 + Real.log M)^2 / (M * D.s) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg hPos.le D.floorRange.1.le)
    nlinarith [sq_nonneg (Real.log M)]
  let remainder := M ^ (-(2/3 : ℝ)) *
    (1 + D.s ^ (-(1/3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2/3 : ℝ))
  have hRemainder : 0 ≤ remainder := by
    have hWidth : 0 ≤ rootWidthTerm β D.profile.val := by
      unfold rootWidthTerm
      apply le_min zero_le_one
      exact Real.rpow_nonneg (by
        rw [scalarExcess, ← FRSB.parisiMinimizer_value]
        exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 D.profile.val)) _
    exact mul_nonneg (Real.rpow_nonneg hPos.le _)
      (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg D.floorRange.1.le _)
        (Real.rpow_nonneg hWidth _)))
  let noise := (1 + Real.log M)^2 / (M * D.s)
  change defect D ≤ (C + 683) * (noise + remainder)
  refine hsplit.trans ?_
  refine add_le_add ?_ ?_ |>.trans_eq (show C * (noise + remainder) + 683 * (noise + remainder) =
      (C + 683) * (noise + remainder) from by ring)
  · exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hNoise remainder) hC.le)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hRemainder) (by norm_num)

theorem ordinaryShell_of_deps :
    OrdinaryShellYoungStatement → OrdinaryShellWindowStatement → OrdinaryShellStatement := by
  intro hYoung hWindow β hβ
  obtain ⟨Cy, hCy, Ny, hNy, hY⟩ := hYoung β hβ
  obtain ⟨Cw, hCw, Nw, hNw, hW⟩ := hWindow β hβ
  refine ⟨Cy + Cw, add_pos hCy hCw, max Ny Nw, hNy.trans (le_max_left _ _), ?_⟩
  intro D hDb hN hs M
  have hNyD := (le_max_left Ny Nw).trans hN
  have hNwD := (le_max_right Ny Nw).trans hN
  have hCyC : Cy ≤ Cy + Cw := le_add_of_nonneg_right hCw.le
  have hCwC : Cw ≤ Cy + Cw := le_add_of_nonneg_left hCy.le
  have hM : 0 ≤ M := by
    dsimp [M, clockMass, fieldSpeed]
    positivity [D.timeRange.1]
  have hBase : 0 ≤ baseDefect D.N β D.ρ := Real.rpow_nonneg hM _
  refine ⟨?_, ?_, ?_⟩
  · intro hρ hOrd hOne
    apply (hY D hDb hNyD hs hρ hOrd hOne).trans
    apply mul_le_mul_of_nonneg_right hCyC
    exact add_nonneg
      (add_nonneg (add_nonneg (sq_nonneg _)
        (div_nonneg (sq_nonneg _) (mul_nonneg hM D.floorRange.1.le))) hBase)
      (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg D.floorRange.1.le _))
  · intro hSmall
    apply ordinaryShellSmallClock D
    simpa only [hDb] using hSmall
  · intro hρ hOrd
    obtain ⟨hSum, hDefect⟩ := hW D hDb hNwD hs hρ hOrd
    exact ⟨hSum.trans (mul_le_mul_of_nonneg_right hCwC
      (add_nonneg hBase (pow_nonneg D.floorRange.1.le _))),
      hDefect.trans (mul_le_mul_of_nonneg_right hCwC hBase)⟩

end SKUpper
