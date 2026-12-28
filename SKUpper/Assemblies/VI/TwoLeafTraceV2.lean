module

public import SKUpper.Statements.VI.TwoLeafTraceV2
public import SKUpper.Assemblies.VI.TwoLeafTraceNativeV2
import QuantitativePaper.VectorScoreEnergyLimit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory QuantitativeFollowup
open scoped Topology

namespace SKUpper

private theorem stableClockMass_ge_one (D : Trial) (h : StableOrdinary D) :
    1 ≤ clockMass D.N D.β D.ρ := by
  let x : ℝ := D.N
  have hx : 0 < x := Nat.cast_pos.mpr D.positiveSize
  have hx1 : 1 ≤ x := by
    change 1 ≤ (D.N : ℝ)
    exact_mod_cast (show 1 ≤ D.N from D.positiveSize)
  have hρ := (stableTimeRange D h).1
  have hb : 1 ≤ D.β ^ 2 := by nlinarith [h.1.le, sq_nonneg (D.β - 1)]
  calc
    1 ≤ x ^ (5 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    _ = x * stableStart D.N := by
      change x ^ (5 / 6 : ℝ) = x * x ^ (-(1 / 6 : ℝ))
      calc
        _ = x ^ (1 : ℝ) * x ^ (-(1 / 6 : ℝ)) := by rw [← Real.rpow_add hx]; norm_num
        _ = _ := by rw [Real.rpow_one]
    _ ≤ x * D.ρ := mul_le_mul_of_nonneg_left h.2.2.2.1.1 hx.le
    _ ≤ clockMass D.N D.β D.ρ :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hρ.le hb) hx.le

private theorem stableInverseSize_le_floor (β : ℝ) (hβ : 1 < β) :
    ∃ N₀ : ℕ, ∀ D : Trial, N₀ ≤ D.N → D.β = β → StableOrdinary D → (D.N : ℝ)⁻¹ ≤ D.s := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hr : Tendsto (fun N : ℕ => (N : ℝ) ^ (21/25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 21/25)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hr.eventually_ge_atTop β)
  refine ⟨N₀, fun D hN heq h => ?_⟩
  have hn : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  rw [h.2.2.1, scheduledFloor, heq, le_div_iff₀ hb]
  calc
    (D.N : ℝ)⁻¹ * β ≤ (D.N : ℝ)⁻¹ * (D.N : ℝ) ^ (21/25 : ℝ) :=
      mul_le_mul_of_nonneg_left (hN₀ _ hN) (inv_nonneg.mpr hn.le)
    _ = scheduledTilt D.N := by
      rw [scheduledTilt, ← Real.rpow_neg_one, ← Real.rpow_add hn]
      norm_num

theorem positiveTerminalComparisonTwoLeafTraceTransferV2_of_deps :
    OrdinarySupportSlopeStatement → CommonRootWidthStatement → IntegratedCubeStatement →
      PositiveTerminalComparisonTwoLeafTraceTransferStatement := by
  intro hSlope hWidth hCube
  apply positiveTerminalComparisonTwoLeafTraceTransfer_of_physicalCubicBound
  intro β hβ
  have hb : 0 < β := zero_lt_one.trans hβ
  obtain ⟨CΔ, Ccdf, _, _, _, hCΔ, hCcdf, _, _, _, _, hWidth⟩ := hWidth β hβ
  obtain ⟨B, hB, hCube⟩ := hCube β Ccdf hb hCcdf
  obtain ⟨N₀, hFloor⟩ := stableInverseSize_le_floor β hβ
  let A := 1 + B + CΔ + B * (1 + 2 * CΔ)
  have hCΔ0 : 0 ≤ CΔ := zero_le_one.trans hCΔ
  have hA : 0 < A := by dsimp [A]; positivity
  have hAB : B * (1 + 2 * CΔ) ≤ A := by dsimp only [A]; linarith
  have hAL : B + CΔ ≤ A := by
    dsimp only [A]
    linarith [mul_nonneg hB.le (show 0 ≤ 1 + 2*CΔ by linarith)]
  refine ⟨A, hA, N₀, ?_⟩
  intro D hN hDβ h
  let K : Constants D.β :=
    ⟨D.β/4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      ⟨by positivity [D.positiveBeta], le_rfl⟩, by norm_num⟩
  let Δ := comparisonWidth D .ordinary CΔ CΔ
  let L := logSize D.N
  let Ω := rootWidthTerm β D.profile.val
  let W := 1 + Ω / D.s
  have ht := stableTimeRange D h
  have hOrd : Ordinary D := h.2.2.2.2
  have hSection : SectionFive D K .ordinary :=
    ⟨h.1, h.2.1, hOrd, ht.1, h.2.2.2.1.2, stableClockMass_ge_one D h⟩
  have hCmp := hWidth D K hDβ .ordinary hSection
  have hMoment : MomentComparison D Ccdf Δ := by
    refine ⟨⟨h.2.1, h.1, ht.1, ?_⟩, hCmp.1, fun q => hCmp.2.1.1 q q.property⟩
    intro q hq z
    exact (hSlope D h.1 ht.1 hOrd q hq z).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have hWhole : {q : Level | D.s ≤ cdf D q} = univ := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
  have hEstimate := (hCube D hDβ Δ hMoment .overlap).2 D.s D.floorRange.1
  rw [hWhole, Measure.restrict_univ, hDβ] at hEstimate
  change (∫ q, stablePhysicalCubic D q ∂freeMeasure D) ≤
    B * L ^ B * (1 + Δ / D.s) / clockMass D.N β D.ρ at hEstimate
  have hL : 1 ≤ L := le_add_of_nonneg_right
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N]))
  have hLc : 1 ≤ L ^ CΔ := Real.one_le_rpow hL hCΔ0
  have hLc0 : 0 ≤ L ^ CΔ := zero_le_one.trans hLc
  have hE : 0 ≤ scalarExcess β D.profile.val := by
    unfold scalarExcess
    rw [← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 D.profile.val)
  have hΩ : 0 ≤ Ω := le_min zero_le_one (Real.rpow_nonneg hE _)
  have hW : 1 ≤ W := le_add_of_nonneg_right (div_nonneg hΩ D.floorRange.1.le)
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hn : (D.N : ℝ)⁻¹ / D.s ≤ 1 :=
    (div_le_one D.floorRange.1).2 (hFloor D hN hDβ h)
  have hDelta : Δ / D.s ≤ 2 * CΔ * L ^ CΔ * W := by
    change CΔ * L ^ CΔ * (D.s + rootWidthTerm D.β D.profile.val + (D.N : ℝ)⁻¹) / D.s ≤ _
    rw [hDβ, mul_div_assoc, add_div, add_div, div_self D.floorRange.1.ne']
    exact (mul_le_mul_of_nonneg_left (show 1 + Ω / D.s + (D.N : ℝ)⁻¹ / D.s ≤ 2 * W by
      change W + _ ≤ _
      linarith) (mul_nonneg hCΔ0 hLc0)).trans_eq (by ring)
  have hDW : 1 + Δ / D.s ≤ (1 + 2*CΔ) * L ^ CΔ * W := by
    have hlc := one_le_mul_of_one_le_of_one_le hLc hW
    nlinarith only [hDelta, hlc]
  have hM : 0 ≤ clockMass D.N β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) ht.1.le)
  refine hEstimate.trans (div_le_div_of_nonneg_right ?_ hM)
  calc
    _ ≤ B * L ^ B * ((1 + 2*CΔ) * L ^ CΔ * W) :=
      mul_le_mul_of_nonneg_left hDW (by positivity)
    _ = (B * (1 + 2*CΔ)) * L ^ (B + CΔ) * W := by
      rw [Real.rpow_add (zero_lt_one.trans_le hL)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hAB (Real.rpow_le_rpow_of_exponent_le hL hAL)
        (Real.rpow_nonneg (zero_le_one.trans hL) _) hA.le) hW0

end SKUpper
