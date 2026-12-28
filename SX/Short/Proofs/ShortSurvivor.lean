module
public import SX.Short.Statements.Readout
import UEarlyCutAssembly
import UNativeLongKeep
import UActualHeightGeometry
import UActualNearGeometry
import UNearMaskReceipts
import UNativeNearCut
import UEarlyLongRows

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open UpperFlank BudgetScale

private theorem hardStart_nonneg_s (N : ℕ) : 0 ≤ hardStart N := by
  unfold hardStart
  positivity

private theorem hardStart_pos_s {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 < hardStart x.D.N := by
  rcases (hardStart_nonneg_s x.D.N).lt_or_eq with h | h
  · exact h
  · have hA : 16 ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
    rw [← h, div_zero] at hA
    norm_num at hA

private theorem rho_pos_s {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.D.ρ := by
  have hpos := hardStart_pos_s x
  have h16 : 0 < x.D.ρ / hardStart x.D.N := lt_of_lt_of_le (by norm_num) x.geometry.1
  exact (div_pos_iff_of_pos_right hpos).1 h16

public theorem ShortSurvivor : SKSharp.ShortSurvivorStatement := by
  intro s n x
  have hNn : x.D.N = n := x.time.1
  have hN : 2 ≤ x.D.N := by
    rw [hNn]
    exact x.size
  have hN0 : 0 < x.D.N := by omega
  have hβ : x.D.β = s.β := x.time.2.1
  have hρ : 0 < x.D.ρ := rho_pos_s x
  have hA : 16 ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
  have hAp : 0 < x.D.ρ / hardStart x.D.N := by linarith
  have hr : 0 < radius x.D.N := radius_pos hN0
  have hb0 : 0 < nativeNearHeight x.D :=
    mul_pos hr (Real.rpow_pos_of_pos hAp _)
  have hv : 0 < bandValue x.D.s x.i := Geometry.bandValue_pos x.D x.i
  obtain ⟨C, hC, geom⟩ := SKSharp.actualNearGeometry SKSharp.actualCurvature s.beta s.K
  have hAtom : ∀ q : Level, freeMeasure x.D {q} = 0 := x.near.2.2.2.1
  obtain ⟨hNear, hGeo⟩ := geom x.D hβ hN x.geometry.2.1 x.geometry.2.2.1 hAtom x.i
  have clock := x.geometry.2.1
  have hφ : Measurable (varianceMap x.D) := clock.2.2.2.2.1.monotone.measurable
  have hIset : MeasurableSet (physicalInterior : Set Level) :=
    measurable_subtype_coe measurableSet_Ioo
  have hMset : MeasurableSet (hardNear x.D x.i s.K.far ∩ physicalInterior) :=
    (hardNear_measurable clock x.i s.K.far).inter hIset
  obtain ⟨hCurvSet, hCurvBound⟩ := curvatureSelection_receipt hC hb0 hNear
  obtain ⟨parts, hUnion, hParts, _, _, _, hGap⟩ :=
    actualHeightGeometry hb0 hρ hv hC hNear.1 hGeo
  have hSigSet : MeasurableSet (signedHeightTest x.D (scalarNearBand x.D x.i s.K.far)
      (nativeNearHeight x.D) x.D.ρ) := by
    rw [← hUnion]
    exact MeasurableSet.biUnion (List.finite_toSet _).countable fun V hV => (hParts V hV).1
  have hNativeSet : MeasurableSet (nativeNearDeleted x.D x.i s.K.far) :=
    (hφ (hCurvSet.union hSigSet)).inter hIset
  have hS : MeasurableSet (earlyLongKeep x.D x.i s.K.far s.C) :=
    ((hMset.diff hNativeSet).inter Measure.isClosed_support.measurableSet).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have hSurvive : ∀ q ∈ earlyLongKeep x.D x.i s.K.far s.C,
      |rightCurvature x.D (varianceMap x.D q)| ≤ 2*nativeNearHeight x.D ∧
      |imageMultiplier x.D (varianceMap x.D q) - 1| ≤ x.D.ρ/4 := by
    intro q hq
    have hq1 : q ∈ nativeNearRetained x.D x.i s.K.far := hq.1.1
    have hqh : q ∈ hardNear x.D x.i s.K.far := hq1.1.1
    have hqp : q ∈ physicalInterior := hq1.1.2
    have hqd : q ∉ nativeNearDeleted x.D x.i s.K.far := hq1.2
    have hCord : varianceMap x.D q ∈ scalarNearBand x.D x.i s.K.far \
        (curvatureSelection x.D (scalarNearBand x.D x.i s.K.far) (nativeNearHeight x.D) ∪
          signedHeightTest x.D (scalarNearBand x.D x.i s.K.far) (nativeNearHeight x.D) x.D.ρ) :=
      ⟨⟨q, hqh, rfl⟩, fun h => hqd ⟨h, hqp⟩⟩
    exact ⟨hCurvBound _ ⟨hCord.1, fun h => hCord.2 (Or.inl h)⟩, hGap _ hCord⟩
  have hAE : ∀ᵐ q ∂(earlyLongBand x.O x.D s.top s.C x.i s.K.far x.U),
      q ∈ earlyLongKeep x.D x.i s.K.far s.C := ae_restrict_mem hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((0:ℕ):ℝ) ≤ (2*(s.Cv+1))*ell x.D.N
    rw [Nat.cast_zero]
    exact mul_nonneg (by linarith [s.cv]) (by linarith [ell_ge_one hN0])
  · exact Measure.restrict_le_self
  · exact (mul_pos two_pos hb0).le
  · show 2*nativeNearHeight x.D ≤
      (9/4)*radius x.D.N*(x.D.ρ/hardStart x.D.N)^(49/50:ℝ)*(2:ℝ)^(0:ℕ)
    have e : (9/4)*radius x.D.N*(x.D.ρ/hardStart x.D.N)^(49/50:ℝ) =
        (9/4)*nativeNearHeight x.D := by
      unfold nativeNearHeight
      ring
    rw [pow_zero, mul_one, e]
    linarith
  · filter_upwards [hAE] with q hq
    exact (hSurvive q hq).1
  · filter_upwards [hAE] with q hq
    show |imageMultiplier x.D (varianceMap x.D q) - 1| ≤ x.D.ρ*((2:ℝ)^(0:ℕ))^2
    rw [show ((2:ℝ)^(0:ℕ))^2 = 1 by norm_num, mul_one]
    linarith [(hSurvive q hq).2, hρ]

end SKSharp.Short.Proofs
