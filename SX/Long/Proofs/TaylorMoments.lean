module
public import SX.Long.Statements.TaylorBasic
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import SKUpper.Assemblies.VI.HardPhysicalTraceV3
import Batteries.Tactic.OpenPrivate

open private measurable_momentPower momentPower_bounds from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp.Long.Proofs
noncomputable section

private theorem one_le_logSize_aux (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 + (N:ℝ) by linarith)]

private theorem absorb_pow_aux {L a C k : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (haC : a ≤ C) (hak : a ≤ k) :
    a * L ^ a ≤ C * L ^ k := by
  have h1 : L ^ a ≤ L ^ k := Real.rpow_le_rpow_of_exponent_le hL hak
  have h0 : 0 ≤ L ^ a := Real.rpow_nonneg (zero_le_one.trans hL) a
  exact mul_le_mul haC h1 h0 (ha.trans haC)

private theorem scale_bound_aux {A t Δ v M : ℝ} (hA : A ≤ t) (hX : 0 ≤ 1 + Δ / v) (hM : 0 < M) :
    A * (1 + Δ / v) / M ≤ t * (1 + Δ / v) / M :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hX) hM.le

private theorem integrable_moment_aux (D : Trial) (test : MomentTest) (k : ℕ)
    [IsFiniteMeasure (freeMeasure D)] :
    Integrable (fun q => momentPower D q test k) (freeMeasure D) :=
  (integrable_const ((2:ℝ)^k)).mono' (measurable_momentPower D test k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (momentPower_bounds D q test k).1]
      exact (momentPower_bounds D q test k).2)

public theorem TaylorMoments : SKSharp.Long.Taylor.MomentsStatement := by
  unfold SKSharp.Long.Taylor.MomentsStatement SKSharp.Long.Across
  intro β hβ K R hR
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨T, hT, hTherm⟩ := SKSharp.UpperFlank.long_thermal_restricted hβ0
  obtain ⟨C₃, hC₃, hCube⟩ := SKSharp.closedMomentInputs.cube β R hβ0 hR
  obtain ⟨C₄, hC₄, hFourth⟩ := SKSharp.closedMomentInputs.fourth β R R hβ0 hR hR0
  refine ⟨1 + T + C₃ + C₄, T + C₃ + C₄, by linarith, by linarith,
    Filter.Eventually.of_forall ?_⟩
  intro n d hdβ _ hRd hN t ht hb
  subst hN
  have hL : 1 ≤ logSize d.D.N := one_le_logSize_aux d.D.N
  have hDβ : d.D.β = β := d.hDB.trans hdβ
  have hmom : MomentComparison d.D R d.Δ := by
    have h := d.moment
    rw [hRd] at h
    exact h
  have hfloor : d.Δ ^ 2 / d.D.s ≤ R * logSize d.D.N ^ R := by
    have h := d.floorBound
    rw [hRd] at h
    exact h
  have hΔ : 0 ≤ d.Δ := le_trans (inv_nonneg.mpr (Nat.cast_nonneg _)) hmom.2.1
  have hM : 0 < d.M := hb.signs.1
  have hv : 0 < d.v := hb.signs.2.1

  have hTL : T * logSize d.D.N ^ T ≤ t :=
    (absorb_pow_aux (C := 1 + T + C₃ + C₄) (k := T + C₃ + C₄) hL hT.le
      (by linarith) (by linarith)).trans ht
  have hC₃L : C₃ * logSize d.D.N ^ C₃ ≤ t :=
    (absorb_pow_aux (C := 1 + T + C₃ + C₄) (k := T + C₃ + C₄) hL hC₃.le
      (by linarith) (by linarith)).trans ht
  have hC₄L : C₄ * logSize d.D.N ^ C₄ ≤ t :=
    (absorb_pow_aux (C := 1 + T + C₃ + C₄) (k := T + C₃ + C₄) hL hC₄.le
      (by linarith) (by linarith)).trans ht

  have hρ : 0 < d.D.ρ := hmom.1.2.2.1
  have hTrace := physicalTraceDecompositionV3 d.D hρ
  have hband : d.η ≤ (freeMeasure d.D).restrict (cdfBand d.D d.i) := d.geo.band
  have hThInt : Integrable (physicalThermalSquare d.D) d.η :=
    hTrace.thermalIntegrable.mono_measure (hband.trans Measure.restrict_le_self)
  have hThBound := hTherm d.D hDβ hmom.1 d.i d.η hband
  have hMv : 0 < d.M * d.v := mul_pos hM hv
  have hTh : (∫ p, physicalThermalSquare d.D p ∂d.η) ≤ t / (d.M * d.v) :=
    hThBound.trans (div_le_div_of_nonneg_right hTL hMv.le)

  have hcubeD := hCube d.D hDβ d.Δ hmom MomentTest.overlap
  have hXj : ∀ j : ℕ, 0 ≤ 1 + d.Δ / bandValue d.D.s j := fun j =>
    add_nonneg zero_le_one (div_nonneg hΔ (Geometry.bandValue_pos d.D j).le)
  have hXw : ∀ w : ℝ, 0 < w → 0 ≤ 1 + d.Δ / w := fun w hw =>
    add_nonneg zero_le_one (div_nonneg hΔ hw.le)

  have hF4 : (∫ q, momentPower d.D q MomentTest.overlap 4 ∂freeMeasure d.D) ≤ t / d.M :=
    (hFourth d.D hDβ d.Δ hmom hfloor MomentTest.overlap).trans
      (div_le_div_of_nonneg_right hC₄L hM.le)
  have : IsFiniteMeasure (freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hint4 : Integrable (fun q => momentPower d.D q MomentTest.overlap 4) (freeMeasure d.D) :=
    integrable_moment_aux d.D MomentTest.overlap 4
  have hvar : 0 ≤ integratedVariance d.D d.η :=
    integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
  have hbound : ∀ k : ℕ, Measurable (fun q => momentPower d.D q MomentTest.overlap k) ∧
      ∀ p, 0 ≤ momentPower d.D p MomentTest.overlap k ∧
        momentPower d.D p MomentTest.overlap k ≤ 2 ^ k := fun k =>
    ⟨measurable_momentPower d.D MomentTest.overlap k, fun p => momentPower_bounds d.D p MomentTest.overlap k⟩
  have hcube : ∀ i : ℕ,
      (∫ x in cdfBand d.D i, momentPower d.D x MomentTest.overlap 3 ∂freeMeasure d.D) ≤
        t * (1 + d.Δ / bandValue d.D.s i) / d.M := fun i =>
    (hcubeD.1 i).trans (scale_bound_aux hC₃L (hXj i) hM)
  have hupper : ∀ w : ℝ, 0 < w →
      (∫ x in {u : Level | w ≤ cdf d.D u}, momentPower d.D x MomentTest.overlap 3 ∂freeMeasure d.D) ≤
        t * (1 + d.Δ / w) / d.M := fun w hw =>
    (hcubeD.2 w hw).trans (scale_bound_aux hC₃L (hXw w hw) hM)
  exact ⟨hvar, ⟨hThInt, hTh⟩, hbound, hcube, hupper, ⟨hint4, hF4⟩⟩

end
end SKSharp.Long.Proofs
