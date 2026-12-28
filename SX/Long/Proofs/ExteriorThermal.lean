module
public import SX.Long.Statements.ExteriorData
public import ULongLocalPrice
public import EnergyRoughThermal
public import UQGlobalThermal
public import UActualMoments

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.Long.Proofs
noncomputable section

private theorem thermal_one_le_logSize (N : ℕ) : 1 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (N : ℝ) by linarith)
  linarith

private theorem thermal_absorb_power {L a p C k : ℝ}
    (hL : 1 ≤ L) (ha : 0 ≤ a) (haC : a ≤ C) (hpk : p ≤ k) :
    a * L ^ p ≤ C * L ^ k := by
  have hpow : L ^ p ≤ L ^ k := Real.rpow_le_rpow_of_exponent_le hL hpk
  exact mul_le_mul haC hpow (Real.rpow_nonneg (zero_le_one.trans hL) _) (ha.trans haC)

private theorem thermal_rpow_two (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem thermal_neg_log_floor (D : SKUpper.Trial) (β : ℝ)
    (hβ : 1 < β) (hN : 2 ≤ D.N)
    (hfloor : D.s = SKUpper.scheduledFloor D.N β) :
    -Real.log D.s ≤ (1 + Real.log β) * SKUpper.logSize D.N := by
  have hNpos : (0 : ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hβpos : 0 < β := by linarith
  have hs : D.s = (D.N : ℝ) ^ (-(4 / 25 : ℝ)) / β := by
    rw [hfloor, SKUpper.scheduledFloor, SKUpper.scheduledTilt]
  have hlogEq : -Real.log D.s = Real.log β + (4 / 25 : ℝ) * Real.log (D.N : ℝ) := by
    rw [hs, Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' hβpos.ne',
      Real.log_rpow hNpos]
    ring
  have hL : 1 ≤ SKUpper.logSize D.N := thermal_one_le_logSize D.N
  have hlogN : Real.log (D.N : ℝ) ≤ SKUpper.logSize D.N := by
    unfold SKUpper.logSize
    have hNnonneg : 0 ≤ (D.N : ℝ) := Nat.cast_nonneg D.N
    have hcmp : Real.log (D.N : ℝ) ≤ Real.log (2 + (D.N : ℝ)) :=
      Real.log_le_log hNpos (by linarith)
    linarith
  have hlogN0 : 0 ≤ Real.log (D.N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ D.N by omega))
  have hlogβ0 : 0 ≤ Real.log β := Real.log_nonneg hβ.le
  have hβterm : Real.log β ≤ Real.log β * SKUpper.logSize D.N := by
    nlinarith [mul_nonneg hlogβ0 (show 0 ≤ SKUpper.logSize D.N - 1 by linarith)]
  rw [hlogEq]
  have hNterm : (4 / 25 : ℝ) * Real.log (D.N : ℝ) ≤
      (4 / 25 : ℝ) * SKUpper.logSize D.N :=
    mul_le_mul_of_nonneg_left hlogN (by norm_num)
  nlinarith [hβterm, hNterm]

public theorem ExteriorThermal : SKSharp.Long.Exterior.ThermalStatement := by
  unfold SKSharp.Long.Exterior.ThermalStatement SKSharp.Long.Across
  intro β hβ K R hR
  have hβpos : 0 < β := by linarith
  obtain ⟨T, hT, hLocalThermal⟩ := SKSharp.UpperFlank.long_thermal_restricted hβpos
  obtain ⟨Cth, hCth, hGlobalThermal⟩ := SKSharp.closedMomentInputs.thermal.2 β hβpos
  obtain ⟨Csqrt, hCsqrt, hRootThermal⟩ := SKSharp.Energy.sqrtThermal_rough hβpos
  let K0 := 1 + Real.log β
  let C := 1 + T + Cth + Csqrt * K0
  let k := max (max T Cth) 2
  have hK00 : 0 ≤ K0 := by
    dsimp [K0]
    exact add_nonneg zero_le_one (Real.log_nonneg hβ.le)
  have hK01 : 1 ≤ K0 := by
    dsimp [K0]
    linarith [Real.log_nonneg hβ.le]
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [hT.le, hCth.le, mul_nonneg hCsqrt.le hK00]
  have hTleC : T ≤ C := by
    dsimp [C]
    nlinarith [hT.le, hCth.le, mul_nonneg hCsqrt.le hK00]
  have hCthleC : Cth ≤ C := by
    dsimp [C]
    nlinarith [hT.le, hCth.le, mul_nonneg hCsqrt.le hK00]
  have hRootC : Csqrt * K0 ≤ C := by
    dsimp [C]
    nlinarith [hT.le, hCth.le, mul_nonneg hCsqrt.le hK00]
  have hTlek : T ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCthlek : Cth ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTwolek : 2 ≤ k := le_max_right _ _
  have hk : 0 ≤ k := le_trans (by norm_num : (0 : ℝ) ≤ 2) hTwolek
  refine ⟨C, k, hC, hk, Filter.Eventually.of_forall ?_⟩
  intro n d hdβ hdK hdR hdN t ht hSupport hScales
  have hDβ : d.D.β = β := d.hDB.trans hdβ
  have hMoment : MomentTrial d.D := d.moment.1
  have hN : 2 ≤ d.D.N := hMoment.1
  have hρ : 0 < d.D.ρ := hMoment.2.2.1
  have hfloor : d.D.s = SKUpper.scheduledFloor d.D.N β := by
    simpa [hdβ] using d.geo.floor_eq
  have hLogFloor := thermal_neg_log_floor d.D β hβ hN hfloor
  have hM : 0 < d.M := hScales.pos.1
  have hv : 0 < d.v := hScales.pos.2.1
  have hL : 1 ≤ SKUpper.logSize d.D.N := thermal_one_le_logSize d.D.N
  have hL0 : 0 ≤ SKUpper.logSize d.D.N := by linarith
  have htL : C * SKUpper.logSize d.D.N ^ k ≤ t := by
    simpa [hdN] using ht
  have hTL : T * SKUpper.logSize d.D.N ^ T ≤ t :=
    (thermal_absorb_power hL hT.le hTleC hTlek).trans htL
  have hCthL : Cth * SKUpper.logSize d.D.N ^ Cth ≤ t :=
    (thermal_absorb_power hL hCth.le hCthleC hCthlek).trans htL
  have hRootL : (Csqrt * K0) * SKUpper.logSize d.D.N ^ 2 ≤ t := by
    have habs := (thermal_absorb_power (p := 2) hL
      (mul_nonneg hCsqrt.le hK00) hRootC hTwolek).trans htL
    simpa only [thermal_rpow_two] using habs

  let μ : Measure Level := d.π.map Prod.snd
  have hμη : μ ≤ d.η := by simpa [μ] using hSupport.marginal
  have hηfree : d.η ≤ freeMeasure d.D :=
    d.geo.band.trans Measure.restrict_le_self
  have hμfree : μ ≤ freeMeasure d.D := hμη.trans hηfree
  let : IsFiniteMeasure (freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s
  let : IsFiniteMeasure d.π := hSupport.finite
  let : IsFiniteMeasure d.η := isFiniteMeasure_of_le _ hηfree
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμη

  have hSqMeas : Measurable (physicalThermalSquare d.D) :=
    SKSharp.Energy.physicalThermalSquare_measurable d.D hN hρ
  have hEtaSqInt : Integrable (physicalThermalSquare d.D) d.η :=
    SKSharp.Energy.physicalThermalSquare_integrable d.D hN hρ d.η
  have hFullSqInt : Integrable (physicalThermalSquare d.D) (freeMeasure d.D) :=
    SKSharp.Energy.physicalThermalSquare_integrable d.D hN hρ (freeMeasure d.D)
  have hFullRootInt : Integrable (fun q => Real.sqrt (physicalThermalSquare d.D q))
      (freeMeasure d.D) :=
    SKSharp.Energy.integrable_sqrt hFullSqInt
      (.of_forall fun q => (SKSharp.Energy.physicalThermalSquare_mem d.D q).1)
  have hOldSqMeas : Measurable (fun z : SKSharp.LongList =>
      physicalThermalSquare d.D z.2) := hSqMeas.comp measurable_snd
  have hOldSqInt : Integrable (fun z : SKSharp.LongList =>
      physicalThermalSquare d.D z.2) d.π := by
    refine Integrable.of_bound hOldSqMeas.aestronglyMeasurable 4 (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (SKSharp.Energy.physicalThermalSquare_mem d.D z.2).1]
    exact (SKSharp.Energy.physicalThermalSquare_mem d.D z.2).2
  have hOldRootMeas : Measurable (fun z : SKSharp.LongList =>
      Real.sqrt (physicalThermalSquare d.D z.2)) :=
    Real.continuous_sqrt.measurable.comp hOldSqMeas
  have hOldRootBound (z : SKSharp.LongList) :
      Real.sqrt (physicalThermalSquare d.D z.2) ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (SKSharp.Energy.physicalThermalSquare_mem d.D z.2).2
      _ = 2 := by norm_num
  have hOldRootInt : Integrable (fun z : SKSharp.LongList =>
      Real.sqrt (physicalThermalSquare d.D z.2)) d.π := by
    refine Integrable.of_bound hOldRootMeas.aestronglyMeasurable 2 (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hOldRootBound z

  have hMapSq : (∫ z : SKSharp.LongList, physicalThermalSquare d.D z.2 ∂d.π) =
      ∫ q, physicalThermalSquare d.D q ∂μ := by
    dsimp [μ]
    symm
    exact integral_map measurable_snd.aemeasurable hSqMeas.aestronglyMeasurable
  have hRootMeas : Measurable (fun q : Level => Real.sqrt (physicalThermalSquare d.D q)) :=
    Real.continuous_sqrt.measurable.comp hSqMeas
  have hMapRoot : (∫ z : SKSharp.LongList,
        Real.sqrt (physicalThermalSquare d.D z.2) ∂d.π) =
      ∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂μ := by
    dsimp [μ]
    symm
    exact integral_map measurable_snd.aemeasurable hRootMeas.aestronglyMeasurable

  have hBandPrice : (∫ q, physicalThermalSquare d.D q ∂d.η) ≤
      T * SKUpper.logSize d.D.N ^ T / (d.M * d.v) := by
    have hp := hLocalThermal d.D hDβ hMoment d.i d.η d.geo.band
    change (∫ q, physicalThermalSquare d.D q ∂d.η) ≤
      T * SKUpper.logSize d.D.N ^ T / (d.M * d.v) at hp
    exact hp
  have hOldSqPrice : (∫ z : SKSharp.LongList,
      physicalThermalSquare d.D z.2 ∂d.π) ≤ t / (d.M * d.v) := by
    calc
      _ = ∫ q, physicalThermalSquare d.D q ∂μ := hMapSq
      _ ≤ ∫ q, physicalThermalSquare d.D q ∂d.η :=
        integral_mono_measure hμη (.of_forall fun q =>
          (SKSharp.Energy.physicalThermalSquare_mem d.D q).1) hEtaSqInt
      _ ≤ T * SKUpper.logSize d.D.N ^ T / (d.M * d.v) := hBandPrice
      _ ≤ t / (d.M * d.v) :=
        div_le_div_of_nonneg_right hTL (mul_pos hM hv).le

  have hThermalAt := hGlobalThermal d.D hDβ hMoment
  let B := Cth * SKUpper.logSize d.D.N ^ Cth
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hPoint : ∀ q ∈ freeSupport d.D,
      physicalThermalSquare d.D q ≤
        B / (clockMass d.D.N d.D.β d.D.ρ * cdf d.D q ^ 2) := by
    intro q hq
    have hCombined := hThermalAt.1 q hq
    have hLong : 0 ≤ longitudinal d.D q :=
      integral_nonneg fun z => sq_nonneg (centeredScore d.D q z)
    have hsq : physicalThermalSquare d.D q ≤
        longitudinal d.D q + physicalThermalSquare d.D q := by linarith
    dsimp [B]
    exact hsq.trans hCombined
  have hFullSqPrice : (∫ q, physicalThermalSquare d.D q ∂freeMeasure d.D) ≤
      t / (d.M * d.D.s) := by
    have hp := SKSharp.UpperFlank.thermalSquare_full_price d.D hN hρ hB hPoint
    have hBlt : B ≤ t := by
      dsimp [B]
      exact hCthL
    calc
      _ ≤ B / (d.M * d.D.s) := by
        simpa [SKSharp.Long.Row.M] using hp
      _ ≤ t / (d.M * d.D.s) :=
        div_le_div_of_nonneg_right hBlt (mul_pos hM d.D.floorRange.1).le

  have hLogCoeff : -Real.log d.D.s ≤ K0 * SKUpper.logSize d.D.N := by
    simpa [K0] using hLogFloor
  have hRootNumerator : Csqrt * SKUpper.logSize d.D.N * (-Real.log d.D.s) ≤
      (Csqrt * K0) * SKUpper.logSize d.D.N ^ 2 := by
    calc
      _ ≤ Csqrt * SKUpper.logSize d.D.N * (K0 * SKUpper.logSize d.D.N) :=
        mul_le_mul_of_nonneg_left hLogCoeff (mul_nonneg hCsqrt.le hL0)
      _ = (Csqrt * K0) * SKUpper.logSize d.D.N ^ 2 := by ring
  have hOldRootPrice : (∫ z : SKSharp.LongList,
      Real.sqrt (physicalThermalSquare d.D z.2) ∂d.π) ≤ t / Real.sqrt d.M := by
    have hp := hRootThermal d.D hDβ hMoment μ hμfree
    have hnum : Csqrt * SKUpper.logSize d.D.N * (-Real.log d.D.s) ≤ t :=
      hRootNumerator.trans hRootL
    calc
      _ = ∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂μ := hMapRoot
      _ ≤ Csqrt * SKUpper.logSize d.D.N * (-Real.log d.D.s) /
          Real.sqrt (clockMass d.D.N d.D.β d.D.ρ) := hp
      _ ≤ t / Real.sqrt d.M := by
        exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  have hFullRootPrice : (∫ q, Real.sqrt (physicalThermalSquare d.D q) ∂freeMeasure d.D) ≤
      t / Real.sqrt d.M := by
    have hp := hRootThermal d.D hDβ hMoment (freeMeasure d.D) le_rfl
    have hnum : Csqrt * SKUpper.logSize d.D.N * (-Real.log d.D.s) ≤ t :=
      hRootNumerator.trans hRootL
    calc
      _ ≤ Csqrt * SKUpper.logSize d.D.N * (-Real.log d.D.s) /
          Real.sqrt (clockMass d.D.N d.D.β d.D.ρ) := hp
      _ ≤ t / Real.sqrt d.M := by
        exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

  exact ⟨⟨hOldSqInt, hOldSqPrice, hOldRootInt, hOldRootPrice⟩,
    ⟨hFullSqInt, hFullSqPrice, hFullRootInt, hFullRootPrice⟩⟩

end
end SKSharp.Long.Proofs
