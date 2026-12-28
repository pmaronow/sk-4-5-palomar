module
public import SKUpper.Statements.VI.HardPhysicalOperatorsV3
public import SKUpper.Statements.I.HardTrialBudget
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.II.BandThermalTraceLogSquared
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

structure PhysicalTraceDecompositionOnV3 (D : Trial) : Prop where
  varianceIntegrable : Integrable (varianceIntegrand D) (freeMeasure D)
  thermalIntegrable : Integrable (thermalSquare D) (freeMeasure D)
  mismatchIntegrable : Integrable (fun q : Level => (expectedSelfOverlap D q - (q : ℝ))^2) (freeMeasure D)
  combinedThermalIntegrable : Integrable (fun q => longitudinal D q + physicalThermalSquare D q) (freeMeasure D)
  defect_eq : defect D = integratedVariance D (freeMeasure D) +
    (∫ q, thermalSquare D q ∂freeMeasure D) +
    (∫ q : Level, (expectedSelfOverlap D q - (q : ℝ))^2 ∂freeMeasure D)

def HardPhysicalTraceDecompositionV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β), SectionFive D K .hard → PhysicalTraceDecompositionOnV3 D

theorem hardPhysicalMomentProducerV3_of_deps
    (trace : HardPhysicalTraceDecompositionV3Statement)
    (budget : HardTrialBudgetStatement) (slope : PenalizedSlopeSupportSlopeStatement)
    (thermal : BandThermalTraceLogSquaredStatement) (clock : VarianceMapTransportStatement) :
    HardPhysicalMomentProducerV3Statement := by
  intro β K hβ
  obtain ⟨_, _, budgetAt⟩ := budget β hβ
  obtain ⟨A, hA, thermalAt⟩ := thermal.2 β (zero_lt_one.trans hβ)
  let C := max 2 A
  have hC : 0 < C := hA.trans_le (le_max_right 2 A)
  refine ⟨C, hC, 0, ?_⟩
  intro D htemp _ standing μ against
  let K' : Constants D.β := htemp.symm ▸ K
  have hρ : 0 < D.ρ :=
    (pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _) 2).trans_le standing.2.2.2.1.1
  have hwindow : HardWindow D K' := ⟨standing.2.2.1, against.1, standing.2.2.2.1⟩
  have support := (slope D (hardCenter (atProfile D μ)) against.2.2).2
  have hMoment : MomentTrial D := ⟨standing.2.1, standing.1, hρ, support⟩
  obtain ⟨varInt, thermInt, mismatchInt, combinedInt, identity⟩ := trace D K' standing
  obtain ⟨_, mismatch, _⟩ := budgetAt D K' μ htemp hwindow against
  have hclock := (clock D K' .hard standing).2
  have hfloor (q : Level) : D.s ≤ cdf D q :=
    QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
  have hUpper : {q : Level | D.s ≤ cdf D q} = univ := eq_univ_of_forall hfloor
  have htherm := (thermalAt D htemp hMoment).2 D.s D.floorRange.1
  rw [hUpper, Measure.restrict_univ] at htherm
  have hPrice : (∫ q, thermalSquare D q ∂freeMeasure D) ≤
      A * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * D.s) := by
    refine (integral_mono thermInt combinedInt ?_).trans htherm
    intro q
    have hLong : 0 ≤ longitudinal D q := integral_nonneg (fun _ => sq_nonneg _)
    exact le_add_of_nonneg_left hLong
  have hL : 1 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith [Nat.cast_nonneg (α := ℝ) D.N])]
  have hRaise : A * logSize D.N^2 ≤ C * logSize D.N^C := by
    have hPow := Real.rpow_le_rpow_of_exponent_le hL (le_max_left (2 : ℝ) A)
    have hPow' : logSize D.N ^ (2 : ℕ) ≤ logSize D.N^C := by simpa using hPow
    exact mul_le_mul (le_max_right _ _) hPow' (by positivity) hC.le
  have hM : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg D.N) (mul_nonneg (sq_nonneg _) hρ.le)
  refine ⟨varInt, thermInt, mismatchInt, identity, ?_,
    mul_le_mul_of_nonneg_left mismatch hρ.le, fun q => (hclock.1 q).1,
    fun p q hp _ => by simpa only [abs_sub_comm] using support p hp q⟩
  calc
    _ ≤ D.ρ * (A * logSize D.N^2 / (clockMass D.N D.β D.ρ * D.s)) :=
      mul_le_mul_of_nonneg_left hPrice hρ.le
    _ = (A * logSize D.N^2) * (D.ρ / (clockMass D.N D.β D.ρ * D.s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRaise (div_nonneg hρ.le (mul_nonneg hM D.floorRange.1.le))

end SKUpper
