module
public import SKUpper.Statements.I.MiddleTrialConstruction
public import SKUpper.Statements.I.TwoSecantBudget

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

private theorem scheduledTilt_pow_five (N : ℕ) :
    scheduledTilt N ^ 5 = pressureBudget N := by
  unfold scheduledTilt pressureBudget endpointWidth
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    ((N : ℝ) ^ (-(4 / 25 : ℝ))) ^ 5 =
        (N : ℝ) ^ ((-(4 / 25 : ℝ)) * (5 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
          norm_num
    _ = (N : ℝ) ^ ((-(1 / 5 : ℝ)) * (4 : ℝ)) := by congr 1 <;> ring
    _ = ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
          norm_num

private theorem pressureBudget_eq_rpow (N : ℕ) :
    pressureBudget N = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
  unfold pressureBudget endpointWidth
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 4 =
        (N : ℝ) ^ ((-(1 / 5 : ℝ)) * (4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
          norm_num
    _ = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by congr 1 <;> ring

private theorem rampWeight_sq_le_inv (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    (rampWeight N) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hweight : rampWeight N ≤ (N : ℝ)⁻¹ := by
    unfold rampWeight
    have h := Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-(3 : ℝ)) ≤ -1)
    simpa [Real.rpow_neg_one] using h
  have hweight0 : 0 ≤ rampWeight N := by
    unfold rampWeight
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hNat : 1 ≤ N := by exact_mod_cast hN
  have hNatpos : 0 < N := by omega
  have hinv1 : (N : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by exact_mod_cast hNatpos)]
    exact_mod_cast hNat
  have hweight1 : rampWeight N ≤ 1 := hweight.trans hinv1
  calc
    rampWeight N ^ 2 ≤ rampWeight N := by nlinarith [mul_nonneg hweight0 (sub_nonneg.mpr hweight1)]
    _ ≤ (N : ℝ)⁻¹ := hweight

private theorem middleTrialDefectBudget_of_deps :
    MiddleTrialCoreStatement → TwoSecantBudgetStatement → MiddleTrialDefectBudgetStatement := by
  intro hcore hsecants β hβ
  rcases hsecants.2.1 β hβ with ⟨Cr, hCr, hright⟩
  have hK0 : 0 ≤ β ^ 2 := sq_nonneg β
  rcases hsecants.2.2 β (β ^ 2) hβ hK0 with ⟨Cu, hCu, huniform⟩
  refine ⟨Cr + Cu + β ^ 2 + 10, by positivity, ?_⟩
  intro D K hDβ hKdef hwindow hmiddle
  have hstanding : Standing K D.N := hwindow.1
  rcases hwindow.1 with ⟨hN2, htimepos, htimehard, hhardmid, hmidstable, hstable, htilt, hfloorpos,
      hfloor, hsize, hpow, hinvfloor⟩
  have hNpos : 0 < (D.N : ℝ) := by exact_mod_cast (show 0 < D.N by omega)
  have hNone : 1 ≤ (D.N : ℝ) := by exact_mod_cast (show 1 ≤ D.N by omega)
  have hrho : 0 < D.ρ := by
    have hleft : hardStart D.N < D.ρ := lt_of_lt_of_le hhardmid hwindow.2.2.1
    have hpw : 0 < endpointWidth D.N := by
      unfold endpointWidth
      exact Real.rpow_pos_of_pos hNpos _
    unfold hardStart at hleft
    nlinarith [sq_pos_of_pos hpw]
  have hrhole : D.ρ ≤ 1 := D.timeRange.2
  have hrhohalf : D.ρ ≤ 1 / 2 := hwindow.2.2.2.trans hstable
  have hsched : D.s = scheduledFloor D.N D.β := hmiddle.1
  rcases hmiddle.2 with ⟨μ, hordinary, hpenalized⟩
  have hranknonneg : 0 ≤ rankDistanceSq D.s (canonicalFreeRank D)
      (middleCenter (atProfile D μ)) := by
    unfold rankDistanceSq
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hfixed := hcore.2.2 D K μ (hDβ ▸ hβ) hwindow hordinary hpenalized
  let b : ℝ := rampWeight D.N
  have hb0 : 0 ≤ b := by dsimp [b, rampWeight]; positivity
  have hspeed : 0 < fieldSpeed D.β D.ρ := by
    unfold fieldSpeed
    exact mul_pos (sq_pos_of_pos (hDβ ▸ lt_trans (by norm_num) hβ)) hrho
  have hobj : trialObjectiveExcess D ≤ fieldSpeed D.β D.ρ / 4 * b ^ 2 := by
    have hsum := hfixed.1.2.1
    have hcoef : 4 / fieldSpeed D.β D.ρ * trialObjectiveExcess D ≤ b ^ 2 := by
      dsimp [b]
      nlinarith [hsum, hranknonneg]
    calc
      trialObjectiveExcess D =
          (fieldSpeed D.β D.ρ / 4) *
            (4 / fieldSpeed D.β D.ρ * trialObjectiveExcess D) := by
              field_simp [ne_of_gt hspeed]
      _ ≤ fieldSpeed D.β D.ρ / 4 * b ^ 2 :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
  have hallow : ObjectiveAllowance D b := ⟨hb0, hobj⟩
  have hrightD := hright D K b hDβ hstanding hsched (by simpa [b] using hrho) hallow
  have hNinv_le_pressure : (D.N : ℝ)⁻¹ ≤ pressureBudget D.N := by
    rw [pressureBudget_eq_rpow]
    have hpowle := Real.rpow_le_rpow_of_exponent_le hNone
      (by norm_num : (-1 : ℝ) ≤ -(4 / 5 : ℝ))
    simpa [Real.rpow_neg_one] using hpowle
  have hpressure : 0 < pressureBudget D.N := by
    unfold pressureBudget endpointWidth
    positivity
  have hpressure_rho : pressureBudget D.N ≤ pressureBudget D.N / D.ρ := by
    apply (le_div_iff₀ hrho).2
    nlinarith [hpressure, hrhole]
  have hpad_le_pressure : (D.N : ℝ)⁻¹ ^ 2 ≤ pressureBudget D.N := by
    have hinv_nonneg : 0 ≤ (D.N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
    have hinv_le_one : (D.N : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hNpos]
      exact_mod_cast hNone
    calc
      (D.N : ℝ)⁻¹ ^ 2 ≤ (D.N : ℝ)⁻¹ := by nlinarith
      _ ≤ pressureBudget D.N := hNinv_le_pressure
  have hb_sq_le_inv : b ^ 2 ≤ (D.N : ℝ)⁻¹ := by
    simpa [b] using rampWeight_sq_le_inv D.N hNone
  have hb_sq_le_pressure : b ^ 2 ≤ pressureBudget D.N := hb_sq_le_inv.trans hNinv_le_pressure
  have hs5_le_pressure : D.s ^ 5 ≤ pressureBudget D.N := by
    rw [hsched, scheduledFloor, div_pow]
    have htilt_nonneg : 0 ≤ scheduledTilt D.N ^ 5 := by
      have hbase0 : 0 ≤ (D.N : ℝ) ^ (-(4 / 25 : ℝ)) :=
        Real.rpow_nonneg hNpos.le _
      simpa [scheduledTilt] using pow_nonneg hbase0 5
    have hbeta5 : 1 ≤ β ^ 5 := one_le_pow₀ (le_of_lt hβ)
    have hbeta5D : 1 ≤ D.β ^ 5 := by rw [hDβ]; exact hbeta5
    calc
      scheduledTilt D.N ^ 5 / D.β ^ 5 ≤ scheduledTilt D.N ^ 5 := by
        exact div_le_self htilt_nonneg hbeta5D
      _ = pressureBudget D.N := scheduledTilt_pow_five D.N
  have hs5_le_prho : D.s ^ 5 ≤ pressureBudget D.N / D.ρ := hs5_le_pressure.trans hpressure_rho
  have hpad_le_prho : (D.N : ℝ)⁻¹ ^ 2 ≤ pressureBudget D.N / D.ρ := hpad_le_pressure.trans hpressure_rho
  have hb_sq_le_prho : b ^ 2 ≤ pressureBudget D.N / D.ρ := hb_sq_le_pressure.trans hpressure_rho
  have hβDpos : 0 < D.β := hDβ ▸ lt_trans (by norm_num) hβ
  have hclock : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    positivity
  have hclock_gt_one : 1 < clockMass D.N D.β D.ρ := by
    have hden : 0 < (D.N : ℝ) * D.β ^ 2 := mul_pos hNpos (sq_pos_of_pos hβDpos)
    have hrecip : ((D.N : ℝ) * D.β ^ 2)⁻¹ < D.ρ := by
      have hlt := htimehard.trans (lt_of_lt_of_le hhardmid hwindow.2.2.1)
      simpa [firstTime] using hlt
    have hh : 1 < D.ρ * ((D.N : ℝ) * D.β ^ 2) :=
      (inv_lt_iff_one_lt_mul₀ hden).1 hrecip
    simpa [clockMass, fieldSpeed, hDβ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hclock_le : clockMass D.N D.β D.ρ ≤ (D.N : ℝ) * D.β ^ 2 := by
    unfold clockMass fieldSpeed
    have hinner : D.β ^ 2 * D.ρ ≤ D.β ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hrhole (sq_nonneg D.β)
    exact mul_le_mul_of_nonneg_left hinner hNpos.le
  have hclock_rpow : clockMass D.N D.β D.ρ ^ (-(2 / 3 : ℝ)) ≥
      (clockMass D.N D.β D.ρ)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hclock_gt_one)
      (by norm_num : (-1 : ℝ) ≤ -(2 / 3 : ℝ))
    simpa [Real.rpow_neg_one] using h
  have hrecip_compare : ((D.N : ℝ) * D.β ^ 2)⁻¹ ≤ (clockMass D.N D.β D.ρ)⁻¹ :=
    (inv_le_inv₀ (by positivity) hclock).2 hclock_le
  have hbase : (D.N : ℝ)⁻¹ ≤ D.β ^ 2 * baseDefect D.N D.β D.ρ := by
    unfold baseDefect
    calc
      (D.N : ℝ)⁻¹ = D.β ^ 2 * ((D.N : ℝ) * D.β ^ 2)⁻¹ := by field_simp
      _ ≤ D.β ^ 2 * (clockMass D.N D.β D.ρ)⁻¹ := mul_le_mul_of_nonneg_left hrecip_compare (sq_nonneg D.β)
      _ ≤ D.β ^ 2 * clockMass D.N D.β D.ρ ^ (-(2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hclock_rpow (sq_nonneg D.β)
  have hbase_b : b ^ 2 ≤ β ^ 2 * baseDefect D.N β D.ρ := by
    simpa [hDβ] using hb_sq_le_inv.trans hbase
  have hfullwindow : D.ρ ∈ Icc (hardStart D.N) (stableStart D.N) :=
    ⟨(lt_of_lt_of_le hhardmid hwindow.2.2.1).le, hwindow.2.2.2⟩
  have hunifPair := huniform D K b hDβ hstanding hsched hfullwindow hallow
  rcases hunifPair with ⟨_, hunif⟩
  have huniform_bound : scalarExcess β D.profile.val + paddedDefect D ≤ Cu * baseDefect D.N β D.ρ :=
    hunif hbase_b
  have hdef_le_pad : defect D ≤ paddedDefect D := by
    unfold paddedDefect
    linarith [sq_nonneg ((D.N : ℝ)⁻¹)]
  have hscalar_def : scalarExcess β D.profile.val + defect D ≤ Cu * baseDefect D.N β D.ρ := by
    calc
      scalarExcess β D.profile.val + defect D ≤ scalarExcess β D.profile.val + paddedDefect D :=
        add_le_add (le_refl _) hdef_le_pad
      _ ≤ Cu * baseDefect D.N β D.ρ := huniform_bound
  have hExactFirst : ∀ (ht : D.ρ / 2 ∈ Icc (0 : ℝ) 1) (ν : Profile D.s),
      Ordinary (atProfile (atFieldTime D (D.ρ / 2) ht) ν) →
      defect D ≤ defect (atProfile (atFieldTime D (D.ρ / 2) ht) ν) + 2 * b ^ 2 := by
    intro ht ν hord
    exact hsecants.1 D b ht ν (by constructor <;> linarith [hrho, hrhole]) hallow hord
  have hExact : ExactTrialBudget D b (Cr + Cu + β ^ 2 + 10) := by
    constructor
    · intro ht ν hord
      exact hExactFirst ht ν hord
    · have hCge : Cr ≤ Cr + Cu + β ^ 2 + 10 := by linarith [hCu, sq_nonneg β]
      have hs5nonneg : 0 ≤ D.s ^ 5 := pow_nonneg (le_of_lt D.floorRange.1) 5
      have hcoeff : Cr * D.s ^ 5 ≤ (Cr + Cu + β ^ 2 + 10) * D.s ^ 5 :=
        mul_le_mul_of_nonneg_right hCge hs5nonneg
      calc
        scalarExcess D.β D.profile.val ≤ Cr * D.s ^ 5 +
            D.β ^ 2 / 4 * (D.ρ * b ^ 2 + (1 - D.ρ) * defect D) := hrightD
        _ ≤ (Cr + Cu + β ^ 2 + 10) * D.s ^ 5 +
            D.β ^ 2 / 4 * (D.ρ * b ^ 2 + (1 - D.ρ) * defect D) :=
          add_le_add hcoeff (le_refl _)
  have hscalar_final : scalarExcess β D.profile.val + defect D ≤
      (Cr + Cu + β ^ 2 + 10) * baseDefect D.N β D.ρ := by
    have hCge : Cu ≤ Cr + Cu + β ^ 2 + 10 := by linarith [hCr, sq_nonneg β]
    have hbaseNonneg : 0 ≤ baseDefect D.N β D.ρ := by
      unfold baseDefect
      rw [← hDβ]
      exact Real.rpow_nonneg hclock.le _
    exact hscalar_def.trans (mul_le_mul_of_nonneg_right hCge hbaseNonneg)
  have hdefnonneg : 0 ≤ defect D := by
    unfold defect
    exact QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D)
  have hrho_nonneg : 0 ≤ D.ρ := le_of_lt hrho
  have hbudget : scalarExcess β D.profile.val + paddedDefect D + D.s ^ 5 + b ^ 2 ≤
      (Cr + Cu + β ^ 2 + 10) * (pressureBudget D.N / D.ρ + defect D) := by
    have hrho_b : D.ρ * b ^ 2 ≤ pressureBudget D.N / D.ρ := by
      calc
        D.ρ * b ^ 2 ≤ b ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right hrhole (sq_nonneg b)
        _ ≤ pressureBudget D.N / D.ρ := hb_sq_le_prho
    have hcoef : 0 ≤ β ^ 2 / 4 := by positivity
    let P := pressureBudget D.N / D.ρ
    have hterm : β ^ 2 / 4 * (D.ρ * b ^ 2) +
        (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2 ≤
        (β ^ 2 / 4 + 3) * P := by
      have hmul := mul_le_mul_of_nonneg_left hrho_b hcoef
      calc
        β ^ 2 / 4 * (D.ρ * b ^ 2) + (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2 =
            (β ^ 2 / 4 * (D.ρ * b ^ 2) + (D.N : ℝ)⁻¹ ^ 2) + D.s ^ 5 + b ^ 2 := by ring
        _ ≤ (β ^ 2 / 4 * P + P) + P + P := by
          exact add_le_add (add_le_add (add_le_add hmul hpad_le_prho) hs5_le_prho) hb_sq_le_prho
        _ = (β ^ 2 / 4 + 3) * P := by ring
    have hdefterm : (β ^ 2 / 4 * (1 - D.ρ) + 1) * defect D ≤
        (β ^ 2 / 4 + 1) * defect D := by
      have hmul : β ^ 2 / 4 * (1 - D.ρ) ≤ β ^ 2 / 4 := by
        have h := mul_le_mul_of_nonneg_left (sub_le_self 1 hrho_nonneg) hcoef
        simpa using h
      have hcoefle : β ^ 2 / 4 * (1 - D.ρ) + 1 ≤ β ^ 2 / 4 + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hcoefle hdefnonneg
    have hpad : paddedDefect D = defect D + (D.N : ℝ)⁻¹ ^ 2 := rfl
    rw [hpad]
    have hsecScalar : scalarExcess β D.profile.val ≤
        Cr * D.s ^ 5 + β ^ 2 / 4 * (D.ρ * b ^ 2 + (1 - D.ρ) * defect D) := by
      simpa [b, hDβ] using hrightD
    have hcrterm : Cr * D.s ^ 5 ≤ Cr * P := mul_le_mul_of_nonneg_left hs5_le_prho hCr.le
    have hcombined : Cr * D.s ^ 5 +
          (β ^ 2 / 4 * (D.ρ * b ^ 2) + (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2) +
          (β ^ 2 / 4 * (1 - D.ρ) + 1) * defect D ≤
        Cr * P + (β ^ 2 / 4 + 3) * P + (β ^ 2 / 4 + 1) * defect D :=
      add_le_add (add_le_add hcrterm hterm) hdefterm
    have hCpress : Cr + (β ^ 2 / 4 + 3) ≤ Cr + Cu + β ^ 2 + 10 := by
      linarith [hCu, sq_nonneg β]
    have hCdef : β ^ 2 / 4 + 1 ≤ Cr + Cu + β ^ 2 + 10 := by
      linarith [hCr, hCu, sq_nonneg β]
    have hcoefbound : (Cr + (β ^ 2 / 4 + 3)) * P +
          (β ^ 2 / 4 + 1) * defect D ≤
        (Cr + Cu + β ^ 2 + 10) * (P + defect D) := by
      have hPnonneg : 0 ≤ P := by dsimp [P]; positivity
      have hleft := mul_le_mul_of_nonneg_right hCpress hPnonneg
      have hright := mul_le_mul_of_nonneg_right hCdef hdefnonneg
      calc
        (Cr + (β ^ 2 / 4 + 3)) * P + (β ^ 2 / 4 + 1) * defect D ≤
            (Cr + Cu + β ^ 2 + 10) * P + (Cr + Cu + β ^ 2 + 10) * defect D :=
          add_le_add hleft hright
        _ = (Cr + Cu + β ^ 2 + 10) * (P + defect D) := by ring
    calc
      scalarExcess β D.profile.val + (defect D + (D.N : ℝ)⁻¹ ^ 2) + D.s ^ 5 + b ^ 2 ≤
          Cr * D.s ^ 5 + (β ^ 2 / 4 * (D.ρ * b ^ 2) + (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2) +
            (β ^ 2 / 4 * (1 - D.ρ) + 1) * defect D := by
              calc
                _ = (defect D + (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2) +
                    scalarExcess β D.profile.val := by ring
                _ ≤ (defect D + (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2) +
                    (Cr * D.s ^ 5 + β ^ 2 / 4 *
                      (D.ρ * b ^ 2 + (1 - D.ρ) * defect D)) :=
                  add_le_add (le_refl _) hsecScalar
                _ = _ := by ring
      _ = Cr * D.s ^ 5 +
          (β ^ 2 / 4 * (D.ρ * b ^ 2) + (D.N : ℝ)⁻¹ ^ 2 + D.s ^ 5 + b ^ 2) +
            (β ^ 2 / 4 * (1 - D.ρ) + 1) * defect D := by ring
      _ ≤ Cr * P + (β ^ 2 / 4 + 3) * P + (β ^ 2 / 4 + 1) * defect D := hcombined
      _ = (Cr + (β ^ 2 / 4 + 3)) * P + (β ^ 2 / 4 + 1) * defect D := by ring
      _ ≤ (Cr + Cu + β ^ 2 + 10) * (P + defect D) := hcoefbound
  have hratio : middleDefectBudget D K =
      K.defectFactor * (pressureBudget D.N / D.ρ + defect D) := by
    unfold middleDefectBudget defectRatio
    have hpne : pressureBudget D.N ≠ 0 := ne_of_gt hpressure
    field_simp [hrho.ne', hpne]
  have hbudget' : scalarExcess β D.profile.val + paddedDefect D + D.s ^ 5 + b ^ 2 ≤
      middleDefectBudget D K := by
    rw [hratio]
    calc
      scalarExcess β D.profile.val + paddedDefect D + D.s ^ 5 + b ^ 2 ≤
          (Cr + Cu + β ^ 2 + 10) * (pressureBudget D.N / D.ρ + defect D) := hbudget
      _ ≤ K.defectFactor * (pressureBudget D.N / D.ρ + defect D) :=
        mul_le_mul_of_nonneg_right hKdef
          (add_nonneg (div_nonneg hpressure.le hrho.le) hdefnonneg)
  refine ⟨hExact, hscalar_final, ?_⟩
  simpa [b] using hbudget'

end SKUpper

namespace SKUpper.W.K_4_4_3_6ca3657c3905

public theorem main : MiddleTrialCoreStatement → TwoSecantBudgetStatement → MiddleTrialDefectBudgetStatement :=
  SKUpper.middleTrialDefectBudget_of_deps

end SKUpper.W.K_4_4_3_6ca3657c3905
