module
public import SKUpper.Assemblies.III.TaylorMomentEstimates

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def taylorProtectedRate (D : Trial) : MarkedTest → ℝ
  | .oneOriginal => 1
  | .protectedPair => endpointWidth D.N

private theorem taylorProtectedRate_nonneg (D : Trial) (tag : MarkedTest) :
    0 ≤ taylorProtectedRate D tag := by
  cases tag <;> simp only [taylorProtectedRate]
  · exact zero_le_one
  · exact Real.rpow_nonneg (Nat.cast_nonneg D.N) _

def TaylorThirdOccurrenceEnvelopeStatement : Prop :=
  ∀ (β w a d : ℝ), 1 < β → 1 ≤ w → 0 < a → 0 < d → ∃ B : ℝ, 0 < B ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
      sourceTestDomain D K trial → TaylorFourthCriterion D trial w a →
      ∀ (tag : MarkedTest) (j : ℕ) (π : Measure (Level × Level)),
        TaylorPriceDomain D tag j d π →
        let F := fun z : Level × Level => activeCubic D tag z.1 z.2 1 true
        let M := clockMass D.N D.β D.ρ
        let Δ := comparisonWidth D trial w w
        let v := bandValue D.s j
        AEStronglyMeasurable F π ∧
        ∃ creation : ℝ, 0 ≤ creation ∧ creation ≤ B * logSize D.N ^ B * (1 + Δ / v) / M ∧
          ∀ᵐ z ∂π, |F z| ≤ B * taylorProtectedRate D tag *
            (momentPower D z.1 .overlap 3 + momentPower D z.2 .overlap 3 + creation)

def TaylorFourthOccurrenceEnvelopeStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ B : ℝ, 0 < B ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
      ∀ (tag : MarkedTest) (j : ℕ) (d : ℝ) (π : Measure (Level × Level)),
        TaylorPriceDomain D tag j d π →
        let F := fun z : Level × Level => pureFourthTaylorPrice D tag z.1 z.2
        let G := fun z : Level × Level => restoredFourthTaylorPrice D tag z.1 z.2
        let freeCharge := (∫ q, momentPower D q .overlap 4 ∂freeMeasure D) + (D.N : ℝ)⁻¹ ^ 4
        AEStronglyMeasurable F π ∧ AEStronglyMeasurable G π ∧
          ∀ᵐ z ∂π, |F z| + |G z| ≤ B * taylorProtectedRate D tag *
            (momentPower D z.1 .overlap 4 + momentPower D z.2 .overlap 4 + freeCharge)

private theorem one_le_logSize (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h : (1 : ℝ) ≤ 2 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  exact le_add_of_nonneg_right (Real.log_nonneg h)

private theorem clockMass_pos_of_momentTrial {D : Trial} (moment : MomentTrial D) :
    0 < clockMass D.N D.β D.ρ :=
  mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) moment.2.2.1)

private theorem taylor_band_factor_nonneg (D : Trial) (trial : TrialClass) {w : ℝ} (hw : 1 ≤ w)
    (j : ℕ) : 0 ≤ 1 + comparisonWidth D trial w w / bandValue D.s j := by
  have hexcess : 0 ≤ scalarExcess D.β D.profile.val := by
    unfold scalarExcess Paper.parisiPDEValue
    exact sub_nonneg.mpr (csInf_le (Paper.bddBelow_parisiPDESet _ D.positiveBeta.ne' _)
      ⟨D.profile.val, rfl⟩)
  have hroot : 0 ≤ rootWidthTerm D.β D.profile.val :=
    le_min zero_le_one (Real.rpow_nonneg hexcess _)
  have hband : 0 ≤ bandValue D.s j := by
    unfold bandValue
    positivity [D.floorRange.1]
  have hwidth : 0 ≤ comparisonWidth D trial w w := by
    have hw0 : 0 ≤ w := le_trans zero_le_one hw
    have hs : 0 ≤ D.s := D.floorRange.1.le
    have hj : 0 ≤ (D.N : ℝ)⁻¹ := by positivity
    have hclock : 0 ≤ clockMass D.N D.β D.ρ :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
    have hdefect : 0 ≤ baseDefect D.N D.β D.ρ := Real.rpow_nonneg hclock _
    have hweight : 0 ≤ w * logSize D.N ^ w :=
      mul_nonneg hw0 (Real.rpow_nonneg (zero_le_one.trans (one_le_logSize D.N)) _)
    have hu : 0 ≤ uninflatedWidth D := add_nonneg (add_nonneg hs hroot) hj
    cases trial
    · exact mul_nonneg hweight hu
    · exact mul_nonneg hweight (add_nonneg (add_nonneg hs (Real.rpow_nonneg hdefect _)) hj)
    · exact mul_nonneg hweight hu
  exact add_nonneg zero_le_one (div_nonneg hwidth hband)

private theorem siteFourth_le_clockPrice {D : Trial} (moment : MomentTrial D) :
    (D.N : ℝ)⁻¹ ^ 4 ≤ D.β ^ 2 / clockMass D.N D.β D.ρ := by
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hinv : 0 ≤ (D.N : ℝ)⁻¹ := inv_nonneg.mpr hN.le
  have hInv1 : (D.N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  apply (le_div_iff₀ (clockMass_pos_of_momentTrial moment)).2
  unfold clockMass fieldSpeed
  calc
    _ = (D.N : ℝ)⁻¹ ^ 3 * (D.β ^ 2 * D.ρ) := by field_simp
    _ ≤ D.β ^ 2 * D.ρ := mul_le_of_le_one_left
      (mul_nonneg (sq_nonneg _) D.timeRange.1) (pow_le_one₀ hinv hInv1)
    _ ≤ D.β ^ 2 := mul_le_of_le_one_right (sq_nonneg _) D.timeRange.2

theorem positiveTaylorPriceThird_of_occurrence_envelope
    (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (slope : PenalizedSlopeStatement)
    (envelope : TaylorThirdOccurrenceEnvelopeStatement) :
    PositiveTaylorPricePositiveThirdMomentStatement := by
  intro β w a d hβ hw ha hd
  obtain ⟨B, hB, env⟩ := envelope β w a d hβ hw ha hd
  obtain ⟨C₃, _, hC₃, _, moments⟩ := taylor_moment_bounds root cubes fourths β w a hβ hw ha
  let R := max C₃ B
  let C := max (B * d * (2 * C₃ + B)) R
  have hC : 0 < C := (show 0 < B * d * (2 * C₃ + B) by positivity).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro D K trial hD domain criterion tag j π hπ F
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let S := (1 + comparisonWidth D trial w w / bandValue D.s j) / M
  let rate := taylorProtectedRate D tag
  have hrate : 0 ≤ rate := taylorProtectedRate_nonneg D tag
  have moment := momentTrial_of_sourceDomain slope domain
  have hS : 0 ≤ S := div_nonneg (taylor_band_factor_nonneg D trial hw j)
    (clockMass_pos_of_momentTrial moment).le
  have hL : 1 ≤ L := one_le_logSize D.N
  obtain ⟨hF, creation, hcr, hcrbound, henv⟩ := env D K trial hD domain criterion tag j π hπ
  have hedge := (moments D K trial hD domain moment criterion .overlap).1 j
  have hineq (c : ℝ) (hc : 0 ≤ c) (hcr : c ≤ R) :
      c * L ^ c * (1 + comparisonWidth D trial w w / bandValue D.s j) / M ≤ c * L ^ R * S := by
    calc
      _ = c * L ^ c * S := by dsimp only [S]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hcr) hc) hS
  obtain ⟨hInt, hprice⟩ := integrate_taylor_moment_envelope 3 moment.2.2.1 hd.le hπ hF hcr
    (mul_nonneg hB.le hrate) (hedge.trans (hineq C₃ hC₃.le (le_max_left _ _))) henv
  refine ⟨hInt, hprice.trans ?_⟩
  change B * rate * d * (2 * (C₃ * L ^ R * S) + creation) ≤ C * L ^ C * TaylorScalePrice D trial tag j w
  have he : TaylorScalePrice D trial tag j w = rate * S := by
    change rate * (1 + comparisonWidth D trial w w / bandValue D.s j) / M = rate * S
    dsimp only [S]
    ring
  rw [he]
  calc
    _ ≤ B * rate * d * (2 * (C₃ * L ^ R * S) + B * L ^ R * S) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hcrbound.trans (hineq B hB.le (le_max_right _ _)))) (by positivity)
    _ = (B * d * (2 * C₃ + B)) * L ^ R * (rate * S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
        (by positivity) hC.le) (mul_nonneg hrate hS)

theorem positiveTaylorPriceFourth_of_occurrence_envelope
    (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (slope : PenalizedSlopeStatement)
    (envelope : TaylorFourthOccurrenceEnvelopeStatement) :
    PositiveTaylorPricePositiveFourthMomentStatement := by
  intro β w a d hβ hw ha hd
  obtain ⟨B, hB, env⟩ := envelope β hβ
  obtain ⟨_, C₄, _, hC₄, moments⟩ := taylor_moment_bounds root cubes fourths β w a hβ hw ha
  let C := max (B * d * (3 * C₄ + β ^ 2)) C₄
  have hC : 0 < C := hC₄.trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro D K trial hD domain criterion tag j π hπ F G rate
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let E := C₄ * L ^ C₄ / M
  let m := fun q => momentPower D q .overlap 4
  let creation := (∫ q, m q ∂freeMeasure D) + (D.N : ℝ)⁻¹ ^ 4
  have moment := momentTrial_of_sourceDomain slope domain
  have hM : 0 < M := clockMass_pos_of_momentTrial moment
  have hL : 1 ≤ L := one_le_logSize D.N
  have hrate : 0 ≤ rate := taylorProtectedRate_nonneg D tag
  have hI := integrable_overlapMoment D moment.2.2.1 4
  have hm : ∀ q, 0 ≤ m q := fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hfree : (∫ q, m q ∂freeMeasure D) ≤ E :=
    (moments D K trial hD domain moment criterion .overlap).2.2
  have hedge : (∫ q in cdfBand D j, m q ∂freeMeasure D) ≤ E :=
    (setIntegral_le_integral hI (.of_forall hm)).trans hfree
  have hcreation : 0 ≤ creation := add_nonneg (integral_nonneg hm) (by positivity)
  have hsite : (D.N : ℝ)⁻¹ ^ 4 ≤ β ^ 2 * L ^ C₄ / M := by
    rw [← hD]
    apply (siteFourth_le_clockPrice moment).trans
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hL hC₄.le)) hM.le
  obtain ⟨hF, hG, henv⟩ := env D K trial hD domain tag j d π hπ
  let total := fun z => |F z| + |G z|
  have htotal : AEStronglyMeasurable total π := by
    refine (hF.norm.add hG.norm).congr (.of_forall fun z => ?_)
    change ‖F z‖ + ‖G z‖ = |F z| + |G z|
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hnonneg : ∀ z, 0 ≤ total z := fun z => add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨hInt, hprice⟩ := integrate_taylor_moment_envelope 4 moment.2.2.1 hd.le hπ htotal
    hcreation (mul_nonneg hB.le hrate) hedge
    (by
      filter_upwards [henv] with z hz
      rw [abs_of_nonneg (hnonneg z)]
      exact hz)
  have hFi : Integrable F π := hInt.mono' hF (.of_forall fun z =>
    (Real.norm_eq_abs _).le.trans (le_add_of_nonneg_right (abs_nonneg (G z))))
  have hGi : Integrable G π := hInt.mono' hG (.of_forall fun z =>
    (Real.norm_eq_abs _).le.trans (le_add_of_nonneg_left (abs_nonneg (F z))))
  refine ⟨hFi, hGi, ?_⟩
  simp only [abs_of_nonneg (hnonneg _)] at hprice
  refine hprice.trans ?_
  change B * rate * d * (2 * E + creation) ≤ C * L ^ C * rate / M
  calc
    _ ≤ B * rate * d * (2 * E + (E + β ^ 2 * L ^ C₄ / M)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hfree hsite)) (by positivity)
    _ = ((B * d * (3 * C₄ + β ^ 2)) * L ^ C₄) * rate / M := by dsimp only [E]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
        (by positivity) hC.le) hrate) hM.le

end SKUpper
