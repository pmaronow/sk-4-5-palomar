module
public import SKUpper.Statements.III.ColumnPrivateDifferenceV2
public import SKUpper.Statements.I.PenalizedSlope

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup
open scoped ENNReal BigOperators NNReal
namespace SKUpper

private theorem momentTrial_of_column_scope (slope : PenalizedSlopeStatement) (D : Trial)
    (K : Constants D.β) (tag : TrialClass) (trial : SectionFive D K tag) : MomentTrial D := by
  obtain ⟨hβ, hN, hTag⟩ := trial
  cases tag with
  | ordinary =>
    obtain ⟨ordinary, hρ, _, _⟩ := hTag
    refine ⟨hN, hβ, hρ, ?_⟩
    intro q hq z
    exact (slope.2.2 D hβ hρ ordinary q hq z).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  | hard =>
    obtain ⟨_, _, μ, _, _, penalized⟩ := hTag
    exact ⟨hN, hβ, penalized.1, (slope.1 D (hardCenter (atProfile D μ)) penalized).2⟩
  | middle =>
    obtain ⟨_, _, _, μ, _, penalized⟩ := hTag
    exact ⟨hN, hβ, penalized.1, (slope.1 D (middleCenter (atProfile D μ)) penalized).2⟩

private theorem clock_mass_pos (D : Trial) (hρ : 0 < D.ρ) :
    0 < clockMass D.N D.β D.ρ := by
  have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  exact mul_pos hN (mul_pos (pow_pos D.positiveBeta 2) hρ)

private theorem band_pos (D : Trial) (j : ℕ) : 0 < bandValue D.s j :=
  mul_pos (pow_pos (by norm_num) _) D.floorRange.1

private theorem measurable_cdf (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem measurableSet_band (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have hm := measurable_cdf D
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hm).inter
    ((measurableSet_lt hm measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hm measurable_const))))

private theorem band_mass (D : Trial) (j : ℕ) :
    (freeMeasure D).real (cdfBand D j) ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hv := band_pos D j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable _ _
  have hB := measurableSet_band D j
  have hmap : (volume.restrict (Ioo (0 : ℝ) (1 - D.s))).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map _ _
  have hμ : freeMeasure D (cdfBand D j) ≤ ENNReal.ofReal (2 * v) := by
    rw [← hmap, Measure.map_apply hQ hB, Measure.restrict_apply (hQ hB)]
    rw [← sub_zero (2 * v), ← Real.volume_Icc]
    apply measure_mono
    intro w hw
    have hc : D.s + w ≤ cdf D (freeQuantile D w) :=
      parisiFreeQuantile_printed_cumulative _ _ hs hw.2
    have hb : cdf D (freeQuantile D w) < 2 * v ∨
        (1 < 2 * v ∧ cdf D (freeQuantile D w) = 1) := hw.1.2.2
    have hu : cdf D (freeQuantile D w) ≤ 2 * v :=
      hb.elim le_of_lt (fun h => h.2.trans_le h.1.le)
    exact ⟨hw.2.1.le, by linarith [hs.1]⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ

private theorem abs_signedIntegral_le_variation {X : Type} [MeasurableSpace X]
    (Λ : SignedMeasure X) {f : X → ℝ} (hf : Integrable f Λ.totalVariation) :
    |signedIntegral Λ f| ≤ ∫ x, |f x| ∂Λ.totalVariation := by
  have hp : Λ.toJordanDecomposition.posPart ≤ Λ.totalVariation := Measure.le_add_right le_rfl
  have hn : Λ.toJordanDecomposition.negPart ≤ Λ.totalVariation := Measure.le_add_left le_rfl
  unfold signedIntegral
  simp only [← Real.norm_eq_abs]
  rw [SignedMeasure.totalVariation, integral_add_measure (hf.norm.mono_measure hp)
    (hf.norm.mono_measure hn)]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_integral_le_integral_norm (μ := Λ.toJordanDecomposition.posPart) f)
    (norm_integral_le_integral_norm (μ := Λ.toJordanDecomposition.negPart) f))

private theorem signedIntegral_le_earlier (D : Trial) (j : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (Λ : SignedMeasure (Level × Level)) {f : Level × Level → ℝ} {B : Level → ℝ}
    (hm : Λ.totalVariation.map Prod.snd ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D j))
    (hf : AEStronglyMeasurable f Λ.totalVariation)
    (hB : Integrable B ((freeMeasure D).restrict (cdfBand D j)))
    (hB₀ : ∀ q, 0 ≤ B q) (hbound : ∀ᵐ z ∂Λ.totalVariation, |f z| ≤ B z.2) :
    Integrable f Λ.totalVariation ∧ |signedIntegral Λ f| ≤
      C * (∫ q in cdfBand D j, B q ∂freeMeasure D) := by
  have h' := (hB.smul_measure ENNReal.ofReal_ne_top).mono_measure hm
  have hBs : Integrable (fun z : Level × Level => B z.2) Λ.totalVariation :=
    h'.comp_measurable measurable_snd
  have hfi : Integrable f Λ.totalVariation := hBs.mono' hf (by simpa [Real.norm_eq_abs] using hbound)
  refine ⟨hfi, (abs_signedIntegral_le_variation Λ hfi).trans ?_⟩
  calc
    _ ≤ ∫ z, B z.2 ∂Λ.totalVariation := integral_mono_ae (by simpa only [Real.norm_eq_abs] using hfi.norm) hBs hbound
    _ = ∫ q, B q ∂Λ.totalVariation.map Prod.snd :=
      (integral_map measurable_snd.aemeasurable h'.aestronglyMeasurable).symm
    _ ≤ ∫ q, B q ∂(ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D j)) :=
      integral_mono_measure hm (.of_forall hB₀) (hB.smul_measure ENNReal.ofReal_ne_top)
    _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]

private theorem one_le_logSize (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have hN : 1 ≤ 2 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [Real.log_nonneg hN]

private theorem band_thermal_majorant (D : Trial) (j : ℕ) {c : ℝ} (hc : 0 < c)
    (hρ : 0 < D.ρ) {q : Level} (hq : q ∈ cdfBand D j)
    (hp : longitudinal D q + physicalThermalSquare D q ≤
      c * logSize D.N ^ c / (clockMass D.N D.β D.ρ * cdf D q ^ 2)) :
    let T := longitudinal D q + physicalThermalSquare D q
    let M := clockMass D.N D.β D.ρ
    T + Real.sqrt T / Real.sqrt M ≤ (2 * c + 1) * logSize D.N ^ c /
      (M * bandValue D.s j ^ 2) := by
  let T := longitudinal D q + physicalThermalSquare D q
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let v := bandValue D.s j
  change T + Real.sqrt T / Real.sqrt M ≤ (2 * c + 1) * L ^ c / (M * v ^ 2)
  have hM := clock_mass_pos D hρ
  have hv := band_pos D j
  have hvm : v ≤ 1 := hq.1
  have hlower : v ≤ cdf D q := hq.2.1
  have hL := one_le_logSize D.N
  have hLc : 1 ≤ L ^ c := Real.one_le_rpow hL hc.le
  have hnum : 0 ≤ c * L ^ c := mul_nonneg hc.le (zero_le_one.trans hLc)
  have hT : T ≤ c * L ^ c / (M * v ^ 2) :=
    hp.trans (div_le_div_of_nonneg_left hnum (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hlower 2) hM.le))
  have hroot : Real.sqrt (c * L ^ c) ≤ (c + 1) * L ^ c := by
    calc
      _ ≤ c * L ^ c + 1 :=
        (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg (c * L ^ c)]⟩
      _ ≤ c * L ^ c + L ^ c := add_le_add le_rfl hLc
      _ = _ := by ring
  have hTs : Real.sqrt T / Real.sqrt M ≤ (c + 1) * L ^ c / (M * v ^ 2) := calc
    _ ≤ Real.sqrt (c * L ^ c / (M * v ^ 2)) / Real.sqrt M :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _)
    _ = Real.sqrt (c * L ^ c) / (M * v) := by
      rw [Real.sqrt_div hnum, Real.sqrt_mul hM.le, Real.sqrt_sq hv.le, div_div]
      have hrootM := Real.sq_sqrt hM.le
      congr 1
      nlinarith [hrootM, congrArg (fun z : ℝ => z * v) hrootM]
    _ ≤ (c + 1) * L ^ c / (M * v) := div_le_div_of_nonneg_right hroot (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hvm hv.le]) hM.le)
  calc
    _ ≤ c * L ^ c / (M * v ^ 2) + (c + 1) * L ^ c / (M * v ^ 2) := add_le_add hT hTs
    _ = _ := by ring

private theorem private_difference_of_pointwise
    (thermal : BandThermalTraceStatement)
    (moment : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      SectionFive D K tag → MomentTrial D)
    (pointwise : ∀ β C₀ : ℝ, 1 < β → 0 < C₀ →
      ∃ A a : ℝ, 0 < A ∧ 0 ≤ a ∧ ∃ N₀ : ℕ,
        ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
          β = D.β → N₀ ≤ D.N → SectionFive D K tag →
          ∀ (j : ℕ) (h C₁ : ℝ) (Λ : SignedMeasure (Level × Level)),
            ColumnTestDomain D tag j C₀ C₁ h Λ →
            let F := columnDifferenceIntegrand (columnPrivatePart D)
            AEStronglyMeasurable F Λ.totalVariation ∧
            ∀ᵐ z ∂Λ.totalVariation,
              let T := longitudinal D z.2 + physicalThermalSquare D z.2
              let M := clockMass D.N D.β D.ρ
              |F z| ≤ A * logSize D.N ^ a * h * (T + Real.sqrt T / Real.sqrt M)) :
    PhysicalColumnPrivateDifferenceStatement := by
  intro β C₀ C₁ hβ hC₀ hC₁
  obtain ⟨A, a, hA, ha, N₀, response⟩ := pointwise β C₀ hβ hC₀
  obtain ⟨c, hc, heat⟩ := thermal.2 β (zero_lt_one.trans hβ)
  refine ⟨(2 * C₁) * (A * (2 * c + 1)), a + c, by positivity, add_nonneg ha hc.le, N₀, ?_⟩
  intro D K tag hDβ hN hD j h Λ hΛ
  let L := logSize D.N
  let M := clockMass D.N D.β D.ρ
  let v := bandValue D.s j
  let F := columnDifferenceIntegrand (columnPrivatePart D)
  let B := A * (2 * c + 1) * L ^ (a + c) * (h / (M * v ^ 2))
  have hMoment := moment D K tag hD
  have htime := hMoment.2.2.1
  have hM : 0 < M := clock_mass_pos D htime
  have hv : 0 < v := band_pos D j
  have hL : 0 < L := zero_lt_one.trans_le (one_le_logSize D.N)
  have hNpos : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hh : 0 < h := (Real.rpow_pos_of_pos hNpos (-C₀)).trans_le hΛ.2.1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hμ := hΛ.2.2.2.2.2.2
  obtain ⟨hF, hpoint⟩ := response D K tag hDβ hN hD j h C₁ Λ hΛ
  have hband : ∀ᵐ z ∂Λ.totalVariation, z.2 ∈ cdfBand D j :=
    ae_of_ae_map measurable_snd.aemeasurable (ae_mono hμ
      (Measure.ae_smul_measure (ae_restrict_mem (measurableSet_band D j)) (ENNReal.ofReal C₁)))
  have hp := (heat D hDβ.symm hMoment).1
  have hbound : ∀ᵐ z ∂Λ.totalVariation, |F z| ≤ B := by
    filter_upwards [hband, hΛ.2.2.2.2.1, hpoint] with z hz hs hprice
    exact hprice.trans (show _ ≤ B from calc
      _ ≤ (A * L ^ a * h) * ((2 * c + 1) * L ^ c / (M * v ^ 2)) :=
        mul_le_mul_of_nonneg_left (band_thermal_majorant D j hc htime hz (hp z.2 hs.2.1.1)) (by positivity)
      _ = B := by dsimp only [B]; rw [Real.rpow_add hL]; ring)
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  obtain ⟨hFI, hprice⟩ := signedIntegral_le_earlier D j C₁ hC₁.le Λ hμ hF
    (integrable_const B) (fun _ => hB) hbound
  refine ⟨hFI, hprice.trans ?_⟩
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  calc
    _ ≤ C₁ * ((2 * v) * B) := by gcongr; exact band_mass D j
    _ = _ := by dsimp only [B, L, M, v]; field_simp

theorem physicalColumnPrivateDifference_of_score
    (thermal : BandThermalTraceStatement) (slope : PenalizedSlopeStatement)
    (identify : ColumnPrivateScoreIdentificationV2Statement)
    (price : ColumnPrivateScorePointwiseV2Statement) :
    PhysicalColumnPrivateDifferenceStatement := by
  apply private_difference_of_pointwise thermal (momentTrial_of_column_scope slope)
  intro β C₀ hβ hC₀
  obtain ⟨A, a, hA, ha, N₀, hPrice⟩ := price β C₀ hβ hC₀
  refine ⟨A, a, hA, ha, N₀, ?_⟩
  intro D K tag hDβ hN hD j h C₁ Λ hΛ
  obtain ⟨hMeas, hBound⟩ := hPrice D K tag hDβ hN hD j h C₁ Λ hΛ
  have hEq : columnDifferenceIntegrand (columnPrivatePart D) =ᵐ[Λ.totalVariation]
      columnDifferenceIntegrand (columnPrivateScoreResponse D) := by
    filter_upwards [hΛ.2.2.2.2.1] with z hz
    unfold columnDifferenceIntegrand
    rw [identify D K tag hD z.2 z.2 hz.2.1.2 hz.2.1.2 le_rfl,
      identify D K tag hD z.1 z.2 hz.1.2 hz.2.1.2 hz.2.2.1]
  refine ⟨hMeas.congr hEq.symm, ?_⟩
  filter_upwards [hEq, hBound] with z hz hb
  simpa only [hz] using hb

end SKUpper
