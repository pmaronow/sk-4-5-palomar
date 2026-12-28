module
public import SKUpper.Statements.I.SameTimeComparisonParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open SKUpper

public theorem SKUpper.W.K_I_7_2_5b226b935977.main :
    SKUpper.SameTimeMismatchMeasureStatement := by
  intro D C b hcenter hb hcontact hdist
  let e : Level → ℝ := fun q => expectedSelfOverlap D q - (q : ℝ)
  have hecont : Continuous e := by
    dsimp [e]
    exact (QuantitativeFollowup.continuous_vectorMeanOverlap
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).sub
      continuous_subtype_val
  have hemeas : Measurable e := hecont.measurable
  have hebound' (q : Level) : |e q| ≤ 1 := by
    have hq := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hq' : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 := by
      simpa [expectedSelfOverlap] using hq
    dsimp [e]
    rw [abs_le]
    constructor <;> nlinarith [q.property.1, q.property.2, hq'.1, hq'.2]
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D := by
    simpa [freeRanks, freeQuantile, freeMeasure] using
      QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hpush :
      (∫ q, e q ^ 2 ∂freeMeasure D) =
        ∫ w, e (freeQuantile D w) ^ 2 ∂freeRanks D.s := by
    rw [← hmap]
    exact MeasureTheory.integral_map
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable
      ((hemeas.pow_const 2).aestronglyMeasurable)
  have hcontact' :
      ∀ᵐ w ∂freeRanks D.s,
        2 * canonicalFreeRank D w =
          expectedSelfOverlap D (freeQuantile D w) + C w := hcontact
  have heq : ∀ᵐ w ∂freeRanks D.s,
      e (freeQuantile D w) ^ 2 = (canonicalFreeRank D w - C w) ^ 2 := by
    filter_upwards [hcontact'] with w hw
    have hlin : e (freeQuantile D w) = canonicalFreeRank D w - C w := by
      dsimp [e, canonicalFreeRank]
      linarith
    rw [hlin]
  have hfree : (∫ q, e q ^ 2 ∂freeMeasure D) ≤ b ^ 2 := by
    rw [hpush]
    calc
      (∫ w, e (freeQuantile D w) ^ 2 ∂freeRanks D.s) =
          ∫ w, (canonicalFreeRank D w - C w) ^ 2 ∂freeRanks D.s :=
            integral_congr_ae heq
      _ = rankDistanceSq D.s (canonicalFreeRank D) C := by rfl
      _ ≤ b ^ 2 := hdist
  haveI : IsFiniteMeasure (freeMeasure D) := by
    exact QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have he2int (ν : Measure Level) [IsFiniteMeasure ν] :
      Integrable (fun q => e q ^ 2) ν := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (hemeas.pow_const 2).aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e q))]
      calc
        e q ^ 2 = |e q| * |e q| := by rw [← sq_abs]; ring
        _ ≤ 1 * 1 := mul_le_mul (hebound' q) (hebound' q) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  refine ⟨?_, ?_⟩
  · simpa [e] using hfree
  · intro η hη
    letI : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
    have hηsq : (∫ q, e q ^ 2 ∂η) ≤ b ^ 2 := by
      calc
        (∫ q, e q ^ 2 ∂η) ≤ ∫ q, e q ^ 2 ∂freeMeasure D :=
          integral_mono_measure hη (ae_of_all _ fun q => sq_nonneg (e q))
            (he2int (freeMeasure D))
        _ ≤ b ^ 2 := hfree
    have heae : AEStronglyMeasurable e η := hemeas.aestronglyMeasurable
    have heLp : MemLp e (ENNReal.ofReal 2) η := by
      exact MemLp.of_bound heae 1
        (ae_of_all η hebound')
    have hconst : MemLp (fun _ : Level => (1 : ℝ)) (ENNReal.ofReal 2) η :=
      memLp_const 1
    have hholder := integral_mul_norm_le_Lp_mul_Lq
      (μ := η) (f := e) (g := fun _ : Level => (1 : ℝ)) (p := 2) (q := 2)
      (by rw [Real.holderConjugate_iff]; norm_num) heLp hconst
    have hcs : (∫ q, |e q| ∂η) ≤
        Real.sqrt (∫ q, e q ^ 2 ∂η) * Real.sqrt (η.real Set.univ) := by
      simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow] using hholder
    have hroot : Real.sqrt (∫ q, e q ^ 2 ∂η) ≤ b := by
      rw [Real.sqrt_le_iff]
      exact ⟨hb, hηsq⟩
    have hmroot : 0 ≤ Real.sqrt (η.real Set.univ) := Real.sqrt_nonneg _
    have hL1 : (∫ q, |e q| ∂η) ≤ b * Real.sqrt (η.real Set.univ) := by
      exact hcs.trans (mul_le_mul_of_nonneg_right hroot hmroot)
    have hrho : 0 ≤ D.ρ := D.timeRange.1
    have hscaled := mul_le_mul_of_nonneg_left hL1 hrho
    simpa [e, mul_assoc] using hscaled
