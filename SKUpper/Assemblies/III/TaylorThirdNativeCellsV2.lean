module
public import SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2
import all SKUpper.Assemblies.III.TaylorThirdOccurrenceV2

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

structure TaylorThirdLowReuseCellV2 (D : Trial) (v : ℝ) where
  rankCount : ℕ
  paying : Fin rankCount
  meets : (Fin rankCount → ℝ) → Fin 3 → Level
  provenance : ∀ᵐ r ∂taylorCreationRankLawV2 D rankCount, ∀ i,
    meets r i = freeQuantile D (r paying)
  scalarWeight : (Fin rankCount → ℝ) → ℝ
  rawTriple : (Fin rankCount → ℝ) → ℝ
  measurableScalar : Measurable scalarWeight
  measurableTriple : Measurable rawTriple
  low : ∀ᵐ r ∂taylorCreationRankLawV2 D rankCount,
    rawTriple r ≠ 0 → cdf D (freeQuantile D (r paying)) < v

def TaylorThirdLowParityOnV2 {D : Trial} {v : ℝ}
    (cell : TaylorThirdLowReuseCellV2 D v) (A Δ : ℝ) : Prop :=
  ∀ᵐ r ∂taylorCreationRankLawV2 D cell.rankCount,
    cell.rawTriple r ≠ 0 →
    |cell.scalarWeight r| ≤ A * (cdf D (freeQuantile D (r cell.paying)) + Δ)

def TaylorThirdLowPhysicalOnV2 {D : Trial} {v : ℝ}
    (cell : TaylorThirdLowReuseCellV2 D v) (A rate : ℝ) : Prop :=
  ∀ᵐ r ∂taylorCreationRankLawV2 D cell.rankCount,
    |cell.rawTriple r| ≤ A * rate *
      momentPower D (freeQuantile D (r cell.paying)) .overlap 3

def taylorThirdIndependentScaleV2 (D : Trial) (Δ v A : ℝ) : ℝ :=
  A * logSize D.N ^ A * (1 + Δ / v) / clockMass D.N D.β D.ρ

private theorem thirdMoment_nonneg (D : Trial) (z : Level) :
    0 ≤ momentPower D z .overlap 3 :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

private theorem thirdWeightedMoment_integrable (D : Trial) (hρ : 0 < D.ρ)
    (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    Integrable (fun z : Level => (cdf D z + Δ) * momentPower D z .overlap 3) (freeMeasure D) := by
  have hI := integrable_overlapMoment D hρ 3
  have hCDF : Measurable (fun z : Level => cdf D z) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  refine ((hI.norm).const_mul (1 + Δ)).mono'
    ((hCDF.add_const Δ).aestronglyMeasurable.mul hI.aestronglyMeasurable) ?_
  exact ae_of_all _ fun z => by
    have hpos : 0 ≤ cdf D z := Paper.parisiCDF_nonneg D.profile.val z
    rw [norm_mul, Real.norm_eq_abs (cdf D z + Δ), abs_of_nonneg (add_nonneg hpos hΔ)]
    have hle : cdf D z ≤ 1 := Paper.parisiCDF_le_one D.profile.val z
    exact mul_le_mul_of_nonneg_right (add_le_add hle le_rfl) (norm_nonneg _)

theorem TaylorThirdLowReuseCellV2.integral_bound {D : Trial} {v : ℝ}
    (cell : TaylorThirdLowReuseCellV2 D v) {A Δ rate : ℝ}
    (hρ : 0 < D.ρ) (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) (hRate : 0 ≤ rate)
    (parity : TaylorThirdLowParityOnV2 cell A Δ)
    (physical : TaylorThirdLowPhysicalOnV2 cell A rate) :
    |∫ r, cell.scalarWeight r * cell.rawTriple r ∂taylorCreationRankLawV2 D cell.rankCount| ≤
      A ^ 2 * rate * ∫ z, (cdf D z + Δ) * momentPower D z .overlap 3 ∂freeMeasure D := by
  let μ := taylorCreationRankLawV2 D cell.rankCount
  let charge := fun z : Level => (cdf D z + Δ) * momentPower D z .overlap 3
  let read (r : Fin cell.rankCount → ℝ) := freeQuantile D (r cell.paying)
  have hnonneg (z : Level) : 0 ≤ charge z :=
    mul_nonneg (add_nonneg (Paper.parisiCDF_nonneg D.profile.val z) hΔ) (thirdMoment_nonneg D z)
  have hi : Integrable charge (freeMeasure D) := thirdWeightedMoment_integrable D hρ Δ hΔ
  have bound : ∀ᵐ r ∂μ, |cell.scalarWeight r * cell.rawTriple r| ≤ A ^ 2 * rate * charge (read r) := by
    filter_upwards [parity, physical] with r hp ht
    by_cases hh : cell.rawTriple r = 0
    · simp only [hh, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hRate) (hnonneg _)
    rw [abs_mul]
    refine (mul_le_mul (hp hh) ht (abs_nonneg _) ?_).trans_eq ?_
    · exact mul_nonneg hA (add_nonneg (Paper.parisiCDF_nonneg D.profile.val (read r)) hΔ)
    · dsimp only [charge, read]
      ring
  calc
    _ ≤ ∫ r, (A ^ 2 * rate) * charge (read r) ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le ((taylorCreationRank_integrableV2 cell.paying hi).const_mul _)
        (by simpa only [Real.norm_eq_abs] using bound)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (taylorCreationRankIntegral_leV2 cell.paying hi hnonneg)
        (mul_nonneg (sq_nonneg _) hRate)

def TaylorThirdNativeCellsV2Statement : Prop :=
  ∀ (β w a : ℝ), 1 < β → 1 ≤ w → 0 < a → ∃ A : ℝ, 0 < A ∧ ∃ n : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
      sourceTestDomain D K trial → TaylorFourthCriterion D trial w a →
      ∀ (tag : MarkedTest) (j : ℕ) (p q : Level),
        activeOriginalDomain D tag p q → p ∈ cdfBand D j → q ∈ cdfBand D j →
        let Δ := comparisonWidth D trial w w
        let v := bandValue D.s j
        let rate := taylorProtectedRate D tag
        ∃ regular : ℝ, ∃ low : Fin n → TaylorThirdLowReuseCellV2 D v,
          activeCubic D tag p q 1 true = regular +
            ∑ i, ∫ r, (low i).scalarWeight r * (low i).rawTriple r
              ∂taylorCreationRankLawV2 D (low i).rankCount ∧
          |regular| ≤ A * rate * (momentPower D p .overlap 3 + momentPower D q .overlap 3 +
            taylorThirdIndependentScaleV2 D Δ v A) ∧
          (∀ i, TaylorThirdLowParityOnV2 (low i) A Δ ∧ TaylorThirdLowPhysicalOnV2 (low i) A rate)

theorem taylorThirdOccurrenceEnvelope_of_nativeCellsV2
    (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (slope : PenalizedSlopeStatement)
    (cells : TaylorThirdNativeCellsV2Statement) (sections : TaylorThirdEndpointSectionsV2Statement) :
    TaylorThirdOccurrenceEnvelopeStatement := by
  intro β w a d hβ hw ha _
  obtain ⟨A, hA, n, expand⟩ := cells β w a hβ hw ha
  obtain ⟨G, hG, weighted⟩ := taylorThirdCreationBudgetV2 root cubes fourths slope β w a hβ hw ha
  let lowCoeff : ℝ := (n : ℝ) * A ^ 2
  let B := A + G + lowCoeff
  have hLow : 0 ≤ lowCoeff := by dsimp [lowCoeff]; positivity
  have hAG : A + G ≤ B := by dsimp [B]; linarith
  have hAB : A ≤ B := by linarith only [hAG, hG]
  have hGB : G ≤ B := by linarith only [hAG, hA]
  have hLB : lowCoeff ≤ B := by dsimp [B]; linarith
  refine ⟨B, by linarith only [hAB, hA], ?_⟩
  intro D K trial hβd domain criterion tag j π hπ F M Δ v
  let rate := taylorProtectedRate D tag
  let m := fun z => momentPower D z .overlap 3
  let c := taylorThirdCreationChargeV2 D Δ v
  let upper := taylorThirdIndependentScaleV2 D Δ v A
  let low := ∫ z, (cdf D z + Δ) * m z ∂freeMeasure D
  let creation := upper + c
  have ⟨hc, hcBound⟩ := weighted D K trial hβd domain criterion j
  have hΔ : 0 ≤ Δ := comparisonWidth_nonnegative D trial hw
  have hv : 0 ≤ v := by dsimp [v, bandValue]; positivity [D.floorRange.1]
  have hρ := (momentTrial_of_sourceDomain slope domain).2.2.1
  have hM : 0 < M :=
    mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  have hL : 1 ≤ logSize D.N := logSize_ge_one D.N
  have hratio : 0 ≤ (1 + Δ / v) / M :=
    div_nonneg (add_nonneg zero_le_one (div_nonneg hΔ hv)) hM.le
  have hrate : 0 ≤ rate := by
    cases tag
    · exact zero_le_one
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hUpper : 0 ≤ upper := by
    change 0 ≤ A * logSize D.N ^ A * (1 + Δ / v) / M
    exact div_nonneg (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (zero_le_one.trans hL) _))
      (add_nonneg zero_le_one (div_nonneg hΔ hv))) hM.le
  have hLowCharge : low ≤ c := by
    change low ≤ (∫ z in {z : Level | v ≤ cdf D z}, m z ∂freeMeasure D) + low
    exact le_add_of_nonneg_left (integral_nonneg fun z => thirdMoment_nonneg D z)
  have hBudget : creation ≤ B * logSize D.N ^ B * (1 + Δ / v) / M := by
    have hCa : upper = (A * logSize D.N ^ A) * ((1 + Δ / v) / M) := by
      dsimp only [upper, taylorThirdIndependentScaleV2, M]
      ring
    have hCg : c ≤ (G * logSize D.N ^ G) * ((1 + Δ / v) / M) := by
      convert hcBound using 1
      ring
    rw [show B * logSize D.N ^ B * (1 + Δ / v) / M =
      (B * logSize D.N ^ B) * ((1 + Δ / v) / M) by ring]
    calc
      _ ≤ (A * logSize D.N ^ A + G * logSize D.N ^ G) * ((1 + Δ / v) / M) := by
        dsimp only [creation]
        rw [hCa, add_mul]
        exact add_le_add le_rfl hCg
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hratio
        calc
          _ ≤ A * logSize D.N ^ B + G * logSize D.N ^ B :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hAB) hA.le)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hGB) hG.le)
          _ = (A + G) * logSize D.N ^ B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hAG (Real.rpow_nonneg (zero_le_one.trans hL) _)
  refine ⟨activeCubic_aestronglyMeasurable_of_endpointSectionsV2
      (sections D K trial domain tag j d π hπ true),
    creation, add_nonneg hUpper hc, hBudget, ?_⟩
  filter_upwards [hπ.2.1, ae_mem_priceBand hπ] with z hz hband
  have hOriginal : activeOriginalDomain D tag z.1 z.2 := by
    cases tag
    · exact hz.1
    · exact hz
  obtain ⟨regular, cells, eq, hRegular, hCells⟩ :=
    expand D K trial hβd domain criterion tag j z.1 z.2 hOriginal hband.1 hband.2
  change |activeCubic D tag z.1 z.2 1 true| ≤ B * rate * (m z.1 + m z.2 + creation)
  let cost (i : Fin n) := ∫ r, (cells i).scalarWeight r * (cells i).rawTriple r
    ∂taylorCreationRankLawV2 D (cells i).rankCount
  change activeCubic D tag z.1 z.2 1 true = regular + ∑ i, cost i at eq
  have hPrice (i : Fin n) : |cost i| ≤ A ^ 2 * rate * low :=
    (cells i).integral_bound hρ hA.le hΔ hrate (hCells i).1 (hCells i).2
  have hsum : |∑ i, cost i| ≤ lowCoeff * rate * low := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hPrice i).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [lowCoeff]
    ring
  rw [eq]
  have hBase : 0 ≤ m z.1 + m z.2 + upper :=
    add_nonneg (add_nonneg (thirdMoment_nonneg D z.1) (thirdMoment_nonneg D z.2)) hUpper
  calc
    _ ≤ |regular| + |∑ i, cost i| := abs_add_le _ _
    _ ≤ A * rate * (m z.1 + m z.2 + upper) + lowCoeff * rate * low :=
      add_le_add hRegular hsum
    _ ≤ B * rate * (m z.1 + m z.2 + upper) + B * rate * c :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hrate) hBase)
        ((mul_le_mul_of_nonneg_left hLowCharge (mul_nonneg hLow hrate)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLB hrate) hc))
    _ = _ := by dsimp only [creation]; ring

end SKUpper
