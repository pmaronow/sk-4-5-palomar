module
public import SKUpper.Statements.III.NonreservedWidthAdmissionV4
public import SKUpper.Assemblies.III.ClassifySignedTermsV3
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace SKUpper

theorem nonreservedWidthAdmissionV4_of_deps :
    CommonRootWidthStatement → NonreservedWidthAdmissionV4Statement := by
  intro common β hβ
  obtain ⟨A, Ccmp, Cscale, k, Cbudget, hA, hcmp, hscale, hk, _, N₀, hcommon⟩ :=
    common β hβ
  refine ⟨A, Ccmp, Cscale, k, hA, hcmp, hscale, hk, ?_⟩
  intro D K tag i E Kext Δ Cw Cg hD hDomain
  obtain ⟨⟨hsection, htag, hρ, _, hv, _, _⟩, W, p, hW, _, hp, _, hΔ⟩ := hDomain
  have htag' : tag ≠ .ordinary := by
    rintro rfl
    exact htag
  obtain ⟨hNStar, hComp, _, _, hCal⟩ := hcommon D K hD tag hsection
  specialize hCal (Or.inl htag')
  let B := match tag with
    | .hard => D.s + baseDefect D.N D.β D.ρ ^ (1/5 : ℝ) + (D.N : ℝ)⁻¹
    | _ => uninflatedWidth D
  let H := A * logSize D.N ^ A
  have hs : 0 < D.s := D.floorRange.1
  have hRoot : 0 ≤ rootWidthTerm D.β D.profile.val := by
    have hExcess : 0 ≤ scalarExcess D.β D.profile.val := by
      unfold scalarExcess
      rw [Paper.parisiPDEValue_eq_finiteStep D.β D.positiveBeta.ne' 0]
      exact sub_nonneg.mpr (Paper.parisiValue_le_parisiPDEFunctional D.β D.positiveBeta.ne' 0 D.profile.val)
    exact le_min zero_le_one (Real.rpow_nonneg hExcess _)
  have hBinv : (D.N : ℝ)⁻¹ ≤ B := by
    cases tag with
    | hard => exact le_add_of_nonneg_left (add_nonneg hs.le (Real.rpow_nonneg (by
        unfold baseDefect clockMass fieldSpeed
        positivity) _))
    | ordinary | middle =>
      change (D.N : ℝ)⁻¹ ≤ D.s + rootWidthTerm D.β D.profile.val + (D.N : ℝ)⁻¹
      exact le_add_of_nonneg_left (add_nonneg hs.le hRoot)
  have hB : 0 ≤ B := (inv_nonneg.mpr (Nat.cast_nonneg D.N)).trans hBinv
  have hlog : 1 ≤ logSize D.N := by
    unfold logSize
    have h : (1 : ℝ) ≤ 2 + (D.N : ℝ) := by linarith [show 0 ≤ (D.N : ℝ) by positivity]
    linarith [Real.log_nonneg h]
  have factor (b e : ℝ) (hb : 1 ≤ b) (he : 0 ≤ e) :
      1 ≤ b * logSize D.N ^ e := by
    have hpow : 1 ≤ logSize D.N ^ e := by
      simpa using Real.rpow_le_rpow_of_exponent_le hlog he
    exact (one_le_mul_of_one_le_of_one_le hb hpow)
  have hH : 1 ≤ H := factor A A hA (zero_le_one.trans hA)
  have hBΔ : B ≤ Δ := by
    rw [hΔ]
    change B ≤ (W * logSize D.N ^ p) * B
    simpa using mul_le_mul_of_nonneg_right (factor W p hW hp) hB
  have hStar : comparisonWidth D tag A A ≤ H * Δ :=
    mul_le_mul_of_nonneg_left hBΔ (zero_le_one.trans hH)
  refine ⟨hBinv.trans hBΔ, hNStar, hComp, hCal, hStar, ?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right hStar hv.le
    rw [mul_div_assoc] at hdiv
    change 1 + comparisonWidth D tag A A / signedBand D i ≤ H * (1 + Δ / signedBand D i)
    rw [mul_add, mul_one]
    exact add_le_add hH hdiv
  · intro y hy
    have hy' := hs.trans_le hy
    have hMon := div_le_div_of_nonneg_left
      (sq_nonneg (comparisonWidth D tag A A)) hs hy
    calc
      _ = y + 2 * comparisonWidth D tag A A + comparisonWidth D tag A A ^ 2 / y := by
        field_simp [hy'.ne']
        ring
      _ ≤ _ := by linarith only [hMon.trans hCal]

theorem classifySignedTermsV4_of_deps :
    CommonRootWidthStatement →
    ClassifySignedTermsSignedClassPartitionStatement →
    ClassifySignedTermsOriginalAndThermalTermsV4Statement →
    ClassifySignedTermsDistinctCreationTermsV3Statement →
    ClassifySignedTermsFirstCrossingV4Statement →
    ClassifySignedTermsSecondCrossingV4Statement →
    ClassifySignedTermsFirstAppendPreimagesStatement →
    ClassifySignedTermsSecondAppendPreimagesStatement →
    ClassifySignedTermsFusionWeightDiscrepancyV4Statement →
    ClassifySignedTermsMatchedPhysicalReuseV3Statement →
    ClassifySignedTermsV3Statement := by
  intro common partition original distinct first second firstAppend secondAppend fuse matched
  have width := nonreservedWidthAdmissionV4_of_deps common
  exact classifySignedTermsV3_of_deps partition (original width) distinct (first width)
    (second width) firstAppend secondAppend (fuse width) matched

end SKUpper
