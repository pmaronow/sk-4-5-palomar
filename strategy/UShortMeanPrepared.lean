module
public import UShortMeanShellIndex
public import UShortTrialVariance

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

def shortMeanRankLoss (D : Trial) (A C B : ℝ) (j : ℕ) :=
  B*(1+6*C)*pressureBudget D.N*A^(-(1/2000:ℝ))/((j:ℝ)+1)^2

set_option maxHeartbeats 2000000 in
theorem short_mean_summable_of_selected (D : Trial) (hρ : 0 < D.ρ)
    {η : Measure Level} [IsFiniteMeasure η] {i d : ℕ} {far top C Δ Cm k B : ℝ}
    (F : CDFControls D top C Δ) (hCm : 0 ≤ Cm) (hB : 0 ≤ B)
    (hDom : η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior))
    (hΔ : Δ ≤ bandValue D.s i) (hV : bandValue D.s i ≤ 1)
    (hStart : hardStart D.N ≤ D.ρ) (P : Level → ℝ)
    (hPm : Measurable P) (hPbd : BddAbove (range fun q => |P q|)) (hBV : eVariationOn P univ < ⊤)
    (hPrim : scalarPrimitiveBV P ≤ Cm*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let v := bandValue D.s i
    let W := width r A
    (∀ᵐ q ∂η, q ∈ closedBand D top A v) →
    η ≤ ENNReal.ofReal (fineDensity A v) • levelLength →
    (∀ᵐ q ∂η, (∫ z,centeredSelf D q z^2 ∂physicalLaw D) ≤ B*W^2) →
    (∀ (j : ℕ) (E : Set Level), shortMeanTestAt D i far j E → E.Nonempty →
        2*upperRankShift r A d ≤ v/upperGrowth A j) →
    (∀ (j : ℕ) (E : Set Level) (b : ℝ), shortMeanTestAt D i far j E → E.Nonempty → MeasurableSet E →
      0 ≤ b → b ≤ (9/4)*r*A^(49/50:ℝ)*(2:ℝ)^j →
      (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
      let θ := shortMeanSelected (η.restrict E) r A d j
      Integrable (earlyCorrectedMean D P) θ ∧
        (∫ q, |earlyCorrectedMean D P q| ∂θ) ≤
          Cm*earlyMeanLog D true j k*(earlyMeanScale D true j+b*integratedVariance D θ)) →
    ShortMeanSummableInput D η i far (Cm+2*B*(1+6*C)) k P (shortMeanRankLoss D A C B) := by
  intro r A v W hBand hFine hVar hEnd rows
  let Ctot := Cm+2*B*(1+6*C)
  let L := shortMeanRankLoss D A C B
  have hC : 0 ≤ C := zero_le_one.trans F.constant
  have hr : 0 < r := radius_pos D.positiveSize
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hStart
  have hA₀ := zero_lt_one.trans_le hA
  have hK : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
  have hρA : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hM := Energy.clockMass_pos D hρ
  have hCtot : Cm ≤ Ctot := le_add_of_nonneg_right (by positivity)
  refine ⟨hDom,hPm,hPbd,hBV,
    hPrim.trans (mul_le_mul_of_nonneg_right hCtot (Real.rpow_nonneg hM.le _)),?_,?_⟩
  · intro J
    let c := B*(1+6*C)*pressureBudget D.N*A^(-(1/2000:ℝ))
    have hc : 0 ≤ c := by unfold c pressureBudget; positivity
    have hP : 0 ≤ pressureBudget D.N*A^(-(1/2000:ℝ)) := by unfold pressureBudget; positivity
    calc
      _ = c*(∑ j ∈ J,1/((j:ℝ)+1)^2) := by
        simp only [c,shortMeanRankLoss,Finset.mul_sum,mul_one_div]
      _ ≤ c*2 := mul_le_mul_of_nonneg_left (finite_inverse_square_sum J) hc
      _ = (2*B*(1+6*C))*(pressureBudget D.N*A^(-(1/2000:ℝ))) := by unfold c; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCm) hP).trans_eq (by unfold A; ring)
  · intro j E b hTest hE hb hb' hEB
    by_cases hNe : E.Nonempty
    · let ζ := η.restrict E
      let θ := shortMeanSelected ζ r A d j
      have hBζ := hBand.filter_mono (ae_mono (Measure.restrict_le_self : ζ ≤ η))
      have hFζ := (Measure.restrict_le_self : ζ ≤ η).trans hFine
      have hVζ := hVar.filter_mono (ae_mono (Measure.restrict_le_self : ζ ≤ η))
      obtain ⟨hI,hP⟩ := rows j E b hTest hNe hE hb hb' hEB
      refine ⟨θ,shortMeanSelected_dom ζ r A d j,?_,hI,?_⟩
      · exact short_mean_rank_loss D F hr hA hv hV hK hFζ hΔ hBζ (hEnd j E hTest hNe) hρA hB hVζ
      · have hLog : 0 ≤ earlyMeanLog D true j k := by unfold earlyMeanLog; simp; positivity
        have hScale : 0 ≤ earlyMeanScale D true j := by unfold earlyMeanScale; simp; positivity
        have hVθ : 0 ≤ integratedVariance D θ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        exact hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtot hLog)
          (add_nonneg hScale (mul_nonneg hb hVθ)))
    · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
      have hlo : 0 ≤ L j := by unfold L shortMeanRankLoss pressureBudget; positivity
      have hEmpty : η.restrict E = 0 := by rw [he,Measure.restrict_empty]
      refine ⟨0,bot_le,?_,integrable_zero_measure,?_⟩
      · rw [hEmpty,Measure.sub_zero]
        simpa only [integratedVariance,integral_zero_measure,mul_zero] using hlo
      · rw [integral_zero_measure]
        have hLog : 0 ≤ earlyMeanLog D true j k := by unfold earlyMeanLog; simp; positivity
        have hScale : 0 ≤ earlyMeanScale D true j := by unfold earlyMeanScale; simp; positivity
        have hVθ : 0 ≤ integratedVariance D (0:Measure Level) := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        exact mul_nonneg (mul_nonneg (hCm.trans hCtot) hLog) (add_nonneg hScale (mul_nonneg hb hVθ))

end
end SKSharp.UpperFlank
