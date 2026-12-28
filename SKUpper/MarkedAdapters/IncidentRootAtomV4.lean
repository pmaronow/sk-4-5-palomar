module
public import SKUpper.MarkedAdapters.IncidentIndependentPairSquareV4
public import SKUpper.MarkedAdapters.FiniteRootRankMassV4

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

private theorem integral_level_split_zero (μ : Measure Level) (F : Level → ℝ) (hF : Integrable F μ) :
    (∫ r, F r ∂μ) = μ.real ({0} : Set Level) * F 0 + ∫ r in Ioi 0, F r ∂μ := by
  have huniv : ({0} : Set Level) ∪ Ioi 0 = univ := by
    ext r
    exact ⟨fun _ => mem_univ r, fun _ => (eq_or_lt_of_le r.property.1).elim
      (fun h => Or.inl (show r = 0 from Subtype.ext h.symm)) Or.inr⟩
  calc
    _ = ∫ r in ({0} : Set Level) ∪ Ioi 0, F r ∂μ := by rw [huniv,setIntegral_univ]
    _ = (∫ r in ({0} : Set Level), F r ∂μ) + ∫ r in Ioi 0, F r ∂μ :=
      setIntegral_union (by simp [disjoint_singleton_left]) measurableSet_Ioi hF.integrableOn hF.integrableOn
    _ = _ := by rw [integral_singleton,smul_eq_mul]

private theorem integrable_rootFutureSquare {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (μ : Measure Level) [IsFiniteMeasure μ] (g : Couplings m) (F : Configuration m → ℝ)
    (hF : ∀ σ, ‖F σ‖ ≤ 1) : Integrable (fun r => sourceFutureSquare R g 0 r 0 F) μ := by
  let J : Level → Level × Couplings m := fun r => (r,g)
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  have hMeas := measurable_rootFutureSquareV4 R hR 0 F
  have hm : Measurable (fun r => sourceFutureSquare R g 0 r 0 F) := by
    change Measurable ((fun p : Level × Couplings m => sourceFutureSquare R p.2 0 p.1 0 F) ∘ J)
    exact hMeas.comp hJ
  have hNorm (r : Level) : ‖sourceFutureSquare R g 0 r 0 F‖ ≤ 1 := by
    simpa only [mul_one] using norm_rootFutureSquare_leV4 R hR g r 0 F 1 zero_le_one hF
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall hNorm)

theorem rootCharge_eq_freeSquareV4 (D : Trial) (ζ : SourceParameters)
    (hR : AdmissibleRow (twoProbeRow D ζ)) (g : Couplings ((D.N-1)+2)) (F : SourceSpin D → ℝ)
    (hF : ∀ σ, ‖F σ‖ ≤ 1) :
    let R := twoProbeRow D ζ
    (cdf D 0 - D.s) * (sourceConditionalMean R g 0 0 F)^2 +
      (∫ r in Ioi (0 : Level), sourceFutureSquare R g 0 r 0 F ∂freeMeasure D) =
    ∫ r, sourceFutureSquare R g 0 r 0 F ∂freeMeasure D := by
  intro R
  let m := (D.N-1)+2
  let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let H := fun r : Level => sourceFutureSquare R g 0 r 0 F
  have hint : Integrable H (freeMeasure D) := integrable_rootFutureSquare (m := m) R hR (freeMeasure D) g F hF
  have hzero : (freeMeasure D).real ({0} : Set Level) = cdf D 0 - D.s :=
    finiteProfile_freeRootMassV4 (m := m) R hR
  have h := integral_level_split_zero (freeMeasure D) H hint
  rw [hzero,show H 0 = (sourceConditionalMean R g 0 0 F)^2 from sourceFutureSquare_root_selfV4 (m := m) R g 0 F] at h
  exact h.symm

end SKUpper.Marked.IncidentSpatial
