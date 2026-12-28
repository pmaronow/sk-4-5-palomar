module
public import UShortActualBand
public import UEarlyTimeSplit
public import UShortResponseIteration

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

structure EarlyShortBandRows (O D : Trial) (top C : ℝ) (i : ℕ) (far Cv Cm km Cr : ℝ) (p : ℕ)
    (U : Finset (ℝ×ℝ)) : Prop where
  mean : ∃ P : Level → ℝ, EarlyNearMeanInput D (earlyLongOriginal O D top i far U) i far true Cm km P
  covariance :
    let A := D.ρ/hardStart D.N
    let r := radius D.N
    let H := rankWidth r A
    let W := width r A
    let d := shortResponseDepth D.N
    let S := earlyLongKeep D i far C
    let η := earlyLongBand O D top C i far U
    have _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
    have _hη : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D)
      (Measure.restrict_le_self.trans (Measure.restrict_le_self.trans (coarseRetainedBand_le.trans
        (Measure.restrict_le_self.trans ((baseBand_le O D top A i).2.trans Measure.restrict_le_self)))))
    let cells := actualCurvaturePairCell D i S (3*C) far Cv H W (nativeNearHeight D)
    ∀ j < recoveryDepth A,
      let π := orderedGeneration η cells j
      ActualOrderedGeometry D η S H W (nativeNearHeight D) π →
      SelectedHistoryGeometry η π (selectedPairList π (pairRank η) η r A d 0) r A W d 0 →
      ShortSelectedResponse D η A Cr d p π

def EarlyShortRowsOn {β : ℝ} (K : Constants β) (B p : ℕ)
    (top C Cw Q Cv L₀ Cm km Cr : ℝ) : Prop :=
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := D.ρ/hardStart D.N
      let H := rankWidth (radius D.N) A
      let Δ := Cw*pressureWidth D
      CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
      L₀ ≤ A → A ≤ (radius D.N)^(-(7/20:ℝ)) → A ≤ (ell n)^B →
      ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
      ScalarNearBandOn D i K.far Cv →
      ∀ U : Finset (ℝ×ℝ),
      let K₀ := upperSlope A (bandValue D.s i)
      (∀ x ∉ coarseDiscard U, ∀ a b : ℝ, x ∈ Icc a b →
        (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
          (Icc a b) ≤ K₀*(b-a+H)) →
      EarlyShortBandRows O D top C i K.far Cv Cm km Cr p U

theorem ShortSelectedResponse.mono {D : Trial} {η : Measure Level} {A G G' : ℝ} {d p : ℕ}
    {π : Measure (Level×Level)} (h : ShortSelectedResponse D η A G d p π)
    (hA : 1 ≤ A) (hρ : 0 < D.ρ) (hG : G ≤ G') :
    ShortSelectedResponse D η A G' d p π := by
  unfold ShortSelectedResponse at h ⊢
  have hV : 0 ≤ integratedVariance D η := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hM := Energy.clockMass_pos D hρ
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG (by positivity [Real.log_nonneg hA]))
    (by unfold rankWidth; positivity [radius_pos D.positiveSize]))

end
end SKSharp.UpperFlank
