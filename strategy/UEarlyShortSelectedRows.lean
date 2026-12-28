module
public import UShortActualMean
public import UEarlyShortSummableRecovery

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

structure EarlyShortSelectedBandRows (O D : Trial) (top C : ℝ) (i : ℕ) (far Cv Cm km Cr : ℝ) (p : ℕ)
    (U : Finset (ℝ×ℝ)) : Prop where
  mean :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let d := shortResponseDepth D.N
    let η := earlyLongOriginal O D top i far U
    ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun q => |P q|) ∧ eVariationOn P univ < ⊤ ∧
      scalarPrimitiveBV P ≤ Cm*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) ∧
      ∀ (j : ℕ) (E : Set Level) (b : ℝ), shortMeanTestAt D i far j E → E.Nonempty → MeasurableSet E →
      0 ≤ b → b ≤ (9/4)*r*A^(49/50:ℝ)*(2:ℝ)^j →
      (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
      let θ := shortMeanSelected (η.restrict E) r A d j
      ∃ linear quadratic cubic : Level → ℝ,
        EarlyNearMeanRowPrices D P θ true j b Cm km linear quadratic cubic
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

def EarlyShortSelectedRowsOn {β : ℝ} (K : Constants β) (B p : ℕ)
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
      EarlyShortSelectedBandRows O D top C i K.far Cv Cm km Cr p U

set_option maxHeartbeats 2200000 in
theorem EarlyShortSelectedRowsOn.to_summable {β : ℝ} (K : Constants β) (B p : ℕ)
    {top C Cw Q Cv L₀ Cm km Cr : ℝ} (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q)
    (hTop : top ∈ Ioo (0:ℝ) 1) (hCv : 0 < Cv) (hCm : 0 ≤ Cm)
    (hRows : EarlyShortSelectedRowsOn K B p top C Cw Q Cv L₀ Cm km Cr) :
    EarlyShortSummableRowsOn K B p top C Cw Q Cv L₀ (shortMeanResponseConstant top C (2*Cm)) km Cr := by
  have hCm₂ : 0 ≤ 2*Cm := by positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),hRows,long_trial_window_scales hC hQ hTop,
    actual_short_mean_of_selected_rows hβ hC hQ hTop hCv hCm₂ (k:=km) B] with n hn rows getWindows getMean
  intro ρ hρ ht O hO ho μ hp D A H Δ F hΔ hL hCap hShort i hv hv₁ hNear U K₀ hCoarse
  let v := bandValue D.s i
  let r := radius D.N
  let W := width r A
  let η := earlyLongOriginal O D top i K.far U
  have hN : D.N = n := hO.1
  have hR : D.ρ = ρ := hO.2.2.1
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hStart : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos (radius_pos D.positiveSize))).mpr hStart
  have hv₀ := Geometry.bandValue_pos D i
  have hM := Energy.clockMass_pos D hp.1
  obtain ⟨clock,mass⟩ := trialCenterClock O D hStart hN' (hR.symm ▸ ht) hp
  obtain ⟨_,_,hH,_,_,hCutoff⟩ := getWindows A v hA (by simpa only [r,hN] using hCap) hv hv₁
  have hΔv : Δ ≤ v := (hΔ.trans (hCutoff 1 le_rfl (by
    rw [one_le_inv₀ (root_pos (show 0 < n by omega))]
    exact root_le (show 0 < n by omega))).2).trans
      (longWindowCutoff_bounds hC hA hv₀.le hv₁ le_rfl).2.2.2
  have hηTrim : η ≤ trimmedMeasure (baseBand O D top A i) W (W/flankFactor A v) :=
    Measure.restrict_le_self.trans coarseRetainedBand_le
  have hηBase : η ≤ baseBand O D top A i := hηTrim.trans Measure.restrict_le_self
  have hηFree : η ≤ freeMeasure D :=
    (hηBase.trans (baseBand_le O D top A i).2).trans Measure.restrict_le_self
  have hηNear : η ≤ (freeMeasure D).restrict (hardNear D i K.far) :=
    Measure.restrict_mono le_rfl (coarseRetainedBand_le.trans
      (Measure.restrict_le_self.trans ((baseBand_le O D top A i).2.trans Measure.restrict_le_self)))
  have hηDom := nearInterior_measure_dom clock mass hηNear
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le _ hηFree
  have row := rows ρ hρ ht O hO ho μ hp F hΔ hL hCap hShort i hv hv₁ hNear U hCoarse
  obtain ⟨P,hPm,hPbd,hPV,hPrim,hMean⟩ := row.mean
  have hPrim' := hPrim.trans (mul_le_mul_of_nonneg_right
    (show Cm ≤ 2*Cm by linarith only [hCm]) (Real.rpow_nonneg hM.le _))
  have hMean' := getMean ρ hρ ht O hO ho μ hp Δ F hΔ hCap hShort i hv hv₁ hΔv
    (by change rankWidth (radius D.N) A ≤ v; rwa [hN]) K.far hNear η hηTrim hηDom P hPm hPbd hPV hPrim'
  obtain ⟨loss,hLoss⟩ := hMean' (by
    intro j E b hTest hE hEm hb hb' hCurv θ
    obtain ⟨linear,quadratic,cubic,terms⟩ := hMean j E b hTest hE hEm hb hb' hCurv
    obtain ⟨hI,hPrice⟩ := terms.error
    have hV : 0 ≤ integratedVariance D θ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hLog : 0 ≤ earlyMeanLog D true j km := by unfold earlyMeanLog; simp; positivity
    exact ⟨hI,hPrice.trans (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg hCm hLog) hb) hV))⟩)
  exact ⟨⟨P,loss,hLoss⟩,row.covariance⟩

theorem early_short_high_near_of_selected_rows {β : ℝ} (hβ : 1 < β) (K : Constants β) (B : ℕ)
    (hRows : ∀ (top C Cw Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ (L₀ Cm km Cr : ℝ) (p : ℕ), 1 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyShortSelectedRowsOn K B p top C Cw Q Cv L₀ Cm km Cr) :
    EarlyShortHighNearVariance β K.far B := by
  apply early_short_high_near_of_summable_rows hβ K B
  intro top C Cw Q Cv hTop hC hCw hQ hCv
  obtain ⟨L₀,Cm,km,Cr,p,hL,hCm,hkm,hCr,h⟩ := hRows top C Cw Q Cv hTop hC hCw hQ hCv
  have hCm₂ : 1 ≤ 2*Cm := by linarith only [hCm]
  have hCtot : 2*Cm ≤ shortMeanResponseConstant top C (2*Cm) := by
    unfold shortMeanResponseConstant
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨L₀,shortMeanResponseConstant top C (2*Cm),km,Cr,p,hL,hCm₂.trans hCtot,hkm,hCr,
    h.to_summable K B p hβ hC hQ hTop hCv (zero_le_one.trans hCm)⟩

end
end SKSharp.UpperFlank
