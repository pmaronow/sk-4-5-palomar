module
public import UShortMeanPrepared
public import UWindowListDensity

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale SKSharp.Path

def shortMeanResponseConstant (top C Cm : ℝ) :=
  Cm+2*(momentConstant top C*(2:ℝ)^7)^2*(1+6*C)

set_option maxHeartbeats 2400000 in
theorem actual_short_mean_of_selected_rows {β top C Q Cv Cm k : ℝ}
    (hβ : 1 < β) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hTop : top ∈ Ioo (0:ℝ) 1)
    (hCv : 0 < Cv) (hCm : 0 ≤ Cm) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let W := width r A
    let d := shortResponseDepth D.N
    ∀ Δ : ℝ, CDFControls D top C Δ → Δ ≤ Q*(root n)^40 →
    A ≤ r^(-(7/20:ℝ)) → A ≤ (ell n)^B →
    ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
    let v := bandValue D.s i
    let ν := baseBand O D top A i
    Δ ≤ v → rankWidth r A ≤ v → ∀ far : ℝ, ScalarNearBandOn D i far Cv →
    ∀ η : Measure Level, η ≤ trimmedMeasure ν W (W/flankFactor A v) →
    η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior) →
    ∀ P : Level → ℝ, Measurable P → BddAbove (range fun q => |P q|) →
    eVariationOn P univ < ⊤ →
    scalarPrimitiveBV P ≤ Cm*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) →
    (∀ (j : ℕ) (E : Set Level) (b : ℝ), shortMeanTestAt D i far j E → E.Nonempty → MeasurableSet E →
      0 ≤ b → b ≤ (9/4)*r*A^(49/50:ℝ)*(2:ℝ)^j →
      (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
      let θ := shortMeanSelected (η.restrict E) r A d j
      Integrable (earlyCorrectedMean D P) θ ∧
        (∫ q, |earlyCorrectedMean D P q| ∂θ) ≤
          Cm*earlyMeanLog D true j k*(earlyMeanScale D true j+b*integratedVariance D θ)) →
    ∃ loss : ℕ → ℝ, ShortMeanSummableInput D η i far (shortMeanResponseConstant top C Cm) k P loss := by
  have hSmall : ∀ᶠ n : ℕ in atTop, (4:ℝ) ≤ (root n)⁻¹ := by
    simpa only [pow_zero,mul_one] using polylog_to_root (by norm_num : (1:ℝ)≤4) 0
  filter_upwards [eventually_ge_atTop (2:ℕ),hSmall,trial_trimmed_replica_moments hβ hC hQ hTop,
    shortResponseDepth_geometry B (J:=2*(Cv+1)) (by positivity)] with n hn hSmall hMom hDepth
  intro ρ hρ ht O hO ho μ hp D r A W d Δ F hΔQ hCap hPoly i hvA hv₁ v ν hΔ hH far hNear
    η hη hDom P hPm hPbd hBV hPrim getRows
  have hN : D.N = n := hO.1
  have hT : D.ρ = ρ := hO.2.2.1
  have hStart : hardStart D.N ≤ D.ρ := by rwa [hN,hT]
  have hρO : hardStart O.N ≤ O.ρ := hStart
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hr : 0 < r := radius_pos D.positiveSize
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hStart
  have hApos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρO hN' (hT.symm ▸ ht) hp
  have hCDF : Continuous (fun q : Level => cdf D q) := by
    rw [show (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  have hFine := fineMeasure_density hn hO hρ (by simpa only [r,A,hN,hT] using hCap)
    (by simpa only [rankCut,A,hN,hT] using hvA) (by simpa only [r,A,v,hN,hT] using hH) hp
  have hν := baseBand_le O D top A i
  have hνB := baseBand_ae O D top A i hCDF
  have hηv : η ≤ ν := hη.trans Measure.restrict_le_self
  have hνF := hν.2.trans Measure.restrict_le_self
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hνF
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hηv.trans hνF)
  let C₂ := (momentConstant top C*(2:ℝ)^7)^2
  have hW : 0 < W := mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hDens : η ≤ ENNReal.ofReal (fineDensity A v) • levelLength := by
    apply (hηv.trans hν.1).trans
    simpa only [r,A,v,hN,hT] using hFine
  have hSmall' : ((2*2:ℕ):ℝ) ≤ (root n)⁻¹ := by simpa only [Nat.reduceMul,Nat.cast_ofNat] using hSmall
  have hνB' : ∀ᵐ q ∂ν, q ∈ closedBand D top (ρ/hardStart n) v := by
    simpa only [ν,A,v,hN,hT] using hνB
  have hη' : η ≤ trimmedMeasure ν (width (radius n) (ρ/hardStart n))
      (width (radius n) (ρ/hardStart n)/flankFactor (ρ/hardStart n) v) := by
    simpa only [W,r,A,hN,hT] using hη
  have hReplica := hMom ρ hρ ht O hO ho μ hp Δ F hΔQ (by simpa only [r,A,hN,hT] using hCap) v
    (by simpa only [A,hN,hT] using hvA) hv₁ hν.1 hνB' hη'
  have hVar : ∀ᵐ q ∂η,(∫ z,centeredSelf D q z^2 ∂physicalLaw D) ≤ C₂*W^2 := by
    filter_upwards [hReplica] with q hq
    exact physical_variance_second_le_replica D hp.1 q hW
      (by simpa only [D,W,r,A,hN,hT,Nat.cast_ofNat] using hq 2 le_rfl hSmall')
  have dh (j : ℕ) (E : Set Level) (hTest : shortMeanTestAt D i far j E) (hE : E.Nonempty) :
      2*upperRankShift r A d ≤ v/upperGrowth A j := by
    have hj := short_mean_test_index D hCv hNear hStart hv₁ hTest hE
    obtain ⟨_,_,hS⟩ := hDepth j (hN ▸ hj) A v hA hPoly hvA
    simpa only [r,d,hN] using hS
  exact ⟨shortMeanRankLoss D A C C₂,short_mean_summable_of_selected D hp.1 F hCm (sq_nonneg _) hDom hΔ hv₁
    hStart P hPm hPbd hBV hPrim (hνB.filter_mono (ae_mono hηv)) hDens hVar dh getRows⟩

end
end SKSharp.UpperFlank
