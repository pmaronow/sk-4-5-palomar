module
public import UEarlyShortSummableRows

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

set_option maxHeartbeats 5500000 in
theorem early_short_high_near_of_summable_rows {β : ℝ} (hβ : 1 < β) (K : Constants β) (B : ℕ)
    (hRows : ∀ (top C Cw Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ (L₀ Cm km Cr : ℝ) (p : ℕ), 1 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyShortSummableRowsOn K B p top C Cw Q Cv L₀ Cm km Cr) :
    EarlyShortHighNearVariance β K.far B := by
  obtain ⟨top,C,Cw,Q,A₀,Cbase,T,hTop,hC,hCw,hQ,hA₀,hCbase,hT,base⟩ := earlyBaseBand_paid hβ
  obtain ⟨Cv,hCv,geom⟩ := actualNearGeometry nativeFarInputs.curvature hβ K
  obtain ⟨L₀,Cm,km,Cr,p,hL₀,hCm,hkm,hCr,rows⟩ := hRows top C Cw Q Cv hTop hC hCw hQ hCv
  obtain ⟨Cmask,hCmask,mask⟩ := early_short_actual_near_mask_summable hβ K hCm hkm
  let G := 4+24*C+Cr+T+1
  let Qphys := 3*C
  let Lpair := shortPairCountConstant Qphys K.far Cv
  let E := max 0 (trimPriceConstant β (3*C)+coarsePriceConstant β)
  have hE : 0 ≤ E := le_max_left _ _
  have hG : 0 < G := by unfold G; positivity
  have hGp : 4+24*C ≤ G := by unfold G; linarith only [hCr,hT]
  have hLpair : 0 ≤ Lpair := by
    unfold Lpair shortPairCountConstant Qphys
    positivity [K.positive.2.2.1]
  obtain ⟨T',hT',thermal⟩ := actual_early_tail_costs hβ (le_max_left (1:ℝ) (3*K.far)) B
  let L := max L₀ A₀
  have hL : 1 ≤ L := hL₀.trans (le_max_left _ _)
  let G' := G+T'
  have hGp' : 4+24*C ≤ G' := hGp.trans (le_add_of_nonneg_right (zero_le_one.trans hT'))
  have hG' : 0 < G' := add_pos_of_pos_of_nonneg hG (zero_le_one.trans hT')
  have hSurvC' : 0 ≤ survivorConstant G' Lpair := by unfold survivorConstant shortLogConstant; positivity
  obtain ⟨Lrec',hLrec',absorb'⟩ := short_absorption_time hSurvC' (p+1)
  let Gtot' := 4*survivorConstant G' Lpair*(1+3*shortLogConstant (p+1))+E+T+Cbase+Cmask+6*T
  have hGtot' : 0 < Gtot' := by unfold Gtot' shortLogConstant; positivity [hSurvC']
  refine ⟨max L Lrec',15003*Gtot',hL.trans (le_max_left _ _),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),base,rows,mask,
    long_trial_window_scales hC hQ hTop,thermal,eventual_near_inverseSize,
    shortResponseDepth_geometry B (J:=0) (by norm_num),
    smallRadius.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
    with n hn getBase getRows getMask getWindows getThermal getInv getDepth hrSmall
  intro ρ hρ _hTilt hBig hSpan hPoly O hO ho μ hp D A
  have hN : D.N = n := hO.1
  have hR : D.ρ = ρ := hO.2.2.1
  subst n
  subst ρ
  let r := radius D.N
  let H := rankWidth r A
  let W := width r A
  let P := pressureBudget D.N
  let Δ := Cw*pressureWidth D
  let b := nativeNearHeight D
  let d := shortResponseDepth D.N
  have hN₀ := D.positiveSize
  have hr : 0 < r := radius_pos D.positiveSize
  have hr₁ : r ≤ 1 := radius_le D.positiveSize
  have hP : 0 ≤ P := pow_nonneg hr.le 4
  have hβD : D.β = β := hO.2.1
  have hρO : hardStart O.N ≤ O.ρ := hρ
  have hρD : 0 < D.ρ := hp.1
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hρ
  have hA' := zero_lt_one.trans_le hA
  have hρA : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hR₁ : D.ρ ≤ 1/2 := by
    rw [hρA]
    calc
      _ ≤ r^2*r^(-(7/20:ℝ)) := mul_le_mul_of_nonneg_left hSpan (sq_nonneg _)
      _ = r^(33/20:ℝ) := by rw [← Real.rpow_natCast r 2,← Real.rpow_add hr]; norm_num
      _ ≤ r := (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num : (1:ℝ) ≤ 33/20)).trans_eq
        (Real.rpow_one _)
      _ ≤ _ := hrSmall
  have hScaleA : A₀ ≤ A := ((le_max_right _ _).trans (le_max_left _ _)).trans hBig.le
  have hRowA : L₀ ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans hBig.le
  have hRecA : Lrec' ≤ A := (le_max_right _ _).trans hBig.le
  have hAbs := absorb' A hRecA
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρO (by omega) hR₁ hp
  have hD : MomentTrial D := ⟨by omega,hβD.symm ▸ hβ,hρD,(native.slope.1 D (trialCenter O) hp).2⟩
  have hInv := getInv D.ρ hρ
  have hCF : Continuous (fun q : Level => cdf D q) := by
    rw [show (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  obtain ⟨F,hΔ,getPaid⟩ := getBase D.ρ hρ hR₁ O hO ho μ hp
  have hPer (i : ℕ) (hi : i ∈ highBandIndices D A) :
      D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i K.far)) ≤
        Gtot'*P*A^(-(1/2000:ℝ)) := by
    let v := bandValue D.s i
    let ν := baseBand O D top A i
    have hv : A^(-(501/500:ℝ)) ≤ v := ((Finset.mem_filter.mp hi).2).le
    have hv₀ : 0 < v := Geometry.bandValue_pos D i
    by_cases hNonempty : (hardNear D i K.far).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty,Measure.restrict_empty,integratedVariance,
        integral_zero_measure,mul_zero]
      positivity
    obtain ⟨q,hq⟩ := hNonempty
    have hv₁ : v ≤ 1 := hq.1.1
    obtain ⟨hRank,hTailBand,hPriceBase⟩ := getPaid hScaleA hSpan i hv hv₁
    obtain ⟨_,_,_,_,_,hCuts⟩ := getWindows A v hA hSpan hv hv₁
    have hΔv : Δ ≤ v :=
      (hΔ.trans (hCuts 1 le_rfl (by
        rw [one_le_inv₀ (root_pos hN₀)]
        exact root_le hN₀)).2).trans
          (longWindowCutoff_bounds hC hA hv₀.le hv₁ le_rfl).2.2.2
    have hFine := fineMeasure_density (by omega) hO hρ hSpan hv hRank hp
    obtain ⟨U,_,_,_,hDense,hTrim⟩ := band_removal_price O D hD clock i F hCF (hβD.symm ▸ hβ.le)
      hA hSpan hv hv₁ hΔv hFine
    have hTrim' :
        (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ν) ≤
        (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂coarseRetainedBand O D top A W i U)+
          E*r^2*A^(-(1001/1000:ℝ)) := by
      have he : trimPriceConstant D.β (3*C)+coarsePriceConstant D.β ≤ E := by rw [hβD]; exact le_max_right _ _
      exact hTrim.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (sq_nonneg r)) (Real.rpow_nonneg hA'.le _)))
    let η₀ := earlyLongOriginal O D top i K.far U
    let S := earlyLongKeep D i K.far C
    let η := earlyLongBand O D top C i K.far U
    have hηTrim : η₀ ≤ trimmedMeasure ν W (W/flankFactor A v) :=
      Measure.restrict_le_self.trans coarseRetainedBand_le
    have hη₀ν := hηTrim.trans Measure.restrict_le_self
    have hDomB := (baseBand_le O D top A i).2
    have hDomF := hDomB.trans Measure.restrict_le_self
    have hη₀F := hη₀ν.trans hDomF
    have hηF : η ≤ freeMeasure D := Measure.restrict_le_self.trans hη₀F
    let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
    let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hDomF
    have hTI := clipTailAt_integrable D H (freeMeasure D)
    have hTail (θ : Measure Level) (hθ : θ ≤ (freeMeasure D).restrict (cdfBand D i)) :
        (∫ q, clipTailAt D H q ∂θ) ≤ T*r^2*A^(-(1001/1000:ℝ)) := by
      have hh := integral_mono_measure hθ (.of_forall (clipTailAt_nonneg D H)) hTI.restrict
      exact (hh.trans hTailBand).trans_eq (by ring)
    obtain ⟨hNear,hGeo⟩ := geom D hβD (by omega) clock mass (actualFree_atomless clock mass) i
    let Pairs := actualCurvaturePairCell D i S Qphys K.far Cv H W b
    have hRow := getRows D.ρ hρ hR₁ O hO ho μ hp F hΔ hRowA hSpan hPoly i hv hv₁ hNear U hDense
    obtain ⟨prim,loss,hMean⟩ := hRow.mean
    obtain ⟨hMaskMeas,hPoint,hMask⟩ := getMask D.ρ hρ hR₁ O hO ho μ hp hSpan i hv hv₁ η₀
      prim loss T hT.le hMean (hTail η₀ (hη₀ν.trans hDomB))
    obtain ⟨qTop,hqTop,hνTop⟩ := closedBand_upper F hv₀ hΔv (baseBand_ae O D top A i hCF)
    have hη₀Top : ∀ᵐ q : Level ∂η₀, (q:ℝ) ≤ Qphys*v :=
      ae_mono hη₀ν (hνTop.mono fun u hu => (show (u:ℝ) ≤ qTop from hu).trans hqTop)
    have hS : MeasurableSet S := hMaskMeas.inter (measurableSet_le measurable_subtype_coe measurable_const)
    have hSub : S ⊆ (hardNear D i K.far ∩ freeSupport D) ∩ physicalInterior :=
      fun _ hq => ⟨⟨hq.1.1.1.1,hq.1.2⟩,hq.1.1.1.2⟩
    have hSphys : ∀ q ∈ S, (q:ℝ) ≤ Qphys*v := fun _ hq => hq.2
    have hKeep : ∀ q ∈ S, varianceMap D q ∉ curvatureSelection D (scalarNearBand D i K.far) b :=
      fun _ hq hk => hq.1.1.2 ⟨Or.inl hk,hq.1.1.1.2⟩
    have hClose : ∀ q ∈ S, |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4 :=
      fun q hq => (hPoint q hq.1).2
    have hAE : ∀ᵐ q ∂η, q ∈ S := ae_restrict_mem hS
    have hηCut : η₀.restrict Sᶜ = η₀.restrict (earlyNearKeep D i K.far)ᶜ := by
      apply Measure.restrict_congr_set
      filter_upwards [hη₀Top] with q hq
      apply propext
      change (¬(q ∈ earlyNearKeep D i K.far ∧ (q:ℝ) ≤ Qphys*v)) ↔ ¬ q ∈ earlyNearKeep D i K.far
      exact ⟨fun h hq' => h ⟨hq',hq⟩,fun h hp => h hp.1⟩
    have hDom : η ≤ (freeMeasure D).restrict (cdfBand D i) :=
      Measure.restrict_le_self.trans (hη₀ν.trans hDomB)
    let _ : IsFiniteMeasure η := isFiniteMeasure_of_le _ hηF
    have hRange : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ max 1 (3*K.far)*v := by
      filter_upwards [hAE] with q hq
      have hq' := hSub hq
      have hMean : expectedSelfOverlap D q ≤ (3*K.far)*v :=
        (mean_le_three_varianceMap D (by omega) hR₁ hq'.1.2).trans
        ((mul_le_mul_of_nonneg_left hq'.1.1.2 (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
      exact hMean.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv₀.le)
    obtain ⟨_,_,_,_,hTherm,hSeedTail⟩ := getThermal D.ρ hρ hR₁ O hO ho μ hp
      hPoly i hv hv₁ η hDom hRange
    obtain ⟨_,_,hEnd⟩ := getDepth 0 (by norm_num) A v hA hPoly hv
    have hDensity : η ≤ ENNReal.ofReal (fineDensity A v) • levelLength :=
      (Measure.restrict_le_self.trans (hη₀ν.trans (baseBand_le O D top A i).1)).trans hFine
    have hBand : ∀ᵐ q ∂η, q ∈ closedBand D top A v :=
      (baseBand_ae O D top A i hCF).filter_mono (ae_mono (Measure.restrict_le_self.trans hη₀ν))
    have hG'T : T' ≤ G' := le_add_of_nonneg_left hG.le
    have hTT : T'*r^2*A^(-(1001/1000:ℝ)) ≤ G'*r^2*A^(-(1001/1000:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG'T (sq_nonneg _)) (Real.rpow_nonneg hA'.le _)
    have hCut' := actual_short_band_of_rows D hD hn hρ hR₁ hInv clock mass
      (show 0 ≤ Qphys by positivity) K.positive.2.2.1.le hCv F i hv₁ hΔv hNear S hS hSub hSphys
      hKeep hClose η hDom hAE d p hGp' hRank hEnd hBand hDensity
      (hTherm.trans hTT) (hSeedTail.trans hTT) hAbs
      (fun j hj hGeom hHist => (hRow.covariance j hj hGeom hHist).mono hA hρD
        (by unfold G' G; linarith only [hT,hT',hC]))
    have hMask' : D.ρ*integratedVariance D (η₀.restrict Sᶜ) ≤ (Cmask+6*T)*P*A^(-(1/2000:ℝ)) :=
      hηCut.symm ▸ hMask
    have hBound := early_near_band_from_near_survivor O D hρD hr hA hρA i K.far U hS
      (hPriceBase K.far) hTrim' (hTail ν hDomB) hMask' hCut'
    have hSmall : P*A^(-(1/1000:ℝ)) ≤ P*A^(-(1/2000:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP
    let Csurv' := 4*survivorConstant G' Lpair*(1+3*shortLogConstant (p+1))
    change D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i K.far)) ≤
      (Csurv'+E+T)*P*A^(-(1/1000:ℝ))+(Cbase*(P*A^(-(1/1000:ℝ)))+(Cmask+6*T)*P*A^(-(1/2000:ℝ))) at hBound
    unfold Gtot'
    have hcs : 0 ≤ Csurv' := by unfold Csurv' shortLogConstant; positivity
    nlinarith only [hBound,mul_le_mul_of_nonneg_left hSmall
      (show 0 ≤ Csurv'+E+T+Cbase by positivity)]
  have hAll := sum_high_near_prices D hρD hA hGtot'.le (fun _ => 0)
    (fun i hi => (hPer i hi).trans_eq (by ring))
  rw [Finset.sum_const_zero,add_zero] at hAll
  have hd : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg
    D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  exact hAll.trans ((le_add_of_nonneg_right (show 0 ≤ D.ρ*defect D/4 from
    div_nonneg (mul_nonneg hρD.le hd) (by norm_num))).trans_eq (by ring))

end
end SKSharp.UpperFlank
