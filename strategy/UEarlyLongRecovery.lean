module
public import UEarlyLongRows

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

set_option maxHeartbeats 5500000 in
theorem early_long_high_near_of_rows {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (hRows : ∀ (top C Cw Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ Bmin Cm km Cr kr : ℝ, 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyLongRowsOn K top C Cw Q Cv Bmin Cm km Cr kr) :
    ∃ B : ℝ, 100 ≤ B ∧ EarlyLongHighNearVariance β K.far B := by
  obtain ⟨top,C,Cw,Q,A₀,Cbase,T,hTop,hC,hCw,hQ,hA₀,hCbase,hT,base⟩ := earlyBaseBand_paid hβ
  obtain ⟨Cv,hCv,geom⟩ := actualNearGeometry nativeFarInputs.curvature hβ K
  obtain ⟨Bmin,Cm,km,Cr,kr,hCm,hkm,hCr,rows⟩ := hRows top C Cw Q Cv hTop hC hCw hQ hCv
  obtain ⟨Brec,hBrec,rec⟩ := long_band_recovery (kr := kr) hβ K.positive.2.2.1.le
    (show 0 ≤ 3*C by positivity) hCv hCr
  obtain ⟨Cmask,hCmask,mask⟩ := early_actual_near_mask hβ K hCm hkm
  let B := max (max Bmin Brec) (max 100 (2000*(km+1)))
  let E := max 0 (trimPriceConstant β (3*C)+coarsePriceConstant β)
  let G := 32+E+T+Cbase+Cmask+6*T
  have hE : 0 ≤ E := le_max_left _ _
  have hG : 0 < G := by unfold G; positivity
  have hB : 100 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B,hB,15003*G,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),base,rows,rec,mask,long_trial_window_scales hC hQ hTop,
    early_trial_cone hβ hTop hC hQ,eventual_near_inverseSize,
    ell_tendsto.eventually_ge_atTop A₀,smallRadius.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
    with n hn getBase getRows getRec getMask getWindows getCone getInv hEll hrSmall
  intro ρ hρ _hTilt hBig hSpan O hO ho μ hp D A
  have hN : D.N = n := hO.1
  have hR : D.ρ = ρ := hO.2.2.1
  subst n
  subst ρ
  let r := radius D.N
  let H := rankWidth r A
  let W := width r A
  let L := logSize D.N
  let P := pressureBudget D.N
  let Δ := Cw*pressureWidth D
  let Qphys := 3*C
  let b := nativeNearHeight D
  have hN₀ := D.positiveSize
  have hr : 0 < r := radius_pos D.positiveSize
  have hr₁ : r ≤ 1 := radius_le D.positiveSize
  have hP : 0 ≤ P := pow_nonneg hr.le 4
  have hL : 1 ≤ L := upperLogSize_ge_one _
  have hLp := zero_lt_one.trans_le hL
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
  have hScaleA : A₀ ≤ A := by
    refine (hEll.trans (ell_le_logSize hN₀)).trans ?_
    have hPow := Real.rpow_le_rpow_of_exponent_le hL (show (1:ℝ) ≤ B by linarith only [hB])
    rw [Real.rpow_one] at hPow
    exact hPow.trans hBig
  have hRecA : L^Brec ≤ A := (Real.rpow_le_rpow_of_exponent_le hL
    (show Brec ≤ B from (le_max_right _ _).trans (le_max_left _ _))).trans hBig
  have hRowA : L^Bmin ≤ A := (Real.rpow_le_rpow_of_exponent_le hL
    (show Bmin ≤ B from (le_max_left _ _).trans (le_max_left _ _))).trans hBig
  have hConeA : L^(100:ℝ) ≤ A := (Real.rpow_le_rpow_of_exponent_le hL hB).trans hBig
  have hMeanLog : L^km ≤ A^(1/2000:ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hLp.le _) hBig (by norm_num : 0 ≤ (1/2000:ℝ))
    rw [← Real.rpow_mul hLp.le] at h
    exact (Real.rpow_le_rpow_of_exponent_le hL (by
      have hh : 2000*(km+1) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [hh])).trans h
  have hHs : H ≤ W := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρO hn hR₁ hp
  have hD : MomentTrial D := ⟨hn,hβD.symm ▸ hβ,hρD,(native.slope.1 D (trialCenter O) hp).2⟩
  have hInv := getInv D.ρ hρ
  have hκ := responseFactor_abs_le_one hn clock
  have hs : D.s = scheduledFloor D.N β := hO.2.2.2
  have hCF : Continuous (fun q : Level => cdf D q) := by
    rw [show (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D from
      funext fun q => (mass.1 q).1.symm]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  obtain ⟨F,hΔ,getPaid⟩ := getBase D.ρ hρ hR₁ O hO ho μ hp
  have hPer (i : ℕ) (hi : i ∈ highBandIndices D A) :
      D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i K.far)) ≤
        G*P*A^(-(1/2000:ℝ)) := by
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
    have hFine := fineMeasure_density hn hO hρ hSpan hv hRank hp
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
    obtain ⟨hNear,hGeo⟩ := geom D hβD hn clock mass (actualFree_atomless clock mass) i
    let Pairs := actualCurvaturePairCell D i S Qphys K.far Cv H W b
    have hRow := getRows D.ρ hρ hR₁ O hO ho μ hp F hΔ hRowA hSpan i hv hv₁ hNear U hDense
    obtain ⟨prim,hMean⟩ := hRow.mean
    obtain ⟨hMaskMeas,hPoint,hMask⟩ := getMask D.ρ hρ hR₁ O hO ho μ hp hSpan i hv hv₁ η₀
      false prim T hT.le hMean (fun _ => hMeanLog) (hTail η₀ (hη₀ν.trans hDomB))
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
    have hCut := getRec D rfl hβD hD hρ hR₁ hInv hκ hs hRecA clock mass i hv₁ hNear S hS hSub
      hSphys hKeep hClose η hηF hAE W hHs (fun j hj hGeom => by
        have hCone := getCone D.ρ hρ hR₁ O hO ho μ hp Δ F hΔ hConeA hSpan i hv hv₁
          (Measure.restrict_le_self.trans hηTrim : η ≤ trimmedMeasure ν W (W/flankFactor A v)) hGeom.later
        exact hRow.covariance j hj hGeom hCone)
    have hCut' : D.ρ*integratedVariance D η ≤ 32*r^4*A^(-(1/1000:ℝ)) :=
      hCut.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity))
    have hMask' : D.ρ*integratedVariance D (η₀.restrict Sᶜ) ≤ (Cmask+6*T)*P*A^(-(1/2000:ℝ)) :=
      hηCut.symm ▸ hMask
    have hBound := early_near_band_from_near_survivor O D hρD hr hA hρA i K.far U hS
      (hPriceBase K.far) hTrim' (hTail ν hDomB) hMask' hCut'
    have hSmall : P*A^(-(1/1000:ℝ)) ≤ P*A^(-(1/2000:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP
    change D.ρ*integratedVariance D ((freeMeasure D).restrict (hardNear D i K.far)) ≤
      (32+E+T)*P*A^(-(1/1000:ℝ))+(Cbase*(P*A^(-(1/1000:ℝ)))+(Cmask+6*T)*P*A^(-(1/2000:ℝ))) at hBound
    unfold G
    nlinarith only [hBound,mul_le_mul_of_nonneg_left hSmall
      (show 0 ≤ 32+E+T+Cbase by positivity)]
  have hAll := sum_high_near_prices D hρD hA hG.le (fun _ => 0)
    (fun i hi => (hPer i hi).trans_eq (by ring))
  rwa [Finset.sum_const_zero,add_zero] at hAll

end
end SKSharp.UpperFlank
