module
public import Release
public import Center
public import StablePowers
public import QuantitativePaper.VectorInterpolationDefect

@[expose] public section

open SKUpper Filter MeasureTheory Set
namespace SKSharp
noncomputable section

def MiddleVariance (β : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ < scheduledTilt n →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      ρ * integratedVariance D (freeMeasure D) ≤
        K * (pressureBudget n * (ρ / hardStart n)^(-(1/10000:ℝ))) + ρ * defect D / 2

def SummableTrials (β : ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ x : ℝ, hardStart n ≤ x → x < 1 →
    ∃ D : Trial, AtTimeSumNode n β x D ∧
      fieldFunctional D.N D.β D.ρ D.s D.profile.val - timeSumMinimum n β x +
        x * (β^2 / 4 * defect D) ≤ C * pressureBudget n * (x / hardStart n)^(-ε)

theorem eventuallyClip {C d : ℝ} (hc : 0 < C) (hd : 0 ≤ d) :
    ∀ᶠ n : ℕ in atTop, C * logSize n ^ d ≤ (n:ℝ) ^ (1/1000:ℝ) := by
  obtain ⟨N,hN⟩ := native.decay d (1/1000) (1/C) hd (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨hn',hle⟩ := hN n hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  change logSize n ^ d * (n:ℝ) ^ (-(1/1000:ℝ)) ≤ _ at hle
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv] at hle
  have h := (div_le_div_iff₀ (by positivity) hc).mp hle
  rwa [mul_comm,one_mul] at h

theorem eventuallyConst {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ) ^ (1/1000:ℝ) := by
  simpa using (eventuallyClip hc (show (0:ℝ) ≤ 0 by norm_num))

theorem stableTrial {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ O : Trial, O.N = n → O.β = β →
    O.s = scheduledFloor n β → scheduledTilt n ≤ O.ρ → O.ρ < 1 → Ordinary O →
    O.ρ * defect O ≤ 5 * pressureBudget n * (O.ρ / hardStart n)^(-(1/10000:ℝ)) := by
  obtain ⟨C,hC,nC,hc⟩ := native.stable β hβ
  obtain ⟨B,hB,nB,hb⟩ := native.trace.2.2 β hβ
  filter_upwards [eventually_ge_atTop (max 2 (max nC nB)),
    eventuallyClip hC hC.le, eventuallyClip hB hB.le, eventuallyConst hB,
    eventuallyConst (zero_lt_one.trans hβ)] with n hn hC' hB' hB'' ht
  intro O hN hβO hs hρ h1 hord
  subst n
  have hn1 : 1 ≤ (O.N:ℝ) := by exact_mod_cast (show 1 ≤ O.N by omega)
  have hstable : StableOrdinary O := by
    refine ⟨hβO.symm ▸ hβ,by omega,by rw [hβO,hs],⟨?_,h1⟩,hord⟩
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (show -(1/6:ℝ) ≤ -(4/25:ℝ)
      by norm_num)).trans hρ
  obtain ⟨hw,_,hd⟩ := hc O (by omega) hβO hstable
  have hh := hb O (by omega) hβO hstable
  have hn0 := zero_lt_one.trans_le hn1
  have hr : 0 < O.ρ := (stableTimeRange O hstable).1
  have hd0 : 0 ≤ defect O :=
    QuantitativePaper.vectorInterpolationDefect_nonneg O.positiveSize
      O.profile.val O.s O.β (oldTime O) (oldTimeBound O)
  have hp : pressureBudget O.N = (O.N:ℝ)^(-(4/5:ℝ)) := by
    unfold pressureBudget endpointWidth
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hw0 : 0 ≤ 1 + rootWidthTerm β O.profile.val / O.s := by
    have h0 : 0 ≤ rootWidthTerm β O.profile.val := by
      have he : 0 ≤ scalarExcess β O.profile.val := by
        unfold scalarExcess
        apply sub_nonneg.mpr
        rw [Paper.parisiPDEValue_eq_finiteStep β (zero_lt_one.trans hβ).ne' 0]
        exact Paper.parisiValue_le_parisiPDEFunctional β (zero_lt_one.trans hβ).ne' 0 _
      unfold rootWidthTerm
      positivity
    exact add_nonneg zero_le_one (div_nonneg h0 O.floorRange.1.le)
  have hratio : 0 ≤ defectRatio O := by unfold defectRatio; rw [hp]; positivity
  rw [hp] at hd ⊢
  apply stablePower hn1 hρ h1.le ht hd0 (W := 1 + rootWidthTerm β O.profile.val / O.s)
  · exact hd.trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  · have hw' := hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    unfold defectRatio at hw'
    rwa [hp] at hw'
  · have h0 : 0 ≤ ((O.N:ℝ) * O.s)⁻¹ +
        (1 + rootWidthTerm β O.profile.val / O.s) / ((O.N:ℝ) * O.ρ) :=
      add_nonneg (inv_nonneg.mpr (mul_nonneg hn0.le O.floorRange.1.le))
        (div_nonneg hw0 (by positivity))
    have hh' := hh.trans (add_le_add (mul_le_mul_of_nonneg_right hB'' (by positivity))
      (mul_le_mul_of_nonneg_right hB' h0))
    change O.s = (O.N:ℝ)^(-(4/25:ℝ)) / β at hs
    rw [← hs]
    exact hh'

theorem mismatch (D : Trial) (C : ℝ → ℝ) (h : Penalized D C) :
    (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) =
      rankDistanceSq D.s (canonicalFreeRank D) C := by
  have hm : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hmq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hmc := (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D)).measurable
  rw [← hm]
  refine (integral_map hmq.aemeasurable ((hmc.sub measurable_subtype_coe).pow_const 2).aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  filter_upwards [native.contact.2 D C h] with w hw
  change (expectedSelfOverlap D (freeQuantile D w) - canonicalFreeRank D w)^2 =
    (canonicalFreeRank D w - C w)^2
  congr 1
  linarith only [hw]

theorem thermalTrial {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : Trial) (C : ℝ → ℝ), D.N = n → D.β = β →
    D.s = scheduledFloor n β → Penalized D C →
    D.ρ * (∫ q, thermalSquare D q ∂freeMeasure D) ≤
      pressureBudget n * (D.ρ / hardStart n)^(-(1/10000:ℝ)) := by
  obtain ⟨A,hA,ht⟩ := native.thermal.2 β (zero_lt_one.trans hβ)
  filter_upwards [eventually_ge_atTop 2,eventuallyClip hA (show (0:ℝ) ≤ 2 by norm_num)]
    with n hn ha
  intro D C hN hβD hs hp
  subst n
  have hρ := hp.1
  have hmoment : MomentTrial D :=
    ⟨hn, hβD.symm ▸ hβ, hρ, (native.slope.1 D C hp).2⟩
  have hfloor (q : Level) : D.s ≤ cdf D q :=
    QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
  have hu : {q : Level | D.s ≤ cdf D q} = univ := eq_univ_of_forall hfloor
  have htherm := (ht D hβD hmoment).2 D.s D.floorRange.1
  rw [hu,Measure.restrict_univ] at htherm
  have hx := physicalTraceDecompositionV3 D hρ
  have hcost : (∫ q, thermalSquare D q ∂freeMeasure D) ≤
      A * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * D.s) := by
    refine (integral_mono hx.thermalIntegrable hx.combinedThermalIntegrable ?_).trans htherm
    intro q
    have hl : 0 ≤ longitudinal D q := integral_nonneg fun _ => sq_nonneg _
    exact le_add_of_nonneg_left hl
  rw [Real.rpow_two] at ha
  have hd : 0 < clockMass D.N D.β D.ρ * D.s := by
    have hN' := D.positiveSize
    have hb := D.positiveBeta
    have hsa := D.floorRange.1
    unfold clockMass fieldSpeed
    positivity
  have hbound := hcost.trans (div_le_div_of_nonneg_right ha hd.le)
  rw [hs,hβD] at hbound
  have hn1 : 1 ≤ (D.N:ℝ) := by exact_mod_cast (show 1 ≤ D.N by omega)
  have hnb := zero_lt_one.trans_le hn1
  unfold pressureBudget endpointWidth
  rw [← Real.rpow_mul_natCast hnb.le,
    show -(1/5:ℝ)*((4:ℕ):ℝ) = -(4/5:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left hbound hρ.le).trans (thermalPower hn1 hρ D.timeRange.2 hβ)

theorem trials_of_variance {β : ℝ} (hβ : 1 < β) (h : MiddleVariance β) : SummableTrials β := by
  obtain ⟨K,hK,hvar⟩ := h
  have hβ0 := zero_lt_one.trans hβ
  have ht : Tendsto scheduledTilt atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (4/25:ℝ))).comp tendsto_natCast_atTop_atTop
  let B := max (β^2/2*((K+1018)+1)) (β^2/4 * 5)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1/10000,B,by norm_num,hB,?_⟩
  filter_upwards [eventually_ge_atTop 2, ht.eventually_lt_const (half_pos hβ0),
    stableTrial hβ,thermalTrial hβ,hvar] with n hn hn' hs ht' hc
  intro x hx hx1
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := (pow_pos (Real.rpow_pos_of_pos hn0 _) 2).trans_le hx
  have hfloor : scheduledFloor n β ∈ Ioc (0:ℝ) (1/2) := by
    refine ⟨div_pos (Real.rpow_pos_of_pos hn0 _) hβ0,(div_le_iff₀ hβ0).mpr ?_⟩
    linarith
  obtain ⟨O,hN,hb,hr,hS,ho⟩ := native.attainment n β x (scheduledFloor n β) hn hβ
    ⟨hx0.le,hx1.le⟩ hfloor
  have hmin : timeSumMinimum n β x =
      fieldFunctional O.N O.β O.ρ O.s O.profile.val := by
    rw [← ordinary_fieldMinimum_eq O ho,hN,hb,hr,hS]
    rfl
  let P := pressureBudget n * (x / hardStart n)^(-(1/10000:ℝ))
  have hp : 0 ≤ P := by
    unfold P pressureBudget hardStart endpointWidth
    positivity
  change ∃ D : Trial, AtTimeSumNode n β x D ∧
      fieldFunctional D.N D.β D.ρ D.s D.profile.val - timeSumMinimum n β x +
        x * (β^2 / 4 * defect D) ≤ B * pressureBudget n * (x / hardStart n)^(-(1/10000:ℝ))
  simp only [show B * pressureBudget n * (x / hardStart n)^(-(1/10000:ℝ)) = B * P
    from mul_assoc _ _ _]
  by_cases hy : scheduledTilt n ≤ x
  · refine ⟨O,⟨hN,hb,hr,hS⟩,?_⟩
    have hd := hs O hN hb hS (hr.symm ▸ hy) (hr.symm ▸ hx1) ho
    rw [hr,mul_assoc] at hd
    change x * defect O ≤ 5 * P at hd
    rw [hmin,sub_self,zero_add]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg β)] :
      x * (β^2 / 4 * defect O) ≤ β^2/4 * 5 * P)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  let C := trialCenter O
  have htime : hardStart O.N ≤ O.ρ := by rwa [hN,hr]
  have hC : IsCenter O.s C := (centerValid O htime).1
  have hv := hc x hx (lt_of_not_ge hy) O ⟨hN,hb,hr,hS⟩ ho
  have hpay := centerPaid O htime
  rw [hr,hN] at hpay
  obtain ⟨μ,hμ⟩ := native.contact.1 O C (hr.symm ▸ hx0) hC
  let D := atProfile O μ
  have hD : Penalized D C := hμ
  refine ⟨D,⟨hN,hb,hr,hS⟩,?_⟩
  have heq := (physicalTraceDecompositionV3 D hD.1).defect_eq
  rw [mismatch D C hD] at heq
  have hw := ht' D C hN hb hS hD
  have hxr : D.ρ = x := hr
  rw [hxr] at hw
  let obj := fieldFunctional D.N D.β D.ρ D.s D.profile.val - timeSumMinimum n β x
  have ho' : 0 ≤ obj := by unfold obj; rw [hmin]; exact sub_nonneg.mpr (ho μ)
  have hpen : obj + β^2*x/4 * rankDistanceSq D.s (canonicalFreeRank D) C ≤
      β^2*x/4 * rankDistanceSq O.s (canonicalFreeRank O) C := by
    have hpc := hD.2.2 O.profile
    change fieldFunctional D.N D.β D.ρ D.s D.profile.val +
        fieldSpeed D.β D.ρ / 4 * rankDistanceSq D.s (canonicalFreeRank D) C ≤
      fieldFunctional O.N O.β O.ρ O.s O.profile.val +
        fieldSpeed D.β D.ρ / 4 * rankDistanceSq O.s (canonicalFreeRank O) C at hpc
    have hfs : fieldSpeed D.β D.ρ = β^2*x := by
      change O.β^2 * O.ρ = _
      rw [hb,hr]
    rw [hfs] at hpc
    unfold obj
    rw [hmin]
    linarith only [hpc]
  have hvs : x * (rankDistanceSq O.s (canonicalFreeRank O) C +
      integratedVariance D (freeMeasure D)) ≤ (K+1018)*P + x * defect D / 2 := by
    have hm : x * integratedVariance D (freeMeasure D) ≤ K*P + x*defect D/2 := hv μ hμ
    have hp' : x * rankDistanceSq O.s (canonicalFreeRank O) C ≤ 1018 * P := hpay
    linarith only [hp',hm]
  exact (middleAlgebra (sq_nonneg β) ho' heq hpen hw hvs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

end
end SKSharp
