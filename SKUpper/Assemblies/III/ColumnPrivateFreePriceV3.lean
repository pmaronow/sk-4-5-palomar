module
public import SKUpper.Statements.III.ColumnPrivateScoreV3
public import SKUpper.Statements.II.UnaryPin
public import SKUpper.Statements.I.PenalizedSlope
import all SKUpper.Assemblies.III.ColumnPrivateDifferenceV2
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal BigOperators Topology

namespace SKUpper

open private momentTrial_of_column_scope from SKUpper.Assemblies.III.ColumnPrivateDifferenceV2

private theorem thermal_nonneg (D : Trial) (q : Level) :
    0 ≤ longitudinal D q + physicalThermalSquare D q :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private theorem measurable_selfOverlap (D : Trial) :
    Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) := by
  have hY : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2 - (z.1 : ℝ)) :=
    measurable_uncurry_vectorCenteredSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun z : Level × Sample D => (z.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have h := hY.add hq
  change Measurable (fun z : Level × Sample D => (selfOverlap D z.1 z.2 - (z.1 : ℝ)) + z.1) at h
  simpa only [sub_add_cancel] using h

private theorem measurable_longitudinal (D : Trial) : Measurable (longitudinal D) := by
  let : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hX : Measurable (fun z : Level × Sample D => spinScore D z.1 z.2) :=
    measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
  exact (((hX.sub ((measurable_selfOverlap D).div_const 2)).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := physicalLaw D)).measurable

private theorem measurable_thermal (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun q => longitudinal D q + physicalThermalSquare D q) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let μ := D.profile.val
  let Q := physicalLaw D
  let τ := oldTime D
  let : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability μ D.β τ D.s ht.le
  let j := foundationMeanCovariance (n := D.N) μ D.β τ D.s ht.le
  let a := foundationThermalTrace (n := D.N) μ D.β τ D.s ht.le
  have hj (q : Level) : longitudinal D q = j q := by
    let m := vectorSpinPast D.N (q : ℝ).toNNReal
    let X := spinScore D q
    have h := condExp_vectorMeasureOverlapScore (n := D.N) μ D.β τ D.s
      D.positiveBeta.ne' ht q
    change Q[X | m] =ᵐ[Q] fun z => selfOverlap D q z / 2 at h
    calc
      longitudinal D q = ∫ z, (X z - Q[X | m] z) ^ 2 ∂Q := by
        apply integral_congr_ae
        filter_upwards [h] with z hz
        simp only [centeredScore, ← hz, X]
      _ = ∫ z, ProbabilityTheory.condVar m X Q z ∂Q := by
        rw [ProbabilityTheory.condVar, integral_condExp (vectorSpinPast_le D.N _)]
        rfl
      _ = j q := integral_congr_ae
        (condVar_vectorMeasureOverlapScore (n := D.N) μ D.β τ D.s D.positiveBeta.ne' ht q)
  have hth (q : Level) : physicalThermalSquare D q = a q + 2 * j q :=
    vectorConditionalReplica_centered_square_thermal D.positiveSize μ D.β τ D.s
      D.positiveBeta.ne' ht q
  have ha : Measurable a :=
    (measurable_integral_vectorMeasureSpinCovariance_trace_square μ D.β τ D.s ht.le).div_const _
  simp_rw [hth, ← hj]
  exact (measurable_longitudinal D).add (ha.add ((measurable_longitudinal D).const_mul 2))

private theorem cdf_inv_integral (D : Trial) :
    Integrable (fun q : Level => (cdf D q)⁻¹) (freeMeasure D) ∧
      (∫ q, (cdf D q)⁻¹ ∂freeMeasure D) ≤ -Real.log D.s := by
  let ν := freeMeasure D
  let η := freeRanks D.s
  let Q := freeQuantile D
  have hs := D.floorRange.1
  have hs₁ : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have hmap : η.map Q = ν := parisiFreeQuantile_printed_open_map _ _
  have hc : Measurable (fun q : Level => (cdf D q)⁻¹) :=
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe).inv
  have hpos (q : Level) : 0 < cdf D q :=
    hs.trans_le (scalarFloor_cdf_lower D.profile.property q.2.1)
  have hi : Integrable (fun q : Level => (cdf D q)⁻¹) ν := by
    let : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
    refine Integrable.of_bound hc.aestronglyMeasurable D.s⁻¹ (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos q).le)]
    exact (inv_le_inv₀ (hpos q) hs).2 (scalarFloor_cdf_lower D.profile.property q.2.1)
  refine ⟨hi, ?_⟩
  have hg : ContinuousOn (fun w : ℝ => (w + D.s)⁻¹) (Icc 0 (1 - D.s)) :=
    (continuous_id.add continuous_const).continuousOn.inv₀ fun w hw =>
      (add_pos_of_nonneg_of_pos hw.1 hs).ne'
  have hgi : Integrable (fun w : ℝ => (w + D.s)⁻¹) η :=
    hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlower : ∀ᵐ w ∂η, (cdf D (Q w))⁻¹ ≤ (w + D.s)⁻¹ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1 - D.s))] with w hw
    apply (inv_le_inv₀ (hpos (Q w)) (add_pos hw.1 hs)).2
    rw [add_comm w D.s]
    exact parisiFreeQuantile_printed_cumulative D.profile.val D.s ⟨hs.le, hs₁⟩ hw
  change (∫ q, (cdf D q)⁻¹ ∂ν) ≤ -Real.log D.s
  rw [← hmap, integral_map hQ.aemeasurable hc.aestronglyMeasurable]
  have hiQ := hi
  rw [← hmap] at hiQ
  calc
    _ ≤ ∫ w, (w + D.s)⁻¹ ∂η :=
      integral_mono_ae (hiQ.comp_measurable hQ) hgi hlower
    _ = ∫ w in (0 : ℝ)..(1 - D.s), (w + D.s)⁻¹ := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs₁), integral_Ioc_eq_integral_Ioo]
      rfl
    _ = -Real.log D.s := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel,
        integral_inv_of_pos hs zero_lt_one, one_div, Real.log_inv]

private theorem thermal_root_integral (thermal : BandThermalTraceStatement)
    {β : ℝ} (hβ : 0 < β) :
    ∃ B b : ℝ, 0 < B ∧ 0 ≤ b ∧ ∀ (D : Trial), D.β = β → MomentTrial D →
      Integrable (fun q => Real.sqrt (longitudinal D q + physicalThermalSquare D q)) (freeMeasure D) ∧
      (∫ q, Real.sqrt (longitudinal D q + physicalThermalSquare D q) ∂freeMeasure D) ≤
        B * logSize D.N ^ b * (-Real.log D.s) / Real.sqrt (clockMass D.N D.β D.ρ) := by
  obtain ⟨C, hC, hbnd⟩ := thermal.2 β hβ
  refine ⟨Real.sqrt C, C / 2, Real.sqrt_pos.2 hC, by positivity, ?_⟩
  intro D hD hMoment
  let R := fun q => Real.sqrt (longitudinal D q + physicalThermalSquare D q)
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hM : 0 < M := mul_pos hN (mul_pos (sq_pos_of_pos D.positiveBeta) hMoment.2.2.1)
  have hL : 0 < L := by
    unfold L logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (D.N : ℝ) by linarith)]
  let A := Real.sqrt C * L ^ (C / 2) / Real.sqrt M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpoint : ∀ᵐ q ∂freeMeasure D, ‖R q‖ ≤ A * (cdf D q)⁻¹ := by
    filter_upwards [Measure.measure_compl_support (μ := freeMeasure D)] with q hq
    have hc : 0 < cdf D q := D.floorRange.1.trans_le
      (scalarFloor_cdf_lower D.profile.property q.2.1)
    have hp := Real.sqrt_le_sqrt ((hbnd D hD hMoment).1 q hq)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hM.le, Real.sqrt_sq hc.le,
      Real.sqrt_mul hC.le] at hp
    rw [show √(logSize D.N ^ C) = L ^ (C / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      congr 1
      ring] at hp
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only [R, A]
    exact hp.trans_eq (by ring)
  obtain ⟨hi, hJ⟩ := cdf_inv_integral D
  have hRi : Integrable R (freeMeasure D) :=
    (hi.const_mul A).mono' (measurable_thermal D hMoment.2.2.1).sqrt.aestronglyMeasurable hpoint
  refine ⟨hRi, ?_⟩
  calc
    (∫ q, R q ∂freeMeasure D) ≤ ∫ q, A * (cdf D q)⁻¹ ∂freeMeasure D :=
      integral_mono_ae hRi (hi.const_mul A) (hpoint.mono fun q hq => (le_abs_self _).trans hq)
    _ ≤ A * (-Real.log D.s) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hJ hA
    _ = _ := by dsimp only [A, M, L]; ring

theorem columnPrivateFullFreeThermalPriceV3 (thermal : BandThermalTraceStatement)
    (slope : PenalizedSlopeStatement) {β C₀ : ℝ} (hβ : 1 < β) (hC₀ : 0 < C₀) :
    ∃ B b : ℝ, 0 < B ∧ 0 ≤ b ∧ ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      D.β = β → SectionFive D K tag → (D.N : ℝ) ^ (-C₀) ≤ D.s →
      (∫ q, Real.sqrt (longitudinal D q + physicalThermalSquare D q) ∂freeMeasure D) ≤
        B * logSize D.N ^ b / Real.sqrt (clockMass D.N D.β D.ρ) := by
  obtain ⟨A, a, hA, ha, htrace⟩ := thermal_root_integral thermal (zero_lt_one.trans hβ)
  refine ⟨A * C₀, a + 1, mul_pos hA hC₀, by positivity, ?_⟩
  intro D K tag hD hsection hs
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  have hL : 0 < logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (D.N : ℝ) by linarith)]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN _) hs
  rw [Real.log_rpow hN] at hlog
  have hfloor : -Real.log D.s ≤ C₀ * logSize D.N := by
    have hcomp := Real.log_le_log hN (show (D.N : ℝ) ≤ 2 + (D.N : ℝ) by linarith)
    have h := mul_le_mul_of_nonneg_left hcomp hC₀.le
    unfold logSize
    rw [mul_add]
    linarith only [hlog, h, hC₀]
  calc
    _ ≤ A * logSize D.N ^ a * (-Real.log D.s) / Real.sqrt (clockMass D.N D.β D.ρ) :=
      (htrace D hD (momentTrial_of_column_scope slope D K tag hsection)).2
    _ ≤ A * logSize D.N ^ a * (C₀ * logSize D.N) / Real.sqrt (clockMass D.N D.β D.ρ) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]; ring

private theorem measurable_column_cdf (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem mem_cdfBand {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j := by
  constructor
  · rintro ⟨_, hlow, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlow, hhi⟩
    · exact ⟨hlow, by rw [heq]; exact h⟩
  · exact fun h => ⟨h.1.trans (Paper.parisiCDF_le_one ..), h.1, Or.inl h.2⟩

private theorem cdfBand_measurable (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  simp_rw [show cdfBand D j = {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j} from
    Set.ext fun _ => mem_cdfBand]
  exact (measurableSet_le measurable_const (measurable_column_cdf D)).inter
    (measurableSet_lt (measurable_column_cdf D) measurable_const)

private theorem cdfBand_disjoint (D : Trial) : Pairwise (fun i j => Disjoint (cdfBand D i) (cdfBand D j)) := by
  suffices h : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (cdfBand D i) (cdfBand D j) by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun hij => h hij) (fun hji => (h hji).symm)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro q hi hj
  have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.succ_le_of_lt hij)
  have h := mul_le_mul_of_nonneg_right hp D.floorRange.1.le
  rw [pow_succ', mul_assoc] at h
  exact (not_le_of_gt (mem_cdfBand.mp hi).2) (h.trans (mem_cdfBand.mp hj).1)

private def cdfBandIndices (D : Trial) : Finset ℕ := Finset.range (⌊Real.logb 2 D.s⁻¹⌋₊ + 1)

private theorem cdfBand_cover (D : Trial) : (⋃ j ∈ cdfBandIndices D, cdfBand D j) = univ := by
  apply eq_univ_of_forall
  intro q
  let x := cdf D q / D.s
  have hs := D.floorRange.1
  have hx : 1 ≤ x := (le_div_iff₀ hs).2 (by
    rw [one_mul]; exact scalarFloor_cdf_lower D.profile.property q.2.1)
  have hx₁ : x ≤ D.s⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (Paper.parisiCDF_le_one ..) hs.le
  have hbase : (1 : ℝ) < 2 := by norm_num
  let j := ⌊Real.logb 2 x⌋₊
  have hlb := Nat.floor_le (Real.logb_nonneg hbase hx)
  have hub := Nat.lt_floor_add_one (Real.logb 2 x)
  have hl : (2 : ℝ) ^ j ≤ x := by
    simpa only [Real.rpow_natCast] using
      (Real.le_logb_iff_rpow_le hbase (zero_lt_one.trans_le hx)).mp hlb
  have hu : x < (2 : ℝ) ^ (j + 1) := by
    have hub' : Real.logb 2 x < ((j + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, j] using hub
    simpa only [Real.rpow_natCast] using
      (Real.logb_lt_iff_lt_rpow hbase (zero_lt_one.trans_le hx)).mp hub'
  refine mem_biUnion ?_ (mem_cdfBand.mpr ⟨(le_div_iff₀ hs).mp hl, ?_⟩)
  · apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (Real.logb_le_logb_of_le hbase (zero_lt_one.trans_le hx) hx₁)
  · have h := (div_lt_iff₀ hs).mp hu
    simpa only [bandValue, pow_succ', mul_assoc] using h

private theorem cdfBand_count (D : Trial) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hs : (D.N : ℝ) ^ (-C₀) ≤ D.s) :
    ((cdfBandIndices D).card : ℝ) ≤ (1 + C₀ / Real.log 2) * logSize D.N := by
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN _) hs
  rw [Real.log_rpow hN] at hlog
  have hb : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 ≤ C₀ / Real.log 2 := div_nonneg hC₀.le hb.le
  have hcard : (⌊Real.logb 2 D.s⁻¹⌋₊ : ℝ) ≤ C₀ / Real.log 2 * Real.log (2 + D.N) := by
    have hinv : 1 ≤ D.s⁻¹ := (one_le_inv₀ D.floorRange.1).2 (by linarith [D.floorRange.2])
    refine (Nat.floor_le (Real.logb_nonneg one_lt_two hinv)).trans ?_
    rw [Real.logb, Real.log_inv, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]
    exact (by linarith only [hlog] : -Real.log D.s ≤ C₀ * Real.log (D.N : ℝ)).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hN (by linarith)) hC₀.le)
  rw [cdfBandIndices, Finset.card_range, Nat.cast_add, Nat.cast_one, logSize]
  have hL : 0 ≤ Real.log (2 + (D.N : ℝ)) := Real.log_nonneg (by linarith)
  nlinarith only [hcard, hC, hL]

private theorem lpNorm_two_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Measurable g) : lpNorm g 2 μ = Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in

theorem columnPrivateFullFreePinPriceV3 (pin : UnaryPinStatement)
    {β C₀ : ℝ} (hβ : 1 < β) (hC₀ : 0 < C₀) :
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧ ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      D.β = β → SectionFive D K tag → (D.N : ℝ) ^ (-C₀) ≤ D.s →
      ∀ (F : Level → ℝ) (B : ℝ), 0 ≤ B → Measurable F → (∀ q, |F q| ≤ B) →
        Real.sqrt (∫ z, (∫ q, F q * centeredSelf D q z ∂freeMeasure D) ^ 2 ∂physicalLaw D) ≤
          A * logSize D.N ^ k * B / Real.sqrt (clockMass D.N D.β D.ρ) := by
  obtain ⟨C, k, hC, hk, hpin⟩ := pin β hβ
  let c := 1 + C₀ / Real.log 2
  have hc : 0 < c := by
    dsimp only [c]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hC₀.le (Real.log_pos one_lt_two).le)
  refine ⟨c * (Real.sqrt 2 * C), k + 1, by positivity, by positivity, ?_⟩
  intro D K tag hD hsection hs F B hB hF hBound
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  let : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let u (ν : Measure Level) (z : Sample D) := ∫ q, F q * centeredSelf D q z ∂ν
  let ν (j : ℕ) := (freeMeasure D).restrict (cdfBand D j)
  let I := cdfBandIndices D
  let L := logSize D.N
  let M := clockMass D.N D.β D.ρ
  have hL : 0 < L := by
    unfold L logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (D.N : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) D.N])]
  have hcent : Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) :=
    (measurable_selfOverlap D).sub ((continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst)
  let swap : Sample D × Level → Level × Sample D := Prod.swap
  have hswap : Measurable swap := measurable_swap
  have hc' : Measurable (fun z : Sample D × Level => centeredSelf D z.2 z.1) := by
    change Measurable ((fun z : Level × Sample D => centeredSelf D z.1 z.2) ∘ swap)
    exact hcent.comp hswap
  have hm : Measurable (fun z : Sample D × Level => F z.2 * centeredSelf D z.2 z.1) :=
    (hF.comp measurable_snd).mul hc'
  have hb (q : Level) (z : Sample D) : ‖F q * centeredSelf D q z‖ ≤ B := by
    have h₁ : 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
      vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z
    have h₂ : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
      vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have h₃ : |centeredSelf D q z| ≤ 1 := by
      apply abs_le.mpr
      change -1 ≤ selfOverlap D q z - expectedSelfOverlap D q ∧
        selfOverlap D q z - expectedSelfOverlap D q ≤ 1
      exact ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h₃ |>.trans (hBound q)
  have hu (η : Measure Level) [IsFiniteMeasure η] : Measurable (u η) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := η)).measurable
  have hMlp (η : Measure Level) [IsFiniteMeasure η] : MemLp (u η) 2 (physicalLaw D) := by
    have hbd (z : Sample D) : ‖u η z‖ ≤ B * η.real univ :=
      norm_integral_le_of_norm_le_const (C := B) (.of_forall fun q => hb q z)
    exact (memLp_top_of_bound (hu η).aestronglyMeasurable _ (.of_forall hbd)).mono_exponent le_top
  have hsum : u (freeMeasure D) = ∑ j ∈ I, u (ν j) := by
    funext z
    simp only [Finset.sum_apply]
    have hint : Integrable (fun q => F q * centeredSelf D q z) (freeMeasure D) :=
      Integrable.of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable B (.of_forall fun q => hb q z)
    have he := integral_biUnion_finset I (s := cdfBand D) (fun j _ => cdfBand_measurable D j)
      (fun _ _ _ _ hj => cdfBand_disjoint D hj) (fun _ _ => hint.integrableOn)
    rw [cdfBand_cover D, Measure.restrict_univ] at he
    exact he
  let R := Real.sqrt 2 * C * L ^ k * B / Real.sqrt M
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hp (j : ℕ) : lpNorm (u (ν j)) 2 (physicalLaw D) ≤ R := by
    let : IsFiniteMeasure (ν j) := inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (cdfBand D j)))
    have hf : MemLp F 2 (ν j) :=
      (memLp_top_of_bound hF.aestronglyMeasurable B (.of_forall fun q => by simpa using hBound q)).mono_exponent le_top
    rw [lpNorm_two_real (hu (ν j))]
    exact ((hpin D K tag hD hsection.2.1 hsection).2.2.2 j F hf).2.2 B hB (.of_forall hBound) |>.1
  change Real.sqrt (∫ z, (u (freeMeasure D) z) ^ 2 ∂physicalLaw D) ≤ _
  rw [← lpNorm_two_real (hu (freeMeasure D)), hsum]
  calc
    _ ≤ ∑ j ∈ I, lpNorm (u (ν j)) 2 (physicalLaw D) :=
      lpNorm_sum_le (fun j _ => hMlp ((freeMeasure D).restrict (cdfBand D j))) (by norm_num)
    _ ≤ I.card * R := by simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun j _ => hp j)
    _ ≤ (c * L) * R := mul_le_mul_of_nonneg_right (cdfBand_count D hC₀ hs) hR
    _ = _ := by change _ = c * (Real.sqrt 2 * C) * L ^ (k + 1) * B / Real.sqrt M
                rw [Real.rpow_add hL, Real.rpow_one]
                dsimp only [R]
                ring

end SKUpper
