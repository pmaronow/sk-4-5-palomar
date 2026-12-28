module
public import SX.Short.Statements.MovingPrices
public import UPhysicalRoot
public import UpperSharp
public import UShortLinearPin
public import UShortFullRank
public import UShortFractionLevel
public import KTriangleJumpUniform
public import UCoarseBand
public import SKUpper.Assemblies.III.ScalarColumnFlowBasics
public import SKUpper.Geometry.Reserves

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper SKSharp.UpperFlank
open SKSharp.BudgetScale
open scoped Classical Topology ENNReal

private theorem free_cdf_band_le (D : Trial) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1)) (v : ℝ) (hv : 0 ≤ v) :
    freeMeasure D {y : Level | v ≤ cdf D y ∧ cdf D y ≤ 2*v} ≤ ENNReal.ofReal (2*v) := by
  let S : Set Level := {y | v ≤ cdf D y ∧ cdf D y ≤ 2*v}
  let I : Set ℝ := Icc (v-D.s) (2*v-D.s)
  have hI : MeasurableSet I := measurableSet_Icc
  have hmeas : Measurable (fullFreeRank D) := fullFreeRank_measurable D
  have hsub : S ⊆ fullFreeRank D ⁻¹' I := by
    intro y hy
    change fullFreeRank D y ∈ I
    unfold fullFreeRank
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hm : (freeMeasure D).map (fullFreeRank D) I =
      freeMeasure D (fullFreeRank D ⁻¹' I) := Measure.map_apply hmeas hI
  rw [fullFreeRank_push D hzero hcont] at hm
  calc
    freeMeasure D S ≤ freeMeasure D (fullFreeRank D ⁻¹' I) := measure_mono hsub
    _ = freeRanks D.s I := hm.symm
    _ = volume (I ∩ Ioo 0 (1-D.s)) := by
      rw [freeRanks, Measure.restrict_apply hI]
    _ ≤ volume I := measure_mono inter_subset_left
    _ = ENNReal.ofReal (v) := by
      rw [show I = Icc (v-D.s) (2*v-D.s) from rfl, Real.volume_Icc]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (2*v) := ENNReal.ofReal_le_ofReal (by linarith)

private theorem ae_free_interior (D : Trial) (hatom : ∀ q : Level, freeMeasure D {q} = 0) :
    ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior ∩ freeSupport D := by
  have hs : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  have h0 : ∀ᵐ q ∂freeMeasure D, q ≠ (0:Level) := by
    rw [ae_iff]
    simpa using hatom 0
  have h1 : ∀ᵐ q ∂freeMeasure D, q ≠ (1:Level) := by
    rw [ae_iff]
    simpa using hatom 1
  filter_upwards [hs,h0,h1] with q hq hq0 hq1
  have hq0' : (0:ℝ) < q := lt_of_le_of_ne q.2.1 (fun h => hq0 (Subtype.ext h.symm))
  have hq1' : (q:ℝ) < 1 := lt_of_le_of_ne q.2.2 (fun h => hq1 (Subtype.ext h))
  exact ⟨⟨hq0',hq1'⟩,hq⟩

private theorem raw_planted_square_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : Level) :
    (∫ p, (rawPlanted D q p)^2 ∂physicalLaw D) ≤ 4*replicaVariance D q := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hmS : Measurable (fun p : Sample D => centeredSelf D q p) := by
    exact (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).sub_const _
  have hmC : Measurable (fun p : Sample D => centeredScore D q p) := by
    exact (QuantitativePaper.measurable_vectorMeasureOverlapScore D.profile.val D.β (oldTime D)
      (oldTimeBound D) q).sub ((QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).div_const 2)
  have hboundS (p : Sample D) : |centeredSelf D q p| ≤ 1 :=
    SKSharp.Path.centeredSelf_bound D q p
  have hboundC (p : Sample D) : |centeredScore D q p| ≤ 2 := by
    have hs : |spinScore D q p| ≤ 3/2 :=
      QuantitativePaper.vectorMeasureOverlapScore_bound D.profile.val D.β
        (oldTime D) (oldTimeBound D) q p
    have ho := QuantitativeFollowup.vectorSelfOverlap_bounds (n:=D.N)
      (by omega : 0 < D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q p
    have ho' : 0 ≤ selfOverlap D q p ∧ selfOverlap D q p ≤ 1 := by
      simpa [selfOverlap] using ho
    unfold centeredScore
    calc
      |spinScore D q p-selfOverlap D q p/2| ≤ |spinScore D q p|+|selfOverlap D q p/2| := abs_sub _ _
      _ ≤ 3/2+1/2 := by
        apply add_le_add hs
        exact abs_le.mpr ⟨by linarith [ho'.1], by linarith [ho'.2]⟩
      _ = 2 := by norm_num
  have hIS : Integrable (fun p : Sample D => (centeredSelf D q p)^2) (physicalLaw D) :=
    Integrable.of_bound (hmS.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hboundS p) 2).trans_eq (by norm_num))
  have hIC : Integrable (fun p : Sample D => (centeredScore D q p)^2) (physicalLaw D) :=
    Integrable.of_bound (hmC.pow_const 2).aestronglyMeasurable 4
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hboundC p) 2).trans_eq (by norm_num))
  have hmR : Measurable (fun p : Sample D => rawPlanted D q p) := by
    exact ((QuantitativePaper.measurable_vectorMeasureOverlapScore D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).const_mul 2).sub_const _
  have hIR : Integrable (fun p : Sample D => (rawPlanted D q p)^2) (physicalLaw D) :=
    Integrable.of_bound (hmR.pow_const 2).aestronglyMeasurable 16
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (UpperFlank.rawPlanted_bound D q p) 2).trans_eq (by norm_num))
  have hpoint : ∀ p : Sample D, (rawPlanted D q p)^2 ≤
      2*(centeredSelf D q p)^2 + 8*(centeredScore D q p)^2 := by
    intro p
    have he := UpperFlank.rawPlanted_minus_prefix D q p
    have hsq := sq_nonneg (centeredSelf D q p-2*centeredScore D q p)
    have hrel : rawPlanted D q p = centeredSelf D q p+2*centeredScore D q p := by linarith
    rw [hrel]
    nlinarith [hsq]
  have hint : (∫ p, (rawPlanted D q p)^2 ∂physicalLaw D) ≤
      ∫ p, (2*(centeredSelf D q p)^2 + 8*(centeredScore D q p)^2) ∂physicalLaw D :=
    integral_mono hIR ((hIS.const_mul 2).add (hIC.const_mul 8)) hpoint
  rw [integral_add (hIS.const_mul 2) (hIC.const_mul 8), integral_const_mul,
    integral_const_mul] at hint
  have hlong : 2*SKUpper.longitudinal D q ≤ physicalThermalSquare D q := by
    rw [(native.thermal.1 D hN hρ).2 q]
    have ht := (Thermal.traceChain D hN hρ q).2.1
    linarith
  have hSelf : (∫ p, (centeredSelf D q p)^2 ∂physicalLaw D) = varianceIntegrand D q := rfl
  have hScore : (∫ p, (centeredScore D q p)^2 ∂physicalLaw D) = SKUpper.longitudinal D q := rfl
  rw [hSelf,hScore] at hint
  have hvI : 0 ≤ varianceIntegrand D q := integral_nonneg fun _ => sq_nonneg _
  show _ ≤ 4*(varianceIntegrand D q + physicalThermalSquare D q)
  linarith

private theorem band_square_le_defect (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (v : ℝ) :
    (∫ y, ∫ p, (rawPlanted D y p)^2 ∂physicalLaw D ∂(Measure.restrict (freeMeasure D)
      {y : Level | v ≤ cdf D y ∧ cdf D y ≤ 2*v})) ≤ 4*defect D := by
  let η : Measure Level := (freeMeasure D).restrict {y : Level | v ≤ cdf D y ∧ cdf D y ≤ 2*v}
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := by dsimp [η]; infer_instance
  let F (y : Level) := ∫ p, (rawPlanted D y p)^2 ∂physicalLaw D
  have hFmeas : Measurable F := by
    exact (((rawPlanted_joint D).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := physicalLaw D)).measurable
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hFI : Integrable F η := Integrable.of_bound hFmeas.aestronglyMeasurable 16
    (.of_forall fun y => by
      unfold F
      calc
        ‖∫ p, (rawPlanted D y p)^2 ∂physicalLaw D‖ ≤ ∫ p, ‖(rawPlanted D y p)^2‖ ∂physicalLaw D := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (16:ℝ) ∂physicalLaw D := by
          apply integral_mono_of_nonneg
          · exact ae_of_all _ fun _ => norm_nonneg _
          · exact integrable_const _
          · exact ae_of_all _ fun p => by
              show ‖(rawPlanted D y p)^2‖ ≤ 16
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) (UpperFlank.rawPlanted_bound D y p) 2).trans_eq
                (by norm_num)
        _ = 16 := by simp)
  have hVint : Integrable (replicaVariance D) η :=
    (replicaVariance_integrable D hρ).mono_measure Measure.restrict_le_self
  have hpoint : ∀ᵐ y ∂η, F y ≤ 4*replicaVariance D y := by
    exact ae_of_all _ (raw_planted_square_le D hN hρ)
  have h1 := integral_mono_ae hFI (hVint.const_mul 4) hpoint
  have hsub : η ≤ freeMeasure D := Measure.restrict_le_self
  have h2 := integral_mono_measure hsub (.of_forall (replicaVariance_nonneg D))
    (replicaVariance_integrable D hρ)
  change (∫ y, F y ∂η) ≤ 4*defect D
  calc
    _ ≤ ∫ y, 4*replicaVariance D y ∂η := h1
    _ = 4*∫ y, replicaVariance D y ∂η := integral_const_mul _ _
    _ ≤ 4*∫ y, replicaVariance D y ∂freeMeasure D := by
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 4*defect D := mul_le_mul_of_nonneg_left
      (replicaVariance_integral_le_defect D hρ) (by norm_num)

private theorem defect_rate {s : ShortScope} {n : ℕ} (x : ShortCase s n) {C : ℝ}
    (h : x.ρ * defect (atProfile x.O x.μ) ≤
      C * (pressureBudget n * (x.ρ / hardStart n)^(1/3:ℝ))) :
    defect x.D ≤ C * x.r^2 * x.A^(-(2/3:ℝ)) := by
  have hN : x.D.N = n := x.time.1
  have hρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hn : 0 < n := by have := x.size; omega
  have hr : 0 < radius n := radius_pos hn
  have hh : hardStart n = radius n ^ 2 := rfl
  have hp : pressureBudget n = radius n ^ 4 := rfl
  have hA : x.A = x.ρ / radius n ^ 2 := by
    change x.D.ρ / hardStart x.D.N = _
    rw [hρ, hN, hh]
  have hrx : x.r = radius n := by
    change radius x.D.N = _
    rw [hN]
  have hρpos : 0 < x.ρ := lt_of_lt_of_le (by rw [hh]; positivity) x.hρ
  have ha : 0 < x.ρ / radius n ^ 2 := by positivity
  have hpow : (x.ρ / radius n ^ 2)^(1/3:ℝ) =
      (x.ρ / radius n ^ 2) * (x.ρ / radius n ^ 2)^(-(2/3:ℝ)) := by
    rw [show (1/3:ℝ) = 1 + -(2/3) by norm_num, Real.rpow_add ha, Real.rpow_one]
  rw [hp, hh, hpow] at h
  rw [hrx, hA]
  generalize (x.ρ / radius n ^ 2)^(-(2/3:ℝ)) = t at h ⊢
  have key : x.ρ * defect x.D ≤ x.ρ * (C * radius n ^ 2 * t) := by
    calc x.ρ * defect x.D ≤ _ := h
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left key hρpos

private theorem square_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) {C : ℝ} (k : ℕ)
    (hk : 2*C ≤ (k:ℝ)^2)
    (hDef : defect x.D ≤ C * x.r^2 * x.A^(-(2/3:ℝ))) :
    (∫ y, ∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D ∂Motion.band x) ≤ Motion.D₀ x k := by
  have hN : x.D.N = n := x.time.1
  have hρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hn : 0 < n := by have := x.size; omega
  have hρpos : 0 < x.D.ρ := by
    rw [hρ]
    exact lt_of_lt_of_le (by
      change 0 < endpointWidth n ^ 2
      have : 0 < radius n := radius_pos hn
      exact pow_pos this 2) x.hρ
  have hSq := band_square_le_defect x.D (by rw [hN]; exact x.size) hρpos x.v
  have hA : 1 ≤ x.A := x.one
  have hr : 0 ≤ x.r := (radius_pos x.D.positiveSize).le
  have hpow : x.A^(-(2/3:ℝ)) ≤ x.A^(89/50:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hpow2 : x.A^(89/50:ℝ) = (x.A^(89/100:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hW : x.W = x.r*x.A^(89/100:ℝ) := rfl
  have hApos : 0 ≤ x.A^(-(2/3:ℝ)) := Real.rpow_nonneg (by linarith) _
  calc (∫ y, ∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D ∂Motion.band x)
        ≤ 4*defect x.D := hSq
    _ ≤ 4*(C * x.r^2 * x.A^(-(2/3:ℝ))) := by linarith
    _ ≤ 2*(k:ℝ)^2 * x.r^2 * x.A^(89/50:ℝ) := by
      have h1 : 4*C*x.r^2 ≤ 2*(k:ℝ)^2*x.r^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      calc 4*(C * x.r^2 * x.A^(-(2/3:ℝ))) = (4*C*x.r^2) * x.A^(-(2/3:ℝ)) := by ring
        _ ≤ (2*(k:ℝ)^2*x.r^2) * x.A^(89/50:ℝ) :=
          mul_le_mul h1 hpow hApos (by positivity)
    _ = Motion.D₀ x k := by
      unfold Motion.D₀
      rw [hW, hpow2]
      ring

private theorem free_atom {s : ShortScope} {n : ℕ} (x : ShortCase s n) (q : Level) :
    freeMeasure x.D {q} = 0 := by
  have hClock : VarianceClockGeometry x.D := x.geometry.2.1
  have hMass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have ha : imageFreeMeasure x.D {varianceMap x.D q} = 0 := hMass.2.2.2.2.2.1 _
  have hsub : ({q} : Set Level) ⊆ varianceMap x.D ⁻¹' {varianceMap x.D q} := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    rfl
  refine le_antisymm ?_ bot_le
  calc freeMeasure x.D {q} ≤ freeMeasure x.D (varianceMap x.D ⁻¹' {varianceMap x.D q}) :=
        measure_mono hsub
    _ ≤ (freeMeasure x.D).map (varianceMap x.D) {varianceMap x.D q} :=
        Measure.le_map_apply (varianceMap_continuous hClock).measurable.aemeasurable _
    _ = 0 := ha

private theorem band_mass {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    (Motion.band x).real univ ≤ 2*x.v := by
  have hzero : cdf x.D 0 = x.D.s := freeCDF_zero x.D (free_atom x 0)
  have hcont : ContinuousOn (cdf x.D) (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 x.geometry.2.2.1.2.2.2.1
  have hv : 0 < x.v := Geometry.bandValue_pos _ _
  have hle := free_cdf_band_le x.D hzero hcont x.v hv.le
  have hreal : (freeMeasure x.D).real {y : Level | x.v ≤ cdf x.D y ∧ cdf x.D y ≤ 2*x.v} ≤ 2*x.v :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  calc
    (Motion.band x).real univ =
        (freeMeasure x.D).real {y : Level | x.v ≤ cdf x.D y ∧ cdf x.D y ≤ 2*x.v} := by
      simp only [Motion.band, measureReal_def, Measure.restrict_apply_univ]
    _ ≤ 2*x.v := hreal

private theorem band_carrier {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    ∀ᵐ y ∂Motion.band x, y ∈ pinCarrier x.D x.v := by
  have hInt := ae_free_interior x.D (free_atom x)
  have hcd : Measurable (fun y : Level => cdf x.D y) :=
    (Paper.parisiCDF_measurable x.D.profile.val).comp measurable_subtype_coe
  have hBorel : MeasurableSet {y : Level | x.v ≤ cdf x.D y ∧ cdf x.D y ≤ 2*x.v} :=
    (measurableSet_le measurable_const hcd).inter (measurableSet_le hcd measurable_const)
  filter_upwards [ae_restrict_of_ae hInt, ae_restrict_mem hBorel] with y hy hwin
  exact ⟨hy.2,⟨hy.1,hwin.1⟩⟩

private theorem weights_ok {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    Measurable (Motion.weight x) ∧ ∀ y, |Motion.weight x y| ≤ 1 := by
  have hClock : VarianceClockGeometry x.D := x.geometry.2.1
  have hMass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hN : x.D.N = n := x.time.1
  have hβ : x.D.β = s.β := x.time.2.1
  have hn : 0 < n := by have := x.size; omega
  have hρpos : 0 < x.D.ρ := by
    have hρ : x.D.ρ = x.ρ := x.time.2.2.1
    rw [hρ]
    exact lt_of_lt_of_le (by
      change 0 < endpointWidth n ^ 2
      exact pow_pos (radius_pos hn) 2) x.hρ
  have hspeed := scalarColumnSpeed_mem_Icc x.D (by rw [hN]; exact x.size)
  have hMax : scalarSpeed x.D ≤ s.β^2 := by rw [← hβ]; exact hspeed.2
  have hbl := blendRange (O := x.D) hρpos
  obtain ⟨w,hm,hwb,heq⟩ := Scalar.trialKernelJumpWeight_uniform_normalized x.D hClock.2.2.1
    (varianceMap_continuous hClock) hMass s.β 1 (blend x.D) hMax
    (by rw [abs_of_nonneg hbl.1]; exact hbl.2.le)
  have hCpos : 0 < Motion.C s := by unfold Motion.C; positivity
  have hfun : Motion.weight x = w := by
    funext y
    have := heq y
    unfold Motion.weight
    rw [← this]
    unfold Motion.C at hCpos ⊢
    field_simp
  rw [hfun]
  exact ⟨hm,hwb⟩

set_option maxHeartbeats 1000000 in
private theorem interval_ok {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : History.Word)
    (hM : u.Marks w) (hS : u.Stage w)
    (hBase : ∀ᵐ z ∂u.χ, u.base w z ∈ closedBand x.D s.top x.A x.v)
    (hTop : ∀ᵐ z ∂u.χ, u.p w.length true z ∈ closedBand x.D s.top x.A x.v) :
    ∀ᵐ z ∂u.χ, ∀ θ, let b := Motion.cut u w θ z
      u.base w z ≤ b ∧ b < 1 ∧
      (varianceMap x.D b:ℝ)-varianceMap x.D (u.base w z) ≤ Motion.span u w ∧
      cdf x.D b-cdf x.D (u.base w z) ≤ Motion.span u w ∧
      (freeMeasure x.D).restrict (Ioo (u.base w z) b) =
        (Motion.band x).restrict (Ioo (u.base w z) b) := by
  obtain ⟨_,_,hStageAe⟩ := hS
  have hclock := x.geometry.2.1
  have hvm : Monotone (varianceMap x.D) := hclock.2.2.2.2.1.monotone
  have hcm : Monotone (cdf x.D) := Paper.parisiCDF_monotone x.D.profile.val
  filter_upwards [hStageAe, hM.2.2.2.2, hBase, hTop] with z hz hmk hbB htB
  obtain ⟨_,hbasep,hpt,_,_,hVarSpan,hCdfSpan,hUpper⟩ := hz
  have hseed : 0 < u.seed := by unfold ShortRun.seed; split_ifs <;> omega
  let i0 : Fin (u.len w) := ⟨0, by unfold ShortRun.len; omega⟩
  have hoff0 : u.offsets w i0 = none := by
    simp [ShortRun.offsets, i0, hseed]
  have hpast0 : u.past w z i0 = u.q z := by
    simp only [ShortRun.past, hoff0, rankHistoryMark]
  have hqBase : u.q z ≤ u.base w z := hpast0 ▸ hmk.2.2 i0
  have hU := hUpper true
  simp only [jointDomain, ShortRun.upper, Set.mem_ofPred_eq] at hU
  have htop1 : u.p w.length true z < 1 :=
    (hU.2 (u.p w.length true z) (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  have hbB' : x.v ≤ cdf x.D (u.base w z) := hbB.1.1
  have htB' : cdf x.D (u.p w.length true z) ≤ 2*x.v := htB.1.2
  intro θ
  have hfrac : Motion.cut u w θ z ∈ Icc (u.p w.length false z) (u.p w.length true z) :=
    fractionalLevel_mem _ _ hpt.le _
  have hbq := hfrac.2
  refine ⟨hbasep.le.trans hfrac.1, lt_of_le_of_lt hbq htop1, ?_, ?_, ?_⟩
  · have h1 : (varianceMap x.D (Motion.cut u w θ z):ℝ) ≤ varianceMap x.D (u.p w.length true z) :=
      hvm hbq
    have h2 : (varianceMap x.D (u.q z):ℝ) ≤ varianceMap x.D (u.base w z) := hvm hqBase
    change _ ≤ upperTotalSpan x.r x.A u.j w.length
    linarith
  · have h1 : cdf x.D (Motion.cut u w θ z) ≤ cdf x.D (u.p w.length true z) := hcm hbq
    have h2 : cdf x.D (u.q z) ≤ cdf x.D (u.base w z) := hcm hqBase
    change _ ≤ upperTotalSpan x.r x.A u.j w.length
    linarith
  · have hsub : Ioo (u.base w z) (Motion.cut u w θ z) ⊆
        {y : Level | x.v ≤ cdf x.D y ∧ cdf x.D y ≤ 2*x.v} := by
      intro y hy
      exact ⟨hbB'.trans (hcm hy.1.le), ((hcm hy.2.le).trans (hcm hbq)).trans htB'⟩
    rw [Motion.band, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hsub]

public theorem MovingGeometry : SKSharp.MovingGeometryStatement := by
  intro Z _ s j
  obtain ⟨C,hC,hDef⟩ := SKSharp.middleCoarseDefect s.beta
  filter_upwards [Filter.eventually_ge_atTop (⌈2*C⌉₊+1)] with k hk
  filter_upwards [hDef] with n hnDef
  intro x hkA u hu f w hw hcharts
  have hρlt : x.ρ < 1 := lt_of_le_of_lt x.ht (by norm_num)
  have hDefRate := defect_rate x (hnDef x.ρ x.hρ hρlt x.O x.time x.ordinary x.μ x.penalty)
  have hk2 : 2*C ≤ (k:ℝ)^2 := by
    have h1 : (⌈2*C⌉₊:ℝ) + 1 ≤ k := by exact_mod_cast hk
    have h2 : 2*C ≤ ⌈2*C⌉₊ := Nat.le_ceil _
    nlinarith
  obtain ⟨b,hcaps⟩ := hu.caps
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  let _ : IsFiniteMeasure u.ζ := hu.finite
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  have hη0free : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hMarks := hcharts.1
  have hStage := hcharts.2
  have hbaseMeas : Measurable (u.base w) := hMarks.2.2.2.1
  have hBaseMarg : u.χ.map (u.base w) ≤ x.η₀ :=
    (rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom hu.growth.markDom
      hMarks.2.1).trans hcaps.sub
  have hMassBound : u.χ.real univ ≤ 2 := by
    have hmap : (u.χ.map (u.base w)) univ = u.χ univ := by
      rw [Measure.map_apply hbaseMeas MeasurableSet.univ, preimage_univ]
    have h1 : u.χ univ ≤ freeMeasure x.D univ := by
      rw [← hmap]
      exact (hBaseMarg univ).trans (hη0free univ)
    have h2 : u.χ.real univ ≤ (freeMeasure x.D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [freeMeasure_real_univ_reserve] at h2
    linarith [x.D.floorRange.1]
  have hclosedη : ∀ᵐ y ∂x.η₀, y ∈ closedBand x.D s.top x.A x.v :=
    x.geometry.2.2.2.2.2.2.1.mono fun _ h => h.1
  have hBaseBand : ∀ᵐ z ∂u.χ, u.base w z ∈ closedBand x.D s.top x.A x.v :=
    ae_of_ae_map hbaseMeas.aemeasurable (ae_mono hBaseMarg hclosedη)
  have hP := hStage.1
  have hTopBand : ∀ᵐ z ∂u.χ, u.p w.length true z ∈ closedBand x.D s.top x.A x.v :=
    ae_of_ae_map (hP true).1.aemeasurable (ae_mono ((hP true).2.trans hcaps.sub) hclosedη)
  have hRsmall : Motion.span u w ≤ x.r^(199/200:ℝ) :=
    ((x.geometry.2.2.2.2.2.2.2 u.j hcaps.index).2 w.length hw).1
  exact
    { base := hBaseMarg.trans hη0free
      mass := hMassBound
      bandMass := band_mass x
      carrier := band_carrier x
      rsmall := hRsmall
      weights := weights_ok x
      square := square_bound x k hk2 hDefRate
      measurable := fun θ => fractionalLevel_measurable x.D x.geometry.2.1 (hP false).1
        (hP true).1 measurable_const
      interval := interval_ok u w hMarks hStage hBaseBand hTopBand }

end SKSharp.Short.Proofs
