module
public import Maximum
public import Thermal

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace ENNReal

namespace SKSharp.Thermal
noncomputable section

variable {D : Trial} {p q u : Level}

def direction (D : Trial) (p u : Level) (ω : Path.Point D) : ℝ :=
  ⟪Path.x D p ω, Path.residual D u ω⟫_ℝ

abbrev longitudinalResidual (D : Trial) (p : Level) := direction D p p

def residualCovariance (D : Trial) (p q u : Level) : ℝ :=
  ∫ ω, direction D p u ω * direction D q u ω ∂Path.law D

def residualVariance (D : Trial) (p u : Level) : ℝ :=
  ∫ ω, direction D p u ω ^ 2 ∂Path.law D

theorem xAdapted (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    Measurable[Path.past D p] (Path.x D p) := by
  obtain ⟨F, hF, hM⟩ := Path.martingale hN ht
  rw [← hF]
  exact (hM.stronglyMeasurable p).measurable

theorem directionMeasurable (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p u : Level) :
    Measurable (direction D p u) :=
  (Path.xMeas hN ht p).inner (Path.residualMeas hN ht u)

theorem directionBound (D : Trial) (p u : Level) (ω : Path.Point D) :
    |direction D p u ω| ≤ 2 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (Path.meanNorm D p ω) (Path.residualNorm D u ω)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem directionMemLp (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p u : Level) (r : ℝ≥0∞) :
    MemLp (direction D p u) r (Path.law D) :=
  MemLp.of_bound (directionMeasurable hN ht p u).aestronglyMeasurable 2
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using directionBound D p u ω)

theorem directionProjection (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpu : p ≤ u) :
    (fun ω => longitudinalResidual D p ω -
      (Path.law D)[longitudinalResidual D p | Path.past D u] ω) =ᵐ[Path.law D]
      direction D p u := by
  let x := Path.x D p
  let b := fun ω => ⟪x ω, x ω⟫_ℝ
  let f := Path.score D x
  have hx := (xAdapted hN ht p).mono (Path.pastMono D hpu) le_rfl
  have hm := Path.pastLe hN ht u
  have he (r : Level) (ω : Path.Point D) :
      direction D p r ω = f ω - ⟪x ω, Path.x D r ω⟫_ℝ := by
    unfold direction Path.residual
    rw [inner_sub_right]
    congr 1
    change ⟪x ω, (Real.sqrt (D.N : ℝ))⁻¹ • spinVector ω.2⟫_ℝ =
      fieldDot (x ω) ω.2 / Real.sqrt D.N
    rw [inner_smul_right]
    simp only [fieldDot, spinVector, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, div_eq_mul_inv, mul_comm]
  have hb : Integrable b (Path.law D) := by
    apply Integrable.of_bound (((hx.inner hx).mono hm le_rfl).aestronglyMeasurable) 1
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (Path.meanNorm D p ω) (Path.meanNorm D p ω)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hsub : longitudinalResidual D p = f - b := funext (he p)
  have hf : Integrable f (Path.law D) := by
    have hh := (directionMemLp hN ht p p 1).integrable le_rfl
    convert hh.add hb using 1
    change f = longitudinalResidual D p + b
    rw [hsub, sub_add_cancel]
  have hb' := condExp_of_stronglyMeasurable hm (hx.inner hx).stronglyMeasurable hb
  filter_upwards [Path.bridge hN ht hx (Path.meanNorm D p),
    condExp_sub hf hb (Path.past D u)] with ω hω hC
  change f ω - (Path.law D)[f | Path.past D u] ω = direction D p u ω at hω
  change (Path.law D)[f - b | Path.past D u] ω =
    (Path.law D)[f | Path.past D u] ω - (Path.law D)[b | Path.past D u] ω at hC
  rw [hsub, Pi.sub_apply, hC, hb', ← hω]
  ring

theorem integrateProjection (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpu : p ≤ u)
    (hqu : q ≤ u) :
    (∫ ω, longitudinalResidual D p ω *
        (Path.law D)[longitudinalResidual D q | Path.past D u] ω ∂Path.law D) =
      (∫ ω, longitudinalResidual D p ω * longitudinalResidual D q ω ∂Path.law D) -
        residualCovariance D p q u := by
  rw [projected (Path.pastLe hN ht u) (directionMemLp hN ht p p 2)
    (directionMemLp hN ht q q 2), residualCovariance]
  congr 1
  apply integral_congr_ae
  filter_upwards [directionProjection hN ht hpu, directionProjection hN ht hqu] with ω hp hq
  exact congrArg₂ (· * ·) hp hq

theorem longitudinalCovariance (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpq : p ≤ q) :
    (∫ ω, longitudinalResidual D p ω * longitudinalResidual D q ω ∂Path.law D) =
      residualCovariance D p q q := by
  have h := integrateProjection hN ht hpq (le_rfl (a := q))
  have hz : (Path.law D)[longitudinalResidual D q | Path.past D q] =ᵐ[Path.law D] 0 :=
    (directionProjection hN ht (le_rfl (a := q))).mono fun ω hω => by
      change longitudinalResidual D q ω -
        (Path.law D)[longitudinalResidual D q | Path.past D q] ω =
        longitudinalResidual D q ω at hω
      change _ = (0 : ℝ)
      linarith only [hω]
  have hzero : (∫ ω, longitudinalResidual D p ω *
      (Path.law D)[longitudinalResidual D q | Path.past D q] ω ∂Path.law D) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hz] with ω hω
    simp [hω]
  rwa [hzero, eq_comm (a := (0 : ℝ)), sub_eq_zero] at h

theorem longitudinalProjectionCovariance (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ ω, longitudinalResidual D p ω *
        (Path.law D)[longitudinalResidual D q | Path.past D u] ω ∂Path.law D) =
      residualCovariance D p q q - residualCovariance D p q u := by
  rw [integrateProjection hN ht (hpq.trans hqu) hqu, longitudinalCovariance hN ht hpq]

theorem residualVariance_nonneg (D : Trial) (p u : Level) :
    0 ≤ residualVariance D p u :=
  integral_nonneg fun _ => sq_nonneg _

theorem projectionSquare_eq (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpu : p ≤ u) :
    (∫ ω, ((Path.law D)[longitudinalResidual D p | Path.past D u] ω)^2 ∂Path.law D) =
      residualVariance D p p - residualVariance D p u := by
  let f := longitudinalResidual D p
  let g := (Path.law D)[f | Path.past D u]
  have hf := directionMemLp hN ht p p 2
  have hg : MemLp g 2 (Path.law D) := hf.condExp (by norm_num)
  have he := integrateProjection hN ht hpu hpu
  have hi : (∫ ω, f ω * g ω ∂Path.law D) = ∫ ω, g ω ^ 2 ∂Path.law D := by
    simp_rw [mul_comm (f _) (g _), pow_two]
    exact (integral_condExp (Path.pastLe hN ht u)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (hg.integrable_mul hf) (hf.integrable (by norm_num))))
  simp only [residualCovariance, ← pow_two] at he
  change (∫ ω, f ω * g ω ∂Path.law D) = _ at he
  rw [hi] at he
  exact he

theorem residualVariance_le (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpu : p ≤ u) :
    residualVariance D p u ≤ residualVariance D p p := by
  have he := projectionSquare_eq hN ht hpu
  linarith only [he, integral_nonneg (μ := Path.law D)
    (fun ω => sq_nonneg ((Path.law D)[longitudinalResidual D p | Path.past D u] ω))]

theorem longitudinalResidual_meanZero (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    (∫ ω, longitudinalResidual D p ω ∂Path.law D) = 0 := by
  have hz : (Path.law D)[longitudinalResidual D p | Path.past D p] =ᵐ[Path.law D] 0 :=
    (directionProjection hN ht (le_rfl (a := p))).mono fun ω hω => by
      change longitudinalResidual D p ω -
        (Path.law D)[longitudinalResidual D p | Path.past D p] ω =
        longitudinalResidual D p ω at hω
      change _ = (0 : ℝ)
      linarith only [hω]
  rw [← integral_condExp (Path.pastLe hN ht p)]
  exact (integral_congr_ae hz).trans (integral_zero ..)

theorem residualCovariance_abs_le (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hqu : q ≤ u) :
    |residualCovariance D p q u| ≤
      Real.sqrt (residualVariance D p u) * Real.sqrt (residualVariance D q q) := by
  let f := direction D p u
  let g := direction D q u
  have hf := (directionMemLp hN ht p u 2).norm
  have hg := (directionMemLp hN ht q u 2).norm
  have hC :=
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun ω => abs_nonneg (f ω)) (.of_forall fun ω => abs_nonneg (g ω))
      (by simpa only [ENNReal.ofReal_ofNat, f, Real.norm_eq_abs] using hf)
      (by simpa only [ENNReal.ofReal_ofNat, g, Real.norm_eq_abs] using hg)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hC
  unfold residualCovariance
  refine abs_integral_le_integral_abs.trans ((le_of_eq ?_).trans (hC.trans ?_))
  · simp only [abs_mul, f, g]
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (residualVariance_le hN ht hqu))
      (Real.sqrt_nonneg _)

def meanSize (D : Trial) (p : Level) : ℝ :=
  ∫ ω, ‖Path.x D p ω‖ ^ 2 ∂Path.law D

theorem residualVariance_elapsed (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a : Level} (hpa : p ≤ a) (hau : a < u) :
    residualVariance D p u ≤ 4320 / elapsedClock D a u * meanSize D p := by
  let μ := Path.law D
  let m := Path.past D a
  let hm := Path.pastLe hN ht a
  let W := fun ω => ‖Path.x D p ω‖ ^ 2
  let Z := fun ω => Exit.proj (Path.x D p ω) (Path.residual D u ω)
  let C := 4320 / elapsedClock D a u
  have hA := (xAdapted hN ht p).mono (Path.pastMono D hpa) le_rfl
  have hZ : Integrable Z μ := by simpa only [pow_one] using Path.projIntegrable hN ht hA u 1
  have hW : StronglyMeasurable[m] W := (hA.norm.pow_const 2).stronglyMeasurable
  have hb : ∀ ω, 0 ≤ W ω ∧ ‖W ω‖ ≤ 1 := fun ω => by
    refine ⟨sq_nonneg _, ?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), ← show (1 : ℝ)^2 = 1 by norm_num]
    exact pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D p ω) 2
  have hWi : Integrable W μ := Integrable.of_bound (hW.mono hm).aestronglyMeasurable 1
    (.of_forall fun ω => (hb ω).2)
  have hWZ : Integrable (W * Z) μ := hZ.bdd_mul (hW.mono hm).aestronglyMeasurable
    (.of_forall fun ω => (hb ω).2)
  have hcond : μ[Z | m] ≤ᵐ[μ] fun _ => C := by
    apply ae_le_of_ae_le_trim (hm := hm)
    have hcm : StronglyMeasurable[m] (μ[Z | m]) := stronglyMeasurable_condExp
    apply ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm hcm) (integrable_const _)
    intro E hE _
    rw [← setIntegral_trim hm hcm hE, setIntegral_condExp hm hZ hE, setIntegral_const,
      smul_eq_mul, Measure.real, trim_measurableSet_eq hm hE, mul_comm]
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, C, Z, μ, Measure.real, ← mul_div_assoc,
      show (10 : ℝ) * 432 = 4320 by norm_num] using
      Path.projectedMoment hN ht hau hA hE 1
  have he : W * Z = fun ω => direction D p u ω ^ 2 := by
    funext ω
    by_cases h : Path.x D p ω = 0
    · simp [W, Z, Exit.proj, direction, h]
    · change ‖Path.x D p ω‖ ^ 2 *
          (|direction D p u ω| / ‖Path.x D p ω‖) ^ 2 = direction D p u ω ^ 2
      rw [div_pow, sq_abs]
      field_simp [norm_ne_zero_iff.mpr h]
  rw [residualVariance, ← he, ← integral_condExp hm (f := W * Z)]
  calc
    _ = ∫ ω, W ω * μ[Z | m] ω ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hW hWZ hZ)
    _ ≤ ∫ ω, W ω * C ∂μ := by
      refine integral_mono_ae
        ((integrable_condExp (μ := μ) (m := m) (f := Z)).bdd_mul
          (hW.mono hm).aestronglyMeasurable (.of_forall fun ω => (hb ω).2))
        (hWi.mul_const _) ?_
      filter_upwards [hcond] with ω hω
      exact mul_le_mul_of_nonneg_left hω (hb ω).1
    _ = _ := by rw [integral_mul_const, mul_comm]; rfl

theorem integralCompletion {Ω : Type*} [m : MeasurableSpace Ω]
    (ν : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ ω : NullMeasurableSpace Ω ν, f ω ∂ν.completion) = ∫ ω, f ω ∂ν := by
  let m' : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace (μ := ν)
  let μ : @Measure Ω m' := ν.completion
  have hm : m ≤ m' := fun _ hE => hE.nullMeasurableSet
  have he : μ.trim hm = ν :=
    @Measure.ext Ω m _ _ fun s hs =>
      (trim_measurableSet_eq (μ := μ) hm hs).trans (ν.completion_apply s)
  exact (integral_trim hm hf.stronglyMeasurable).trans (congrArg (∫ ω, f ω ∂·) he)

theorem meanSize_eq_native (D : Trial) (p : Level) :
    meanSize D p = expectedSelfOverlap D p := by
  have hs : (Real.sqrt (D.N : ℝ)) ^ 2 = (D.N : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have he (z : Path.Point D) : ‖Path.x D p z‖ ^ 2 = selfOverlap D p z := by
    change ‖(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D p z.1‖ ^ 2 =
      ‖spinMean D p z.1‖ ^ 2 / (D.N : ℝ)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      inv_pow, hs]
    ring
  calc
    _ = ∫ z, selfOverlap D p z ∂Path.law D := integral_congr_ae (.of_forall he)
    _ = ∫ z, selfOverlap D p z ∂physicalLaw D :=
      integralCompletion (physicalLaw D) (f := selfOverlap D p)
        (measurable_vectorSelfOverlap _ _ _ _ p)
    _ = _ := integral_vectorSelfOverlap_eq_mean D.positiveSize _ _ _ _ _ p

theorem longitudinalResidual_eq_native (D : Trial) (p : Level) (ω : Path.Point D) :
    longitudinalResidual D p ω = centeredScore D p ω := by
  let m := spinMean D p ω.1
  let c := (Real.sqrt (D.N : ℝ))⁻¹
  have hc : c^2 = (D.N : ℝ)⁻¹ := by
    rw [show c = (Real.sqrt (D.N : ℝ))⁻¹ from rfl, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  change ⟪c • m, c • spinVector ω.2 - c • m⟫_ℝ =
    normalizedSpinScore m ω.2 - ‖m‖ ^ 2 / (D.N : ℝ) / 2
  rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    hc, normalizedSpinScore, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spinVector, fieldDot,
    PiLp.sub_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← pow_two]
  simp_rw [mul_comm (Paper.spinSign _)]
  ring

theorem longitudinal_eq_native (D : Trial) (p : Level) :
    residualVariance D p p = longitudinal D p := by
  calc
    _ = ∫ z, centeredScore D p z ^ 2 ∂Path.law D := by
      apply integral_congr_ae
      exact .of_forall fun z => congrArg (· ^ 2) (longitudinalResidual_eq_native D p z)
    _ = _ := integralCompletion (physicalLaw D)
      (f := fun z => centeredScore D p z ^ 2) (by
        have h := measurable_vectorMeasureOverlapScore (n := D.N) D.profile.val D.β (oldTime D)
          (oldTimeBound D) p
        have k := measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
          (oldTime D) (oldTimeBound D) p
        exact (h.sub (k.div_const 2)).pow_const 2)

theorem residualVariance_clock (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpu : p < u)
    {A : ℝ} (hA : 0 < A) (hCDF : ∀ z : ℝ, (u : ℝ)/2 ≤ z → z ≤ u → A*z ≤ cdf D z) :
    residualVariance D p u ≤
      (34560 / (clockMass D.N D.β D.ρ * (A * (u : ℝ)) ^ 2 * ((u : ℝ) - p))) *
        expectedSelfOverlap D p := by
  let U : ℝ := u
  let P : ℝ := p
  let M := clockMass D.N D.β D.ρ
  have hp : 0 ≤ P := p.property.1
  have hu : 0 < U := hp.trans_lt hpu
  let b : Level := ⟨U/2, by constructor <;> linarith [u.property.2]⟩
  let a := max p b
  have hpa : p ≤ a := le_max_left _ _
  have hau : a < u := max_lt hpu (show U/2 < U by linarith)
  have hba : U/2 ≤ (a : ℝ) := show b ≤ a from le_max_right _ _
  have ha : (a : ℝ) = max P (U/2) := rfl
  have hlen : (U - P)/2 ≤ U - a := by
    rw [ha]
    exact le_sub_comm.mp (max_le (by linarith [show P < U from hpu]) (by linarith))
  have hM : 0 < M := by
    change 0 < (D.N : ℝ) * (D.β^2 * D.ρ)
    exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) ht)
  have hrate : (A*(U/2))^2 * (U - a) ≤ ∫ z in (a : ℝ)..U, cdf D z ^ 2 := by
    have hmono : Monotone (fun z => cdf D z ^ 2) := fun x _ h =>
      pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ h) 2
    calc
      _ = ∫ _ in (a : ℝ)..U, (A*(U/2))^2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (show (a : ℝ) ≤ U from hau.le)
          intervalIntegrable_const hmono.intervalIntegrable
        intro z hz
        exact pow_le_pow_left₀ (by positivity : 0 ≤ A*(U/2))
          ((mul_le_mul_of_nonneg_left (hba.trans hz.1) hA.le).trans
            (hCDF z (hba.trans hz.1) hz.2)) 2
  have hprice :
      (M * (A*U)^2 * (U-P))/8 ≤ elapsedClock D a u := calc
    _ = M * ((A * (U/2))^2 * ((U-P)/2)) := by ring
    _ ≤ M * ((A * (U/2))^2 * (U-a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen (sq_nonneg _)) hM.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate hM.le
  have hden : 0 < M * (A*U)^2 * (U-P) :=
    mul_pos (mul_pos hM (sq_pos_of_pos (mul_pos hA hu))) (sub_pos.mpr hpu)
  refine (residualVariance_elapsed hN ht hpa hau).trans ?_
  have hmean : 0 ≤ meanSize D p := integral_nonneg fun _ => sq_nonneg _
  rw [← meanSize_eq_native]
  apply mul_le_mul_of_nonneg_right _ hmean
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < (M*(A*U)^2*(U-P))/8)
    hprice).trans_eq ?_
  change 4320 / ((M*(A*U)^2*(U-P))/8) = 34560 / (M*(A*U)^2*(U-P))
  rw [div_div_eq_mul_div]
  norm_num

end
end SKSharp.Thermal
