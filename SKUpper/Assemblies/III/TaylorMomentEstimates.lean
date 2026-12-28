module
public import SKUpper.Assemblies.III.TaylorOverlapTransport
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.IntegratedFourth
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.I.PenalizedSlope

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped ENNReal ProbabilityTheory
namespace SKUpper

private theorem sourceTestDomain_time_pos {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (hD : sourceTestDomain D K trial) : 0 < D.ρ := by
  have hsection := hD.2.2.2.2
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  cases trial with
  | ordinary => exact hsection.2.1
  | hard =>
      have hstart : 0 < hardStart D.N :=
        pow_pos (Real.rpow_pos_of_pos hN _) _
      exact hstart.trans_le hsection.2.1.1
  | middle =>
      have hstart : 0 < middleStart D.N K.cutoff :=
        mul_pos K.positive.2.1 (Real.rpow_pos_of_pos hN _)
      exact hstart.trans_le hsection.2.1.1

private theorem logSize_one_le (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h : 1 ≤ 2 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [Real.log_nonneg h]

theorem taylor_moment_bounds (root : CommonRootWidthStatement)
    (cube : IntegratedCubeStatement) (fourth : IntegratedFourthFullStatement)
    (β widthConstant fourthConstant : ℝ) (hβ : 1 < β) (hW : 1 ≤ widthConstant)
    (hF : 0 < fourthConstant) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial → MomentTrial D →
        TaylorFourthCriterion D trial widthConstant fourthConstant → ∀ test : MomentTest,
          let Δ := comparisonWidth D trial widthConstant widthConstant
          let L := logSize D.N
          let M := clockMass D.N D.β D.ρ
          (∀ j : ℕ, (∫ q in cdfBand D j, momentPower D q test 3 ∂freeMeasure D) ≤
            C₃ * L ^ C₃ * (1 + Δ / bandValue D.s j) / M) ∧
          (∀ v : ℝ, 0 < v →
            (∫ q in {q : Level | v ≤ cdf D q}, momentPower D q test 3 ∂freeMeasure D) ≤
              C₃ * L ^ C₃ * (1 + Δ / v) / M) ∧
          (∫ q, momentPower D q test 4 ∂freeMeasure D) ≤ C₄ * L ^ C₄ / M := by
  obtain ⟨W₀, Q, _, _, _, hW₀, hQ, _, _, _, _, hroot⟩ := root β hβ
  have hβ₀ : 0 < β := by linarith
  obtain ⟨B, hB, hcube⟩ := cube β Q hβ₀ hQ
  let A := max (W₀ ^ 2 * fourthConstant) (2 * W₀ + fourthConstant)
  have hA : 0 < A :=
    (show 0 < W₀ ^ 2 * fourthConstant by positivity).trans_le (le_max_left _ _)
  obtain ⟨C₄, hC₄, hfourth⟩ := fourth β Q A hβ₀ hQ hA
  let C₃ := max (B * W₀) (B + W₀)
  have hC₃ : 0 < C₃ :=
    (show 0 < B * W₀ by positivity).trans_le (le_max_left _ _)
  refine ⟨C₃, C₄, hC₃, hC₄, ?_⟩
  intro D K trial hD domain moment hcriterion test Δ L M
  let Δ₀ := comparisonWidth D trial W₀ W₀
  let W := comparisonWidth D trial 1 0
  have hL : 1 ≤ L := logSize_one_le D.N
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) (sourceTestDomain_time_pos domain))
  have hw (a : ℝ) : comparisonWidth D trial a a = a * L ^ a * W := by
    simp only [comparisonWidth, W, L, Real.rpow_zero, one_mul]
  obtain ⟨hinv, hcmp, _⟩ := hroot D K hD trial domain.2.2
  have hΔ₀ : 0 < Δ₀ := (inv_pos.mpr (Nat.cast_pos.mpr D.positiveSize)).trans_le hinv
  have hWnonneg : 0 ≤ W := by
    by_contra! h
    have he : Δ₀ = W₀ * L ^ W₀ * W := hw W₀
    rw [he] at hΔ₀
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < W₀ * L ^ W₀) h).not_gt hΔ₀
  have hWle : W ≤ Δ := by
    change W ≤ comparisonWidth D trial widthConstant widthConstant
    rw [hw]
    exact le_mul_of_one_le_left hWnonneg
      (one_le_mul_of_one_le_of_one_le hW (Real.one_le_rpow hL (by linarith)))
  let scale := W₀ * L ^ W₀
  have hs : 1 ≤ scale :=
    one_le_mul_of_one_le_of_one_le hW₀ (Real.one_le_rpow hL (by linarith))
  have hwidth : Δ₀ ≤ scale * Δ := (hw W₀).le.trans
    (mul_le_mul_of_nonneg_left hWle (zero_le_one.trans hs))
  have hmoment : MomentComparison D Q Δ₀ := ⟨moment, hinv, fun q => hcmp.1 q q.property⟩
  have hcriterion₀ : Δ₀ ^ 2 / D.s ≤ A * L ^ A := calc
    _ ≤ (scale * Δ) ^ 2 / D.s :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hΔ₀.le hwidth _) D.floorRange.1.le
    _ = scale ^ 2 * (Δ ^ 2 / D.s) := by ring
    _ ≤ scale ^ 2 * (fourthConstant * L ^ fourthConstant) :=
      mul_le_mul_of_nonneg_left hcriterion (sq_nonneg _)
    _ = (W₀ ^ 2 * fourthConstant) * L ^ (2 * W₀ + fourthConstant) := by
      rw [Real.rpow_add hLpos, two_mul, Real.rpow_add hLpos]
      dsimp [scale]
      ring
    _ ≤ _ := mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)) (by positivity) hA.le
  have hcoef : B * L ^ B * scale ≤ C₃ * L ^ C₃ := by
    calc
      _ = (B * W₀) * L ^ (B + W₀) := by rw [Real.rpow_add hLpos]; dsimp [scale]; ring
      _ ≤ _ := mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)) (by positivity) hC₃.le
  have hprice (v : ℝ) (hv : 0 < v) :
      B * L ^ B * (1 + Δ₀ / v) / M ≤ C₃ * L ^ C₃ * (1 + Δ / v) / M := by
    have hfactor : 1 + Δ₀ / v ≤ scale * (1 + Δ / v) := by
      calc
        _ ≤ scale + (scale * Δ) / v :=
          add_le_add hs (div_le_div_of_nonneg_right hwidth hv.le)
        _ = _ := by ring
    exact div_le_div_of_nonneg_right (calc
      _ ≤ B * L ^ B * (scale * (1 + Δ / v)) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = (B * L ^ B * scale) * (1 + Δ / v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef
        (by have := hWnonneg.trans hWle; positivity)) hM.le
  obtain ⟨hband, htail⟩ := hcube D hD Δ₀ hmoment test
  refine ⟨fun j => (hband j).trans (hprice _ ?_),
    fun v hv => (htail v hv).trans (hprice v hv),
    hfourth D hD Δ₀ hmoment hcriterion₀ test⟩
  unfold bandValue
  exact mul_pos (pow_pos (by norm_num) _) D.floorRange.1

private theorem taylor_marginal_bound {D : Trial} {j : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {π : Measure (Level × Level)} {f : Level × Level → Level}
    (hf : Measurable f) (hdom : π.map f ≤ ENNReal.ofReal C • TaylorBandRestriction D j)
    {m : Level → ℝ} (hm : Integrable m ((freeMeasure D).restrict (cdfBand D j)))
    (hm₀ : ∀ q, 0 ≤ m q) :
    Integrable (fun z => m (f z)) π ∧
      (∫ z, m (f z) ∂π) ≤ C * (∫ q in cdfBand D j, m q ∂freeMeasure D) := by
  have hsub : TaylorBandRestriction D j ≤ (freeMeasure D).restrict (cdfBand D j) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have ht := hm.mono_measure hsub
  have hscaled := ht.smul_measure (ENNReal.ofReal_ne_top (r := C))
  have hmapped := hscaled.mono_measure hdom
  refine ⟨hmapped.comp_measurable hf, ?_⟩
  calc
    _ = ∫ q, m q ∂π.map f := (integral_map hf.aemeasurable hmapped.aestronglyMeasurable).symm
    _ ≤ ∫ q, m q ∂(ENNReal.ofReal C • TaylorBandRestriction D j) :=
      integral_mono_measure hdom (Filter.Eventually.of_forall hm₀) hscaled
    _ = C * ∫ q, m q ∂TaylorBandRestriction D j := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_measure hsub (Filter.Eventually.of_forall hm₀) hm) hC

theorem integrate_taylor_moment_envelope (r : ℕ) {D : Trial} (hρ : 0 < D.ρ)
    {tag : MarkedTest} {j : ℕ} {C : ℝ} (hC : 0 ≤ C) {π : Measure (Level × Level)}
    (hπ : TaylorPriceDomain D tag j C π) {F : Level × Level → ℝ}
    (hF : AEStronglyMeasurable F π) {edgePrice creationPrice prefactor : ℝ}
    (hcreation : 0 ≤ creationPrice) (hfactor : 0 ≤ prefactor)
    (hedge : (∫ q in cdfBand D j, momentPower D q .overlap r ∂freeMeasure D) ≤ edgePrice)
    (hpoint : ∀ᵐ z ∂π, |F z| ≤
      prefactor * (momentPower D z.1 .overlap r + momentPower D z.2 .overlap r + creationPrice)) :
    Integrable F π ∧ (∫ z, |F z| ∂π) ≤ prefactor * C * (2 * edgePrice + creationPrice) := by
  have : IsFiniteMeasure π := hπ.1
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let m := fun q => momentPower D q .overlap r
  have hi : Integrable m ((freeMeasure D).restrict (cdfBand D j)) :=
    (integrable_overlapMoment D hρ r).restrict
  have hm₀ (q : Level) : 0 ≤ m q := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  obtain ⟨hi₁, hb₁⟩ := taylor_marginal_bound hC measurable_fst hπ.2.2.1 hi hm₀
  obtain ⟨hi₂, hb₂⟩ := taylor_marginal_bound hC measurable_snd hπ.2.2.2 hi hm₀
  have hmass : π.real univ ≤ C := by
    have h := (taylor_marginal_bound hC measurable_fst hπ.2.2.1
      (integrable_const (1 : ℝ)) (fun _ => zero_le_one)).2
    simp only [integral_const, smul_eq_mul, mul_one] at h
    have he : ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 1 := by
      have hv : (freeMeasure D).real univ = 1 - D.s := by
        rw [Measure.real, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
          ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
      rw [Measure.real, Measure.restrict_apply_univ]
      exact (measureReal_mono (μ := freeMeasure D) (subset_univ _)).trans
        (hv.trans_le (by linarith [D.floorRange.1]))
    exact h.trans (mul_le_of_le_one_right hC he)
  let G := fun (z : Level × Level) => prefactor * (m z.1 + m z.2 + creationPrice)
  have hiG : Integrable G π := (((hi₁.add hi₂).add (integrable_const _)).const_mul _)
  have hiF := hiG.mono' hF (by simpa only [Real.norm_eq_abs, G, m] using hpoint)
  refine ⟨hiF, ?_⟩
  have he : (∫ z, G z ∂π) = prefactor *
      ((∫ z, m z.1 ∂π) + (∫ z, m z.2 ∂π) + π.real univ * creationPrice) := by
    have h := integral_add (hi₁.add hi₂) (integrable_const (μ := π) creationPrice)
    simp only [Pi.add_apply] at h
    dsimp only [G]
    rw [integral_const_mul, h, integral_add hi₁ hi₂, integral_const, smul_eq_mul]
  calc
    _ ≤ ∫ z, G z ∂π := integral_mono_ae hiF.abs hiG hpoint
    _ = _ := he
    _ ≤ prefactor * ((C * edgePrice + C * edgePrice) + C * creationPrice) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (hb₁.trans (mul_le_mul_of_nonneg_left hedge hC))
          (hb₂.trans (mul_le_mul_of_nonneg_left hedge hC)))
        (mul_le_mul_of_nonneg_right hmass hcreation)) hfactor
    _ = _ := by ring

theorem taylor_weighted_cube_of_tail {D : Trial} {m : Level → ℝ}
    (hm : Measurable m) (hi : Integrable m (freeMeasure D)) (hm₀ : ∀ q, 0 ≤ m q)
    {B Δ : ℝ} (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (htail : ∀ v : ℝ, 0 < v →
      (∫ q in {q : Level | v ≤ cdf D q}, m q ∂freeMeasure D) ≤ B * (1 + Δ / v)) :
    (∫ q, (cdf D q + Δ) * m q ∂freeMeasure D) ≤ 4 * B * (1 + Δ ^ 2 / D.s) := by
  let η := (freeMeasure D).withDensity (fun q => ENNReal.ofReal (m q))
  have : IsFiniteMeasure η := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  let A := fun v : ℝ => {q : Level | v ≤ cdf D q}
  let tail := fun v : ℝ => η.real (A v)
  have hs : 0 < D.s := D.floorRange.1
  have hs₁ : D.s ≤ 1 := by linarith [D.floorRange.2]
  have hcdf : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hfloor (q : Level) : D.s ≤ cdf D q := scalarFloor_cdf_lower D.profile.property q.property.1
  have htop (q : Level) : cdf D q ≤ 1 := Paper.parisiCDF_le_one D.profile.val q
  have htail' (v : ℝ) (hv : 0 < v) : tail v ≤ B * (1 + Δ / v) := by
    have hA : MeasurableSet (A v) := measurableSet_le measurable_const hcdf
    have hmass : tail v = ∫ q in A v, m q ∂freeMeasure D := by
      have he := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := freeMeasure D)
        hm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun _ : Level => (1 : ℝ)) hA
      simpa only [η, tail, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (hm₀ _)] using he
    exact hmass.le.trans (htail v hv)
  have hmax (v : ℝ) : A v = A (max D.s v) := by
    ext q
    change v ≤ cdf D q ↔ max D.s v ≤ cdf D q
    exact ⟨fun h => max_le (hfloor q) h, fun h => (le_max_right _ _).trans h⟩
  have htotal : η.real univ ≤ B * (1 + Δ / D.s) := by
    have he : A D.s = univ := eq_univ_of_forall hfloor
    simpa only [tail, he] using htail' D.s hs
  have hfin : Integrable (fun q : Level => cdf D q) η := by
    refine Integrable.of_bound hcdf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg ((le_of_lt hs).trans (hfloor q))] using htop q
  let t := Δ / Real.sqrt D.s
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hroot : 0 < Real.sqrt D.s := Real.sqrt_pos.2 hs
  have hpt : ∀ᵐ v ∂ν, tail v ≤ B * (1 + t * v ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have hpos := hv.1
    have hmaxpos : 0 < max D.s v := hs.trans_le (le_max_left _ _)
    have hmaxroot : Real.sqrt D.s * Real.sqrt v ≤ max D.s v := calc
      _ ≤ Real.sqrt (max D.s v) * Real.sqrt (max D.s v) :=
        mul_le_mul (Real.sqrt_le_sqrt (le_max_left _ _)) (Real.sqrt_le_sqrt (le_max_right _ _))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hmaxpos.le
    have hd : Δ / max D.s v ≤ t * v ^ (-(1 / 2 : ℝ)) := calc
      _ ≤ Δ / (Real.sqrt D.s * Real.sqrt v) :=
        div_le_div_of_nonneg_left hΔ (mul_pos hroot (Real.sqrt_pos.2 hpos)) hmaxroot
      _ = _ := by rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]; simp only [t, div_eq_mul_inv, mul_inv, mul_assoc]
    have he : tail v = tail (max D.s v) := congrArg η.real (hmax v)
    exact (he.le.trans (htail' _ hmaxpos)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hB)
  have hrpow : Integrable (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) ν :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).1
  have hi_rpow : (∫ v : ℝ, v ^ (-(1 / 2 : ℝ)) ∂ν) = 2 := by
    change (∫ v in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ))) = 2
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  have hvol : ν.real univ = 1 := by simp [ν, Measure.real, Real.volume_Ioc]
  have est : (∫ q, cdf D q ∂η) ≤ B * (1 + 2 * t) := by
    have hcb := hfin.integral_eq_integral_Ioc_meas_le
      (Filter.Eventually.of_forall fun q => hs.le.trans (hfloor q))
      (Filter.Eventually.of_forall htop)
    rw [hcb]
    change (∫ v, tail v ∂ν) ≤ _
    calc
      _ ≤ ∫ v, B * (1 + t * v ^ (-(1 / 2 : ℝ))) ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          (((integrable_const (1 : ℝ)).add (hrpow.const_mul t)).const_mul B) hpt
      _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hrpow.const_mul t),
          integral_const, hvol, smul_eq_mul, one_mul, integral_const_mul, hi_rpow]
        ring
  have hroot₁ : Real.sqrt D.s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs₁
  have hΔt : Δ ≤ t := by
    apply (le_div_iff₀ hroot).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot₁ hΔ
  have htsq : t ^ 2 = Δ ^ 2 / D.s := by rw [show t = Δ / Real.sqrt D.s by rfl, div_pow, Real.sq_sqrt hs.le]
  have htb : t ≤ 1 + Δ ^ 2 / D.s := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hint : (∫ q, (cdf D q + Δ) ∂η) = ∫ q, (cdf D q + Δ) * m q ∂freeMeasure D := by
    unfold η
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      change (ENNReal.ofReal (m q)).toReal • (cdf D q + Δ) = (cdf D q + Δ) * m q
      rw [ENNReal.toReal_ofReal (hm₀ q), smul_eq_mul, mul_comm]
  rw [← hint, integral_add hfin (integrable_const Δ), integral_const, smul_eq_mul]
  calc
    _ ≤ B * (1 + 2 * t) + (B * (1 + Δ / D.s)) * Δ :=
      add_le_add est (mul_le_mul_of_nonneg_right htotal hΔ)
    _ = B * (1 + 2 * t + Δ + Δ ^ 2 / D.s) := by ring
    _ ≤ _ := by
      have he : 1 + 2 * t + Δ + Δ ^ 2 / D.s ≤ 4 * (1 + Δ ^ 2 / D.s) := by linarith
      exact (mul_le_mul_of_nonneg_left he hB).trans_eq (by ring)

theorem momentTrial_of_sourceDomain (slope : PenalizedSlopeStatement) {D : Trial}
    {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial) : MomentTrial D := by
  have hρ := sourceTestDomain_time_pos domain
  obtain ⟨hβ, hN, sectionFive⟩ := domain
  refine ⟨hN, hβ, hρ, ?_⟩
  cases trial with
  | ordinary =>
    intro q hq z
    exact (slope.2.2 D hβ hρ sectionFive.2.2.1 q hq z).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  | hard =>
    obtain ⟨_, _, _, _, μ, _, _, hmin⟩ := sectionFive
    exact (slope.1 D (hardCenter (atProfile D μ)) hmin).2
  | middle =>
    obtain ⟨_, _, _, _, _, μ, _, hmin⟩ := sectionFive
    exact (slope.1 D (middleCenter (atProfile D μ)) hmin).2

end SKUpper
