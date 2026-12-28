module
public import SKUpper.Statements.III.NonreservedWidthAdmissionV4
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Assemblies.III.TaylorMomentEstimates
import QuantitativeFollowup.FollowupCavityThirdRestMomentThermalEndpoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter QuantitativePaper
open scoped ENNReal BigOperators Classical

namespace SKUpper

private theorem one_le_logSize (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h : (1 : ℝ) ≤ 2 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [Real.log_nonneg h]

private theorem signedMass_pos (D : Trial) (hρ : 0 < D.ρ) : 0 < signedMass D := by
  unfold signedMass clockMass fieldSpeed
  exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

private theorem freeRank_pushforward (D : Trial) :
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D := by
  unfold freeRanks freeQuantile freeMeasure
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, QuantitativeFollowup.parisiFreeQuantile_map]

private theorem measurable_freeQuantile (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private theorem finite_freeRanks (D : Trial) : IsFiniteMeasure (freeRanks D.s) := by
  refine ⟨?_⟩
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private theorem cdf_measurable (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe

private theorem earlier_marginal_band {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ}
    {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    (hDomain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg) :
    (orderedTest (extractIndexedV2 D E Kext)).map Prod.snd ≤ (freeMeasure D).restrict (cdfBand D i) := by
  obtain ⟨_, _, _, _, _, _, ⟨sources, physicalOrigin, cdfOrigin, hE⟩, _, hπsnd, _⟩ := hDomain.1
  exact hπsnd.trans (hE.1.trans (Measure.restrict_mono inter_subset_left le_rfl))

private theorem earlier_marginal_upperSet {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ}
    {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    (hDomain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg) :
    (orderedTest (extractIndexedV2 D E Kext)).map Prod.snd ≤
      (freeMeasure D).restrict {q : Level | signedBand D i ≤ cdf D q} :=
  (earlier_marginal_band hDomain).trans (Measure.restrict_mono (fun _ h => h.2.1) le_rfl)

private theorem cubeHolderConjugate : (3 : ℝ).HolderConjugate (3 / 2) := by
  norm_num [Real.holderConjugate_iff]

private theorem integral_rpow_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∫ x, f x ^ (1 / p) ∂μ) ≤ (∫ x, f x ∂μ) ^ (1 / p) * (μ.real univ) ^ (1 / q) := by
  let g := fun x => f x ^ (1 / p)
  have hpow (x : X) : g x ^ p = f x := by
    dsimp [g]
    rw [← Real.rpow_mul (hn x), one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hm : AEStronglyMeasurable g μ := (hf.aemeasurable.pow_const _).aestronglyMeasurable
  have hg (x : X) : 0 ≤ g x := Real.rpow_nonneg (hn x) _
  have hLp : MemLp g (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hm (by simp [hpq.pos]) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hpq.nonneg, Real.norm_of_nonneg (hg _), hpow] using hf
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hg)
    (Eventually.of_forall (fun _ => zero_le_one)) hLp (memLp_const (1 : ℝ))
  simpa only [mul_one, hpow, Real.one_rpow, integral_const, smul_eq_mul] using h

private theorem measurableSet_cdfBand (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  let y := signedBand D j
  have h := cdf_measurable D
  exact (MeasurableSet.const (y ≤ 1)).inter ((measurableSet_le measurable_const h).inter
    ((measurableSet_lt h measurable_const).union
      ((MeasurableSet.const (1 < 2 * y)).inter (measurableSet_eq_fun h measurable_const))))

private theorem cdfBand_mass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * signedBand D j := by
  let y := signedBand D j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hy : 0 < y := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  rw [measureReal_def, Measure.restrict_apply_univ, ← freeRank_pushforward D,
    Measure.map_apply (measurable_freeQuantile D) (measurableSet_cdfBand D j), freeRanks,
    Measure.restrict_apply (measurable_freeQuantile D (measurableSet_cdfBand D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hy.le)
  rw [← sub_zero (2 * signedBand D j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hw, hfree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hfree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hu : cdf D (freeQuantile D w) < 2 * y := by
    rcases hw.2.2 with hu | ⟨hu, htop⟩
    · exact hu
    · rwa [htop]
  exact ⟨hfree.1, by linarith [D.floorRange.1]⟩

open QuantitativePaper QuantitativeFollowup FourPapersCommon in
theorem signedCube_continuous (D : Trial) (hρ : 0 < D.ρ) :
    Continuous (fun q => momentPower D q .overlap 3) := by
  let t := oldTime D
  have ht : t < 1 := by dsimp [t, oldTime]; linarith
  let R := standardSKOffDiagonalModel D.N D.β t D.positiveBeta.ne' ht
  let P := anisotropicBinarySpinProbability R D.profile.val D.s
  let f : Level × (Configuration D.N × Configuration D.N) → ℝ :=
    fun z => |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D z.1|^3
  have hf : Continuous f := by
    have hO : Continuous (Function.uncurry (overlap D.N)) := continuous_of_discreteTopology
    have hE : Continuous (expectedSelfOverlap D) := continuous_vectorMeanOverlap
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    exact ((hO.comp continuous_snd).sub (hE.comp continuous_fst)).abs.pow 3
  have he (q : Level) : (∫ a, f (q,a) ∂(P q : Measure _)) = momentPower D q .overlap 3 := by
    let U := fun a : Configuration D.N × Configuration D.N => f (q,a)
    let Q := cavityThreeDescendantLaw R D.profile.val D.s q
    let Q' := cavityVectorThreeDescendantLaw (n := D.N) D.profile.val D.β t D.s ht.le q
    have hU := measurable_of_finite U
    have hQ := integral_map (μ := Q) (f := fun z => U z.2)
      (measurable_id.prodMap measurable_fst).aemeasurable (hU.comp measurable_snd).aestronglyMeasurable
    have hQ' := integral_map (μ := Q') (f := fun z : ForkSample D => U z.2)
      (measurable_id.prodMap measurable_fst).aemeasurable (hU.comp measurable_snd).aestronglyMeasurable
    change (∫ a, U a ∂(P q : Measure _)) = _
    have hNative := standardSKOffDiagonalThreeDescendant_integral (n := D.N) D.profile.val D.β t D.s
      D.positiveBeta.ne' ht q (fun z => U z.1)
    have hP : (P q : Measure _) = (anisotropicFreshTerminalPairLaw R D.profile.val D.s q).map Prod.snd :=
      anisotropicBinarySpinProbability_eq_fresh_pair R D.profile.val D.s q
    have hLeft : Q.map (Prod.map id Prod.fst) = anisotropicFreshTerminalPairLaw R D.profile.val D.s q :=
      cavityThreeDescendantLaw_pair_projection R D.profile.val D.s q
    have hRight : Q'.map (Prod.map id Prod.fst) = replicaLaw D q :=
      cavityVectorThreeDescendantLaw_pair_projection D.profile.val D.β t D.s ht.le q
    rw [hLeft] at hQ
    rw [hRight] at hQ'
    rw [hP, integral_map measurable_snd.aemeasurable hU.aestronglyMeasurable, hQ]
    exact hNative.trans hQ'.symm
  rw [show (fun r => momentPower D r .overlap 3) = _ from (funext he).symm]
  exact continuous_integral_probability_family f hf _
    (continuous_anisotropicBinarySpinProbability_split R D.profile.val D.s)

private theorem reverseStrip_integral {π : Measure (Level × Level)}
    {μ : Measure Level} [IsFiniteMeasure π] [SFinite μ] {F : Level → ℝ}
    (hi : Integrable F μ) (hF : ∀ r, 0 ≤ F r)
    {T : ℝ} (hs : ∀ r : Level, π.real {z | z.2 ≤ r ∧ r ≤ z.1} ≤ T) :
    Integrable (fun z => ∫ r in Icc z.2 z.1, F r ∂μ) π ∧
    (∫ z, ∫ r in Icc z.2 z.1, F r ∂μ ∂π) ≤ T * ∫ r, F r ∂μ := by
  let S : Set ((Level × Level) × Level) := {zr | zr.1.2 ≤ zr.2 ∧ zr.2 ≤ zr.1.1}
  let coeMeas := (measurable_subtype_coe : Measurable (fun r : Level => (r : ℝ)))
  have hS : MeasurableSet S :=
    (measurableSet_le (coeMeas.comp measurable_fst.snd) (coeMeas.comp measurable_snd)).inter
      (measurableSet_le (coeMeas.comp measurable_snd) (coeMeas.comp measurable_fst.fst))
  let G : (Level × Level) × Level → ℝ := S.indicator (F ∘ Prod.snd)
  have hG : Integrable G (π.prod μ) := by
    have hprod : Integrable (F ∘ Prod.snd) (π.prod μ) := hi.comp_snd π
    exact hprod.indicator hS
  have hsection (z : Level × Level) :
      (∫ r, G (z,r) ∂μ) = ∫ r in Icc z.2 z.1, F r ∂μ := by
    rw [← integral_indicator measurableSet_Icc]
    rfl
  have heq : (fun z => ∫ r, G (z,r) ∂μ) = fun z => ∫ r in Icc z.2 z.1, F r ∂μ :=
    funext hsection
  refine ⟨heq ▸ hG.integral_prod_left, ?_⟩
  simp_rw [← hsection]
  rw [← integral_prod G hG, integral_prod_symm G hG, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul T) ?_
  · exact ae_of_all _ fun r => integral_nonneg fun z =>
      Set.indicator_nonneg (fun _ _ => hF r) _
  · refine ae_of_all _ fun r => ?_
    have hB : MeasurableSet {z : Level × Level | z.2 ≤ r ∧ r ≤ z.1} :=
      (measurableSet_le (coeMeas.comp measurable_snd) (measurable_const (a := (r : ℝ)))).inter
        (measurableSet_le (measurable_const (a := (r : ℝ))) (coeMeas.comp measurable_fst))
    change (∫ z : Level × Level,
      {z : Level × Level | z.2 ≤ r ∧ r ≤ z.1}.indicator (fun _ => F r) z ∂π) ≤ T * F r
    rw [integral_indicator_const _ hB, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hs r) (hF r)

private theorem signedBand_pos (D : Trial) (j : ℕ) : 0 < signedBand D j :=
  mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1

private theorem cdfBand_cover (D : Trial) (r : Level) : ∃ j, r ∈ cdfBand D j := by
  have hs : D.s ≤ cdf D r := by
    have h := D.profile.property
    rw [QuantitativePaper.mem_scalarFloor_iff, QuantitativePaper.zeroMass_eq_parisiCDF_zero] at h
    exact h.trans (Paper.parisiCDF_monotone D.profile.val r.property.1)
  obtain ⟨j, hlo, hup⟩ := exists_nat_pow_near ((one_le_div D.floorRange.1).2 hs)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, ?_, ?_, Or.inl ?_⟩
  · exact ((le_div_iff₀ D.floorRange.1).1 hlo).trans (Paper.parisiCDF_le_one _ _)
  · exact (le_div_iff₀ D.floorRange.1).1 hlo
  · have h := (div_lt_iff₀ D.floorRange.1).1 hup
    change cdf D r < 2 * (2 ^ j * D.s)
    rw [pow_succ] at h
    linarith only [h]

private theorem cdfBand_index_le (D : Trial) {d S k : ℝ} (hS : 0 < S) (hk : 0 ≤ k)
    (hd : (D.N : ℝ)⁻¹ ≤ d) (hScale : d ^ 2 / D.s ≤ S * logSize D.N ^ k) :
    ∀ j : ℕ, signedBand D j ≤ 1 → (j : ℝ) ≤ ((S + k + 2) / Real.log 2) * logSize D.N := by
  intro j hj
  let L := logSize D.N
  have hL : 1 ≤ L := one_le_logSize D.N
  have hL' : 0 < L := by linarith
  have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hn : (0 : ℝ) < (D.N : ℝ)⁻¹ := inv_pos.mpr hN
  have hs : 0 < D.s := D.floorRange.1
  have hNL : Real.log (D.N : ℝ) ≤ L := by
    have h := Real.log_le_log hN (show (D.N : ℝ) ≤ 2 + D.N by linarith)
    change _ ≤ 1 + Real.log (2 + D.N)
    linarith
  have hscale' : D.s⁻¹ ≤ (S * L ^ k) * (D.N : ℝ)^2 := by
    have h := (pow_le_pow_left₀ hn.le hd 2).trans ((div_le_iff₀ hs).1 hScale)
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hN _)] at h
    apply (inv_le_iff_one_le_mul₀ hs).2
    convert h using 1
    ring
  have hsLog := Real.log_le_log (inv_pos.mpr hs) hscale'
  rw [Real.log_inv, Real.log_mul (by positivity : S * L ^ k ≠ 0) (by positivity : (D.N : ℝ)^2 ≠ 0),
    Real.log_mul hS.ne' (by positivity : L ^ k ≠ 0), Real.log_rpow hL', Real.log_pow] at hsLog
  have hlogBand := Real.log_le_log (signedBand_pos D j) hj
  change Real.log ((2 : ℝ)^j * D.s) ≤ Real.log 1 at hlogBand
  rw [Real.log_mul (by positivity) hs.ne', Real.log_pow, Real.log_one] at hlogBand
  have hlogL := Real.log_le_sub_one_of_pos hL'
  have hlogS := Real.log_le_sub_one_of_pos hS
  have hLk := mul_le_mul_of_nonneg_left (show Real.log L ≤ L by linarith) hk
  have hSL := mul_le_mul_of_nonneg_left hL hS.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  change (j : ℝ) * Real.log 2 ≤ (S + k + 2) * L
  norm_num at hsLog
  nlinarith only [hNL, hsLog, hlogBand, hlogS, hLk, hSL]

private theorem overlapCube_nonneg (D : Trial) (q : Level) : 0 ≤ momentPower D q .overlap 3 :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem creationRoot_integral_le (D : Trial) (hρ : 0 < D.ρ) {d Q S k : ℝ}
    (hQ : 0 ≤ Q) (hS : 0 < S) (hk : 0 ≤ k) (hd : (D.N : ℝ)⁻¹ ≤ d)
    (hScale : d ^ 2 / D.s ≤ S * logSize D.N ^ k)
    (hLow : ∀ y ≥ D.s, y * (1 + d / y) ^ 2 ≤ y + 2*d + S * logSize D.N ^ k)
    (hCube : ∀ j : ℕ, (∫ r in cdfBand D j, momentPower D r .overlap 3 ∂freeMeasure D) ≤
      Q * (1 + d / signedBand D j)) :
    let L := logSize D.N
    let B := (S + k + 2) / Real.log 2
    let f := fun r => momentPower D r .overlap 3
    (∫ r, f r ^ (2 / 3 : ℝ) ∂freeMeasure D) ≤
      (B+2) * L * (Q ^ (2 / 3 : ℝ) * (6 * (1+S)* L^k)) := by
  intro L B f
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := ⟨freeMeasure_univ_lt_top D⟩
  have hL : 1 ≤ L := one_le_logSize D.N
  have hLn : 0 < L := zero_lt_one.trans_le hL
  have hBn : 0 ≤ B := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hLk : 1 ≤ L ^ k := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL hk
  have hd₀ : 0 ≤ d := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans hd
  let J := Nat.ceil (B*L) + 1
  let U := 6 * (1+S) * L^k
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [mul_nonneg hS.le (sub_nonneg.mpr hLk)]
  have hc : Continuous f := signedCube_continuous D hρ
  have hf : Integrable f ν := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hroot : Continuous (fun r => f r ^ (2 / 3 : ℝ)) :=
    hc.rpow_const fun _ => Or.inr (by norm_num)
  have hri : Integrable (fun r => f r ^ (2 / 3 : ℝ)) ν :=
    hroot.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn (r : Level) : 0 ≤ f r := overlapCube_nonneg D r
  have band_price (j : ℕ) : (∫ r in cdfBand D j, f r ^ (2 / 3 : ℝ) ∂ν) ≤ Q ^ (2 / 3 : ℝ) * U := by
    let y := signedBand D j
    by_cases hyo : y ≤ 1
    swap
    · have hempty : cdfBand D j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hyo h.1
      rw [hempty, Measure.restrict_empty, integral_zero_measure]
      exact mul_nonneg (Real.rpow_nonneg hQ _) (zero_le_one.trans hU)
    have hy := signedBand_pos D j
    have hsy : D.s ≤ y := by
      change D.s ≤ 2^j * D.s
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2)) D.floorRange.1.le
    have hS' : d^2 ≤ S * L^k := by
      exact ((div_le_iff₀ D.floorRange.1).1 hScale).trans
        (mul_le_of_le_one_right (by positivity) (by linarith [D.floorRange.2]))
    have hd' : d ≤ 1 + S * L^k := by nlinarith [sq_nonneg (d-1)]
    have hdraw : 2 * y * (1 + d/y)^2 ≤ U := by
      have hh := hLow y hsy
      change y * (1 + d/y)^2 ≤ _ at hh
      dsimp [U]
      nlinarith
    have hCube' : 0 ≤ ∫ r in cdfBand D j, f r ∂ν := integral_nonneg hfn
    have hcf : 0 ≤ 1 + d/y := by positivity
    have hb := integral_rpow_mean (μ := ν.restrict (cdfBand D j)) hf.restrict hfn cubeHolderConjugate.symm
    rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hb
    calc
      _ ≤ _ := hb
      _ ≤ (Q * (1+d/y)) ^ (2 / 3 : ℝ) * (2*y) ^ (1 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hCube' (hCube j) (by norm_num))
          (Real.rpow_le_rpow measureReal_nonneg (cdfBand_mass D j) (by norm_num))
          (Real.rpow_nonneg measureReal_nonneg _) (by positivity)
      _ = Q ^ (2 / 3 : ℝ) * (2*y*(1+d/y)^2) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow hQ hcf, Real.mul_rpow (by positivity : 0 ≤ 2*y) (sq_nonneg _),
          ← Real.rpow_natCast_mul hcf]
        norm_num
        ring
      _ ≤ Q ^ (2 / 3 : ℝ) * U := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hQ _)
        exact (Real.rpow_le_rpow (by positivity) hdraw (by norm_num)).trans
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hU (by norm_num : (1 : ℝ) / 3 ≤ 1))
  have hcover (r : Level) : f r ^ (2 / 3 : ℝ) ≤
      ∑ j ∈ Finset.range J, (cdfBand D j).indicator (fun s => f s ^ (2 / 3 : ℝ)) r := by
    obtain ⟨j, hj⟩ := cdfBand_cover D r
    have hle : (j : ℝ) ≤ (Nat.ceil (B*L) : ℝ) :=
      (cdfBand_index_le D hS hk hd hScale j hj.1).trans (Nat.le_ceil _)
    have hlt : j < J := Nat.lt_succ_of_le (by exact_mod_cast hle)
    rw [← indicator_of_mem hj (fun s => f s ^ (2 / 3 : ℝ))]
    exact Finset.single_le_sum (fun i _ => indicator_nonneg (fun s _ => Real.rpow_nonneg (hfn s) _) r)
      (Finset.mem_range.mpr hlt)
  have hpieces : ∀ j ∈ Finset.range J, Integrable
      ((cdfBand D j).indicator (fun s => f s ^ (2 / 3 : ℝ))) ν :=
    fun j _ => hri.indicator (measurableSet_cdfBand D j)
  have hJ : (J : ℝ) ≤ (B+2)*L := by
    have h := Nat.ceil_lt_add_one_of_gt_neg_one (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (mul_nonneg hBn hLn.le))
    change (↑(Nat.ceil (B*L) + 1) : ℝ) ≤ _
    push_cast
    linarith
  calc
    _ ≤ ∫ r, ∑ j ∈ Finset.range J, (cdfBand D j).indicator (fun s => f s ^ (2 / 3 : ℝ)) r ∂ν :=
      integral_mono hri (integrable_finsetSum _ hpieces) hcover
    _ = ∑ j ∈ Finset.range J, ∫ r in cdfBand D j, f r ^ (2 / 3 : ℝ) ∂ν := by
      rw [integral_finsetSum _ hpieces]
      exact Finset.sum_congr rfl fun j _ => integral_indicator (measurableSet_cdfBand D j)
    _ ≤ ∑ _j ∈ Finset.range J, Q ^ (2 / 3 : ℝ) * U := Finset.sum_le_sum fun j _ => band_price j
    _ = (J : ℝ) * (Q ^ (2 / 3 : ℝ) * U) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.rpow_nonneg hQ _) (zero_le_one.trans hU))

def crossedReuseEnvelope (D : Trial) (z : Level × Level) : ℝ :=
  let f := fun r => momentPower D r .overlap 3
  let I := ∫ r, f r ^ (2 / 3 : ℝ) ∂freeMeasure D
  signedMesh D * (f z.2 ^ (1 / 3 : ℝ) * I + f z.2) +
    ∫ r in Icc z.2 z.1, f r ∂freeMeasure D

theorem crossedReuseEnvelope_integral
    (admission : NonreservedWidthAdmissionV4Statement) (cube : IntegratedCubeStatement)
    (slope : PenalizedSlopeStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (E : ExtractionInput) (Kext Δ Cw Cg : ℝ), D.β = β →
        NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
        let π := orderedTest (extractIndexedV2 D E Kext)
        Integrable (crossedReuseEnvelope D) π ∧
        (∫ z, crossedReuseEnvelope D z ∂π) ≤
          C * logSize D.N ^ C * (signedMesh D * (1 + Δ / signedBand D i) / signedMass D) := by
  obtain ⟨A, Ccmp, S, k, hA, hcmp, hS, hk, hwidth⟩ := admission β hβ
  obtain ⟨B, hB, hcube⟩ := cube β Ccmp (by linarith) hcmp
  let H := ((S + k + 2) / Real.log 2 + 2) * (6 * (1+S))
  let c := B*A*(H+2)
  let e := B+A+k+1
  let C := c+e
  have hH : 0 ≤ H := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hc : 0 < c := by dsimp [c]; positivity
  have he : 0 < e := by dsimp [e]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D K tag i E Kext Δ Cw Cg hD hDomain π
  let f := fun r => momentPower D r .overlap 3
  let g := fun r => f r ^ (2 / 3 : ℝ)
  let l := fun r => f r ^ (1 / 3 : ℝ)
  let ν := freeMeasure D
  let v := signedBand D i
  let Sset : Set Level := {r | v ≤ cdf D r}
  let νv := ν.restrict Sset
  let μ := π.map Prod.snd
  let L := logSize D.N
  let M := signedMass D
  let T := signedMesh D
  let I := ∫ r, g r ∂ν
  let Q := B * L ^ B / M
  let R := A * L ^ A * (1 + Δ/v)
  have hμv : μ ≤ νv := earlier_marginal_upperSet hDomain
  have hμν : μ ≤ ν := hμv.trans Measure.restrict_le_self
  have hνv : IsFiniteMeasure ν := ⟨freeMeasure_univ_lt_top D⟩
  let _ : IsFiniteMeasure ν := hνv
  let _ : IsFiniteMeasure μ := ⟨(hμν univ).trans_lt (measure_lt_top _ _)⟩
  let _ : IsFiniteMeasure π := by
    refine ⟨?_⟩
    have h : μ univ = π univ := by rw [show μ = π.map Prod.snd from rfl,
      Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
    rw [← h]
    exact measure_lt_top _ _
  obtain ⟨hSection, _, hρ, _, hv, hΔ, _, _, _, _, hGeom, hReverse, _⟩ := hDomain.1
  have hTrial := momentTrial_of_sourceDomain slope ⟨hSection.1, hSection.2.1, hSection⟩
  let d := comparisonWidth D tag A A
  obtain ⟨_, hd, hComparison, hCal, _, hRatio, hLow⟩ := hwidth D K tag i E Kext Δ Cw Cg hD hDomain
  have hMc : MomentComparison D Ccmp d := ⟨hTrial, hd, fun q => hComparison.1 q q.property⟩
  have hL : 1 ≤ L := one_le_logSize D.N
  have hpL : 0 < L := zero_lt_one.trans_le hL
  have hpM : 0 < M := signedMass_pos D hρ
  have hT : 0 ≤ T := by unfold T signedMesh endpointWidth; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR : 1 ≤ R := by
    have hLa : 1 ≤ L ^ A := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (zero_le_one.trans hA)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hLa)
      (le_add_of_nonneg_right (div_nonneg hΔ hv.le))
  have hLk : 1 ≤ L ^ (k+1) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (by linarith : 0 ≤ k+1)
  have hfn : ∀ r : Level, 0 ≤ f r := overlapCube_nonneg D
  have hfc : Continuous f := signedCube_continuous D hρ
  have hgc : Continuous g := hfc.rpow_const (fun _ => Or.inr (by norm_num))
  have hlc : Continuous l := hfc.rpow_const (fun _ => Or.inr (by norm_num))
  have hfi : Integrable f ν := hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable g ν := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hli : Integrable l ν := hlc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hin : 0 ≤ I := integral_nonneg fun r => Real.rpow_nonneg (hfn r) _
  have hBand (j : ℕ) : (∫ r in cdfBand D j, f r ∂ν) ≤ Q * (1 + d / signedBand D j) := by
    have h := (hcube D hD d hMc .overlap).1 j
    simpa only [Q, M, L, signedMass, signedBand, div_mul_eq_mul_div] using h
  have hTop : (∫ r, f r ∂νv) ≤ Q * R := by
    calc
      _ ≤ Q * (1+d/v) := by
        simpa only [Q, M, L, signedMass, div_mul_eq_mul_div] using (hcube D hD d hMc .overlap).2 v hv
      _ ≤ _ := mul_le_mul_of_nonneg_left hRatio hQ
  have hI : I ≤ Q ^ (2 / 3 : ℝ) * (H * L ^ (k+1)) := by
    refine (creationRoot_integral_le D hρ hQ hS hk hd hCal hLow hBand).trans_eq ?_
    rw [Real.rpow_add hpL, Real.rpow_one]
    dsimp only [H]
    ring
  have hmass : μ.real univ ≤ 1 := by
    apply ENNReal.toReal_le_of_le_ofReal (by norm_num : (0 : ℝ) ≤ 1)
    apply (hμν univ).trans
    rw [show ν = freeMeasure D from rfl, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ]
    exact ENNReal.ofReal_le_ofReal (by linarith [D.floorRange.1])
  have hμF : (∫ r, f r ∂μ) ≤ Q * R :=
    (integral_mono_measure hμv (ae_of_all _ hfn) hfi.restrict).trans hTop
  have hπF : (∫ z, f z.2 ∂π) ≤ Q * R := by
    rw [← integral_map measurable_snd.aemeasurable hfc.measurable.aestronglyMeasurable]
    exact hμF
  have hπl : (∫ z, l z.2 ∂π) ≤ (Q * R) ^ (1 / 3 : ℝ) := by
    rw [← integral_map measurable_snd.aemeasurable hlc.measurable.aestronglyMeasurable]
    refine (integral_rpow_mean (hfi.mono_measure hμν) hfn cubeHolderConjugate).trans ?_
    calc
      _ ≤ (Q * R) ^ (1 / 3 : ℝ) * 1 ^ (1 / (3 / 2) : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (integral_nonneg hfn) hμF (by norm_num))
          (Real.rpow_le_rpow measureReal_nonneg hmass (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [Real.one_rpow, mul_one]
  have hπlI : (∫ z, l z.2 ∂π) * I ≤ Q * R * (H * L ^ (k+1)) := by
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    calc
      _ ≤ (Q*R) ^ (1 / 3 : ℝ) * (Q ^ (2 / 3 : ℝ) * (H * L ^ (k+1))) :=
        mul_le_mul hπl hI hin (by positivity)
      _ = Q * R ^ (1 / 3 : ℝ) * (H * L ^ (k+1)) := by
        rw [Real.mul_rpow hQ hR₀]
        calc
          _ = (Q ^ (1 / 3 : ℝ) * Q ^ (2 / 3 : ℝ)) * R ^ (1 / 3 : ℝ) * (H * L ^ (k+1)) := by ring
          _ = _ := by rw [← Real.rpow_add' hQ (by norm_num), show (1 : ℝ)/3 + 2/3 = 1 by norm_num,
                        Real.rpow_one]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hQ
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 : ℝ)/3 ≤ 1)
  have hSset : MeasurableSet Sset := measurableSet_le measurable_const (cdf_measurable D)
  have hqTop : ∀ᵐ z ∂π, z.2 ∈ Sset := by
    have hm : ∀ᵐ r ∂μ, r ∈ Sset := ae_mono hμv (ae_restrict_mem hSset)
    exact (ae_map_iff (μ := π) (f := Prod.snd) measurable_snd.aemeasurable hSset).1 hm
  obtain ⟨hstripI, hstrip⟩ := reverseStrip_integral (π := π) (μ := νv) hfi.restrict hfn hReverse
  have hStripEq : (fun z : Level × Level => ∫ r in Icc z.2 z.1, f r ∂ν) =ᵐ[π]
      fun z => ∫ r in Icc z.2 z.1, f r ∂νv := by
    filter_upwards [hqTop] with z hz
    have hsub : Icc z.2 z.1 ⊆ Sset := fun r hr => hz.trans (Paper.parisiCDF_monotone D.profile.val hr.1)
    rw [show νv = ν.restrict Sset from rfl, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub]
  have hhli : Integrable (fun z : Level × Level => l z.2) π :=
    (hli.mono_measure hμν).comp_measurable measurable_snd
  have hhfi : Integrable (fun z : Level × Level => f z.2) π :=
    (hfi.mono_measure hμν).comp_measurable measurable_snd
  have hhI : Integrable (fun z : Level × Level => T * (l z.2 * I + f z.2)) π :=
    ((hhli.mul_const I).add hhfi).const_mul T
  have hstripI' := hstripI.congr hStripEq.symm
  refine ⟨hhI.add hstripI', ?_⟩
  change (∫ z, T * (l z.2 * I + f z.2) + (∫ r in Icc z.2 z.1, f r ∂ν) ∂π) ≤ _
  rw [integral_add hhI hstripI', integral_const_mul, integral_add (hhli.mul_const I) hhfi,
    integral_mul_const, integral_congr_ae hStripEq]
  calc
    _ ≤ T * (Q*R*(H*L^(k+1)) + Q*R) + T*(Q*R) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hπlI hπF) hT)
        (hstrip.trans (mul_le_mul_of_nonneg_left hTop hT))
    _ ≤ T * (Q*R*((H+2)*L^(k+1))) := by
      have hnon := mul_nonneg hT (mul_nonneg hQ (zero_le_one.trans hR))
      nlinarith only [mul_le_mul_of_nonneg_left hLk hnon]
    _ = c * L ^ e * (T * (1+Δ/v) / M) := by
      dsimp only [c,e,Q,R]
      rw [Real.rpow_add hpL, Real.rpow_add hpL, Real.rpow_add hpL, Real.rpow_add hpL, Real.rpow_one]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_add_of_nonneg_right he.le)
        (Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_left hc.le)) (by positivity) hC.le

end SKUpper
