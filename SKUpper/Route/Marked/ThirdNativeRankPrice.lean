module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.ActiveRowCorners
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.IntegratedFourth
public import SKUpper.Assemblies.III.TaylorThirdNativeCellsV2
public import SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2
public import SKUpper.Assemblies.III.TaylorThirdOccurrenceV2
public import SKUpper.Marked.RankedSchedule
import all SKUpper.Assemblies.III.TaylorOverlapTransport
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import all SKUpper.Assemblies.III.TaylorThirdOccurrenceV2

@[expose] public section
noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal

namespace SKUpper.Route.MarkedHeat.ThirdNative
def cube (D : Trial) (z : Level) : ℝ := momentPower D z .overlap 3

private theorem cube_nonneg (D : Trial) (z : Level) : 0 ≤ cube D z :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

private theorem cube_continuous (D : Trial) (hρ : 0 < D.ρ) : Continuous (cube D) := by
  have ht : oldTime D < 1 := sub_lt_self _ hρ
  let S := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let f : Level × (Configuration D.N × Configuration D.N) → ℝ := fun z =>
    |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D z.1| ^ (3 : ℕ)
  have hmean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hF : Continuous f :=
    (((continuous_of_discreteTopology (f := Function.uncurry (overlap D.N))).comp continuous_snd).sub
      (hmean.comp continuous_fst)).abs.pow 3
  have hEq (q : Level) : cube D q =
      ∫ u, f (q, u) ∂(anisotropicBinarySpinProbability S D.profile.val D.s q : Measure _) := by
    rw [← SKUpper.physical_replica_pair_law D ht]
    have hu : Measurable (fun u : Configuration D.N × Configuration D.N => f (q, u)) :=
      measurable_of_finite _
    exact (integral_map (μ := replicaLaw D q) measurable_snd.aemeasurable hu.aestronglyMeasurable).symm
  rw [show cube D = _ from funext hEq]
  exact continuous_integral_probability_family f hF _
    (continuous_anisotropicBinarySpinProbability_split S D.profile.val D.s)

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
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Filter.Eventually.of_forall hg)
    (Filter.Eventually.of_forall (fun _ => zero_le_one)) hLp (memLp_const (1 : ℝ))
  simpa only [mul_one, hpow, Real.one_rpow, integral_const, smul_eq_mul] using h

private theorem measurableSet_cdfBand (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  let y := bandValue D.s j
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe
  exact (MeasurableSet.const (y ≤ 1)).inter ((measurableSet_le measurable_const h).inter
    ((measurableSet_lt h measurable_const).union
      ((MeasurableSet.const (1 < 2 * y)).inter (measurableSet_eq_fun h measurable_const))))

private theorem cdfBand_mass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let y := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hy : 0 < y := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hmeas : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, ← hmap,
    Measure.map_apply hmeas (measurableSet_cdfBand D j), freeRanks,
    Measure.restrict_apply (hmeas (measurableSet_cdfBand D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hy.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hw, hfree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hfree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hu : cdf D (freeQuantile D w) < 2 * y := by
    rcases hw.2.2 with hu | ⟨hu, htop⟩
    · exact hu
    · rwa [htop]
  exact ⟨hfree.1, by linarith [D.floorRange.1]⟩

private theorem bandValue_pos (D : Trial) (j : ℕ) : 0 < bandValue D.s j :=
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
    ∀ j : ℕ, bandValue D.s j ≤ 1 → (j : ℝ) ≤ ((S + k + 2) / Real.log 2) * logSize D.N := by
  intro j hj
  let L := logSize D.N
  have hL : 1 ≤ L := SKUpper.logSize_ge_one D.N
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
  have hlogBand := Real.log_le_log (bandValue_pos D j) hj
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

private theorem creationRoot_integral_le (D : Trial) (hρ : 0 < D.ρ) {d Q S k : ℝ}
    (hQ : 0 ≤ Q) (hS : 0 < S) (hk : 0 ≤ k) (hd : (D.N : ℝ)⁻¹ ≤ d)
    (hScale : d ^ 2 / D.s ≤ S * logSize D.N ^ k)
    (hLow : ∀ y ≥ D.s, y * (1 + d / y) ^ 2 ≤ y + 2*d + S * logSize D.N ^ k)
    (hCube : ∀ j : ℕ, (∫ r in cdfBand D j, cube D r ∂freeMeasure D) ≤
      Q * (1 + d / bandValue D.s j)) :
    let L := logSize D.N
    let B := (S + k + 2) / Real.log 2
    let f := fun r => cube D r
    (∫ r, f r ^ (2 / 3 : ℝ) ∂freeMeasure D) ≤
      (B+2) * L * (Q ^ (2 / 3 : ℝ) * (6 * (1+S)* L^k)) := by
  intro L B f
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hL : 1 ≤ L := SKUpper.logSize_ge_one D.N
  have hLn : 0 < L := zero_lt_one.trans_le hL
  have hBn : 0 ≤ B := by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hLk : 1 ≤ L ^ k := by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL hk
  have hd₀ : 0 ≤ d := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans hd
  let J := Nat.ceil (B*L) + 1
  let U := 6 * (1+S) * L^k
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [mul_nonneg hS.le (sub_nonneg.mpr hLk)]
  have hc : Continuous f := cube_continuous D hρ
  have hf : Integrable f ν := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hroot : Continuous (fun r => f r ^ (2 / 3 : ℝ)) :=
    hc.rpow_const fun _ => Or.inr (by norm_num)
  have hri : Integrable (fun r => f r ^ (2 / 3 : ℝ)) ν :=
    hroot.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn (r : Level) : 0 ≤ f r := cube_nonneg D r
  have band_price (j : ℕ) : (∫ r in cdfBand D j, f r ^ (2 / 3 : ℝ) ∂ν) ≤ Q ^ (2 / 3 : ℝ) * U := by
    let y := bandValue D.s j
    by_cases hyo : y ≤ 1
    swap
    · have hempty : cdfBand D j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hyo h.1
      rw [hempty, Measure.restrict_empty, integral_zero_measure]
      exact mul_nonneg (Real.rpow_nonneg hQ _) (zero_le_one.trans hU)
    have hy := bandValue_pos D j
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

theorem independent_creation_products (D : Trial) (hρ : 0 < D.ρ) {Δ B a : ℝ}
    (hΔ : (D.N : ℝ)⁻¹ ≤ Δ) (hB : 0 ≤ B) (ha : 0 < a)
    (hSize : Δ ^ 2 / D.s ≤ a * logSize D.N ^ a)
    (hBand : ∀ j, (∫ z in cdfBand D j, cube D z ∂freeMeasure D) ≤
      B * (1 + Δ / bandValue D.s j)) :
    let C := ((a + a + 2) / Real.log 2 + 2) * (6 * (1 + a)) * logSize D.N ^ (a + 1)
    let f := fun k (z : Level) => cube D z ^ (k / 3 : ℝ)
    (∫ r, f 2 (freeQuantile D (r 0)) * f 1 (freeQuantile D (r 1))
      ∂taylorCreationRankLawV2 D 2) ≤ B * C ^ (3 / 2 : ℝ) ∧
    (∫ r, ∏ i : Fin 3, f 1 (freeQuantile D (r i))
      ∂taylorCreationRankLawV2 D 3) ≤ B * C ^ (3 / 2 : ℝ) := by
  intro C f
  let I (k : ℝ) := ∫ z, f k z ∂freeMeasure D
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ := Marked.freeRanks_finite D
  have hC : 0 ≤ C := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL := (zero_lt_one.trans_le (SKUpper.logSize_ge_one D.N)).le
    dsimp only [C]
    positivity
  have hShape (y : ℝ) (hy : D.s ≤ y) :
      y * (1 + Δ / y) ^ 2 ≤ y + 2 * Δ + a * logSize D.N ^ a := by
    have hy₀ : y ≠ 0 := (D.floorRange.1.trans_le hy).ne'
    calc
      _ = y + 2 * Δ + Δ ^ 2 / y := by field_simp; ring
      _ ≤ _ := by linarith only [hSize, div_le_div_of_nonneg_left (sq_nonneg Δ) D.floorRange.1 hy]
  have h₂ : I 2 ≤ B ^ (2 / 3 : ℝ) * C := by
    refine (creationRoot_integral_le D hρ hB ha ha.le hΔ hSize hShape hBand).trans_eq ?_
    have hL := zero_lt_one.trans_le (SKUpper.logSize_ge_one D.N)
    dsimp only [C]
    rw [Real.rpow_add hL, Real.rpow_one]
    ring
  have hPos (k : ℝ) (z : Level) : 0 ≤ f k z := Real.rpow_nonneg (cube_nonneg D z) _
  have hI₀ (k : ℝ) : 0 ≤ I k := integral_nonneg (hPos k)
  have hc (k : ℝ) (hk : 0 ≤ k) : Continuous (f k) :=
    (cube_continuous D hρ).rpow_const fun _ => Or.inr (div_nonneg hk (by norm_num))
  have hmass : (freeMeasure D).real univ ≤ 1 := by
    rw [Measure.real, freeMeasure, parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith [D.floorRange.1]
  have h₁ : I 1 ≤ B ^ (1 / 3 : ℝ) * C ^ (1 / 2 : ℝ) := by
    have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hi₂ : Integrable (f 2) (freeMeasure D) :=
      (hc 2 (by norm_num)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp (z : Level) : f 2 z ^ (1 / 2 : ℝ) = f 1 z := by
      dsimp only [f]
      rw [← Real.rpow_mul (cube_nonneg D z)]
      norm_num
    calc
      _ ≤ (I 2) ^ (1 / 2 : ℝ) * (freeMeasure D).real univ ^ (1 / 2 : ℝ) := by
        simpa only [hp] using integral_rpow_mean hi₂ (hPos 2) hconj
      _ ≤ (I 2) ^ (1 / 2 : ℝ) :=
        mul_le_of_le_one_right (Real.rpow_nonneg (hI₀ 2) _)
          (Real.rpow_le_one measureReal_nonneg hmass (by norm_num))
      _ ≤ (B ^ (2 / 3 : ℝ) * C) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (hI₀ 2) h₂ (by norm_num)
      _ = _ := by rw [Real.mul_rpow (Real.rpow_nonneg hB _) hC, ← Real.rpow_mul hB]; norm_num
  have hpull (k : ℝ) (hk : 0 ≤ k) :
      (∫ u, f k (freeQuantile D u) ∂freeRanks D.s) = I k := by
    have hm : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
      parisiFreeQuantile_printed_open_map D.profile.val D.s
    have hmeas : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
    rw [← integral_map hmeas.aemeasurable (hc k hk).measurable.aestronglyMeasurable, hm]
  have hbudget : (B ^ (2 / 3 : ℝ) * C) * (B ^ (1 / 3 : ℝ) * C ^ (1 / 2 : ℝ)) =
      B * C ^ (3 / 2 : ℝ) := by
    have hCpow : C * C ^ (1 / 2 : ℝ) = C ^ (3 / 2 : ℝ) := by
      calc
        _ = C ^ (1 : ℝ) * C ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add' hC (by norm_num)]; norm_num
    rw [mul_mul_mul_comm, ← Real.rpow_add' hB (by norm_num), hCpow]
    norm_num
  constructor
  · let g : Fin 2 → ℝ → ℝ := ![fun u => f 2 (freeQuantile D u), fun u => f 1 (freeQuantile D u)]
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => freeRanks D.s) g
    simp only [Fin.prod_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    change (∫ r, f 2 (freeQuantile D (r 0)) * f 1 (freeQuantile D (r 1))
      ∂taylorCreationRankLawV2 D 2) = _ at h
    rw [h, hpull 2 (by norm_num), hpull 1 (by norm_num)]
    exact (mul_le_mul h₂ h₁ (hI₀ 1) (by positivity)).trans_eq hbudget
  · change (∫ r : Fin 3 → ℝ, ∏ i : Fin 3, f 1 (freeQuantile D (r i))
      ∂Measure.pi (fun _ => freeRanks D.s)) ≤ _
    rw [integral_fintype_prod_eq_pow (fun u => f 1 (freeQuantile D u)), Fintype.card_fin, hpull 1 (by norm_num)]
    refine (pow_le_pow_left₀ (hI₀ 1) h₁ _).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (B ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_natCast (C ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hB, ← Real.rpow_mul hC]
    norm_num

theorem extra_child_integral_bound (D : Trial) (z : Level) (S : Set ℝ)
    (hS : S ⊆ {w | freeQuantile D w ≤ z}) {C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hg : ∀ᵐ w ∂(freeRanks D.s).restrict S, |g w| ≤ C) :
    |∫ w in S, g w ∂freeRanks D.s| ≤ C * cdf D z := by
  let μ := freeRanks D.s
  let _ : IsFiniteMeasure μ := Marked.freeRanks_finite D
  let q := freeQuantile D
  have hq : Measurable q := parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : μ.map q = freeMeasure D := parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hmass : μ.real (q ⁻¹' Iic z) = cdf D z - D.s := by
    rw [measureReal_def, ← Measure.map_apply hq measurableSet_Iic, hmap]
    exact parisiFreeMeasure_real_cdf D.profile.val D.s z hs D.profile.property z.property
  have hcost : (μ.restrict S).real univ ≤ cdf D z := by
    rw [measureReal_restrict_apply_univ]
    have hmono : μ.real S ≤ μ.real (q ⁻¹' Iic z) := measureReal_mono hS
    rw [hmass] at hmono
    linarith [D.floorRange.1]
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (by simpa only [Real.norm_eq_abs] using hg)).trans (mul_le_mul_of_nonneg_left hcost hC)

end SKUpper.Route.MarkedHeat.ThirdNative
