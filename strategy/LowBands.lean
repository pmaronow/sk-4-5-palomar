module
public import UpperSharp
public import SKUpper.Assemblies.II.RestrictedWindows
public import SKUpper.Definitions.Local.IV.CutGeometry
public import SKUpper.Geometry.Reserves
public import SKUpper.W.K_5_4a_dfbadf24f21f.Main

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped BigOperators ENNReal

namespace SKSharp
noncomputable section

private theorem lowRestrictedVariance : RestrictedVarianceStatement := by
  have rank := restrictedRank_of_deps quantileBorelAndPushforward_of_deps rankSliceProbability_of_deps
  have ranks := SKUpper.W.K_II_6_ranks_57104d6a85be.main rank
    SKPortable.W.K_rank_window_law_20897b69327e.main
    SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85.main rank
  have hmean := spinMomentsBracketsMeanEvolution_of_base
  have matrix := native.spin.2.1
  have trace := supportTrace_of_deps native.spin
    (SKUpper.W.K_II_4_slope_206324a1540e.main hmean) (SKUpper.W.K_II_4_trace_8eac066918e0.main matrix)
  have weighted := weightedPlantedVarianceContinuumWeightedEnergy_of_deps native.spin trace
    plantedLimitNative scoreUnits_of_native
  have density := SKUpper.W.K_II_6_density_578e58c936d7.main
  have energy := SKUpper.W.K_II_6_energy_d65aaef2c21e.main weighted density weighted density
  have compare := fixedOrderedWindowComparisons_of_orderedWindowIdentity
    (orderedWindowIdentityCompleteV2_of_spinMomentsBrackets native.spin)
  have windows := restrictedWindows_of_deps ranks density energy compare
  exact restrictedVariance_of_deps hmean windows hmean windows

private theorem memBand {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2*bandValue D.s j := by
  constructor
  · rintro ⟨_, hlow, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlow, hhi⟩
    · exact ⟨hlow, by rw [heq]; exact h⟩
  · exact fun h => ⟨h.1.trans (Paper.parisiCDF_le_one ..), h.1, Or.inl h.2⟩

private theorem bandBorel (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  rw [show cdfBand D j =
    {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2*bandValue D.s j} from
    Set.ext fun _ => memBand]
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

private theorem bandDisjoint (D : Trial) : Pairwise (fun i j => Disjoint (cdfBand D i) (cdfBand D j)) := by
  suffices h : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (cdfBand D i) (cdfBand D j) by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun hij => h hij) (fun hji => (h hji).symm)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro q hi hj
  have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.succ_le_of_lt hij)
  have h := mul_le_mul_of_nonneg_right hp D.floorRange.1.le
  rw [pow_succ', mul_assoc] at h
  exact (not_le_of_gt (memBand.mp hi).2) (h.trans (memBand.mp hj).1)

private theorem bandMass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq (bandBorel D j), Measure.restrict_apply (hq (bandBorel D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hBand, hFree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : freeQuantile D w ∈ cdfBand D j := hBand
  exact ⟨hFree.1, by linarith only [(memBand.mp hb).2,D.floorRange.1,hc]⟩

private theorem positiveBand {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < bandValue s j :=
  mul_pos (pow_pos (by norm_num : (0:ℝ) < 2) j) hs

private theorem sumBandInv {s : ℝ} (hs : 0 < s) (J : Finset ℕ) :
    (∑ j ∈ J, (bandValue s j)⁻¹) ≤ 2 / s := by
  classical
  suffices h : ∀ k : ℕ, (∑ j ∈ Finset.range k, (bandValue s j)⁻¹) =
      2 / s - 2 / bandValue s k by
    let k := J.sup id + 1
    calc
      _ ≤ ∑ j ∈ Finset.range k, (bandValue s j)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
          (fun j _ _ => inv_nonneg.mpr (positiveBand hs j).le)
      _ ≤ 2 / s := by rw [h]; exact sub_le_self _ (div_nonneg (by norm_num) (positiveBand hs k).le)
  intro k
  induction k with
  | zero => simp [bandValue]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have he : bandValue s (k+1) = 2*bandValue s k := by
      simp only [bandValue,pow_succ']
      ring
    rw [he]
    field_simp
    ring

private theorem sumBandRoot {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, bandValue s j ≤ u) :
    (∑ j ∈ J, (bandValue s j)^(1/3:ℝ)) ≤
      (2:ℝ)^(1/3:ℝ) / ((2:ℝ)^(1/3:ℝ)-1) * u^(1/3:ℝ) := by
  classical
  let R := (2:ℝ)^(1/3:ℝ)
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hR' : 0 < R-1 := sub_pos.mpr hR
  have hx (k : ℕ) : (bandValue s (k+1))^(1/3:ℝ) = R*(bandValue s k)^(1/3:ℝ) := by
    unfold bandValue
    rw [pow_succ',mul_assoc,Real.mul_rpow (by norm_num) (by positivity)]
  have h (k : ℕ) : (∑ j ∈ Finset.range k, (bandValue s j)^(1/3:ℝ)) ≤
      (bandValue s k)^(1/3:ℝ) / (R-1) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg (positiveBand hs 0).le _) hR'.le
    | succ k ih =>
      rw [Finset.sum_range_succ,hx]
      refine (add_le_add ih (show (bandValue s k)^(1/3:ℝ) ≤ _ from le_rfl)).trans_eq ?_
      field_simp
      ring
  by_cases hEmpty : J.Nonempty
  · obtain ⟨j,hj,hMax⟩ := Finset.exists_max_image J id hEmpty
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hMax k hk)))
      (fun k _ _ => Real.rpow_nonneg (positiveBand hs k).le _)).trans ((h (j+1)).trans ?_)
    rw [hx,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (positiveBand hs j).le (hJ j hj) (by norm_num))
      (div_nonneg (zero_lt_one.trans hR).le hR'.le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty,Finset.sum_empty]
    exact mul_nonneg (div_nonneg (zero_lt_one.trans hR).le hR'.le) (Real.rpow_nonneg hu _)

def lowNearLevels (D : Trial) (u k : ℝ) : Set Level :=
  ⋃ j ∈ (cutBandIndices D.s).filter (fun j => bandValue D.s j ≤ u),
    cdfBand D j ∩ {q | expectedSelfOverlap D q ≤ k * bandValue D.s j}

private theorem nearBorel (D : Trial) (j : ℕ) (k : ℝ) :
    MeasurableSet (cdfBand D j ∩ {q | expectedSelfOverlap D q ≤ k*bandValue D.s j}) :=
  (bandBorel D j).inter (measurableSet_le
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable measurable_const)

private theorem lowNearCore {β k : ℝ} (hβ : 1 < β) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial), D.β = β → MomentTrial D → ∀ u : ℝ, 0 ≤ u →
      integratedVariance D ((freeMeasure D).restrict (lowNearLevels D u k)) ≤
        C * (logSize D.N ^ C / (clockMass D.N D.β D.ρ * D.s) +
          baseDefect D.N D.β D.ρ * u^(1/3:ℝ)) := by
  obtain ⟨B,hB, hVar⟩ := lowRestrictedVariance β (zero_lt_one.trans hβ)
  let R := (2:ℝ)^(1/3:ℝ)
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (by norm_num)
  let C := B+B^2*2+B*k^(2/3:ℝ)*R*(R/(R-1))+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D hTemp hMoment u hu
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hMoment.2.2.1)
  let J := (cutBandIndices D.s).filter (fun j => bandValue D.s j ≤ u)
  let S (j : ℕ) := cdfBand D j ∩ {q | expectedSelfOverlap D q ≤ k*bandValue D.s j}
  let η (j : ℕ) := (freeMeasure D).restrict (S j)
  let := freeMeasure_finite_reserve D
  let (j : ℕ) : IsFiniteMeasure (η j) := by unfold η; infer_instance
  have hL : 1 ≤ logSize D.N :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N]))
  have hLB : 0 < logSize D.N := zero_lt_one.trans_le hL
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hR1 : 0 < R-1 := sub_pos.mpr hR
  obtain ⟨hZero,hBound⟩ := hVar D hTemp hMoment
  have hBand (j : ℕ) : integratedVariance D (η j) ≤
      (B^2*logSize D.N^B/M)*(bandValue D.s j)⁻¹ +
      (B*k^(2/3:ℝ)*R*M^(-(2/3:ℝ)))*(bandValue D.s j)^(1/3:ℝ) := by
    by_cases hZ : η j = 0
    · rw [hZ,hZero]
      have hv := positiveBand D.floorRange.1 j
      positivity
    have hPos : 0 < (η j).real univ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hZ),measure_lt_top _ _⟩
    have hDom : η j ≤ (freeMeasure D).restrict (cdfBand D j) :=
      Measure.restrict_mono inter_subset_left le_rfl
    have hmass : (η j).real univ ≤ 2 * bandValue D.s j := by
      apply le_trans _ (bandMass D j)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hDom univ)
    let : (ae (η j)).NeBot := ae_neBot.mpr hZ
    let f := expectedSelfOverlap D
    let v := bandValue D.s j
    have hv : 0 < v := positiveBand D.floorRange.1 j
    have hLo : ∀ᵐ q ∂η j, 0 ≤ f q := .of_forall fun q =>
      (QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q).1
    have hHi : ∀ᵐ q ∂η j, f q ≤ k*v :=
      (ae_restrict_mem (nearBorel D j k)).mono fun _ h => h.2
    have hLow := isBoundedUnder_of_eventually_ge hLo
    have hHigh := isBoundedUnder_of_eventually_le hHi
    have hDiam : restrictedMeanDiameter D (η j) ≤ k*v := by
      have h₁ := essSup_le_of_ae_le _ hHi hLow.isCoboundedUnder_le
      have h₂ := le_essInf_of_ae_le _ hLo hHigh.isCoboundedUnder_ge
      unfold restrictedMeanDiameter
      linarith
    obtain ⟨q,hq1,hq2⟩ := ((ae_essInf_le hLow).and (ae_le_essSup hHigh)).exists
    have hDiam0 : 0 ≤ restrictedMeanDiameter D (η j) := sub_nonneg.mpr (hq1.trans hq2)
    obtain ⟨hNoise,hEstimate⟩ := hBound j (η j) hDom hPos
    have hMomentPower : (restrictedMeanDiameter D (η j) / (M*v))^(2/3:ℝ) ≤
        (k / M)^(2/3:ℝ) := by
      apply Real.rpow_le_rpow (div_nonneg hDiam0 (by positivity)) _ (by norm_num)
      exact (div_le_div_of_nonneg_right hDiam (by positivity)).trans_eq (by field_simp)
    have hmassPower := Real.rpow_le_rpow hPos.le hmass (show 0 ≤ (1/3:ℝ) by norm_num)
    refine hEstimate.trans ((mul_le_mul_of_nonneg_left (add_le_add hNoise
      (mul_le_mul hMomentPower hmassPower (Real.rpow_nonneg hPos.le _) (Real.rpow_nonneg (by positivity) _)))
      hB.le).trans_eq ?_)
    change B * (B*logSize D.N^B/(M*v) + (k/M)^(2/3:ℝ)*(2*v)^(1/3:ℝ)) = _
    rw [Real.div_rpow hk hM.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hv.le,
      Real.rpow_neg hM.le]
    dsimp only [R]
    ring
  have hInt := (physicalTraceDecompositionV3 D hMoment.2.2.1).varianceIntegrable
  have hAdd : integratedVariance D ((freeMeasure D).restrict (lowNearLevels D u k)) =
      ∑ j ∈ J, integratedVariance D (η j) := by
    exact integral_biUnion_finset J (fun j _ => nearBorel D j k)
      (fun i _ j _ h => (bandDisjoint D h).mono inter_subset_left inter_subset_left)
      (fun _ _ => hInt.integrableOn)
  have hSum := Finset.sum_le_sum (s := J) (fun j _ => hBand j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hInv := mul_le_mul_of_nonneg_left (sumBandInv D.floorRange.1 J)
    (show 0 ≤ B^2*logSize D.N^B/M by positivity)
  have hRoot := mul_le_mul_of_nonneg_left (sumBandRoot D.floorRange.1 hu J
    (fun j hj => (Finset.mem_filter.mp hj).2))
    (show 0 ≤ B*k^(2/3:ℝ)*R*M^(-(2/3:ℝ)) by positivity)
  have hC1 : 2*B^2 ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ B*k^(2/3:ℝ)*R*(R/(R-1)) by positivity]
  have hC2 : B*k^(2/3:ℝ)*R*(R/(R-1)) ≤ C := by dsimp only [C]; linarith [sq_nonneg B]
  have hBC : B ≤ C := by
    dsimp only [C]
    linarith [sq_nonneg B,show 0 ≤ B*k^(2/3:ℝ)*R*(R/(R-1)) by positivity]
  rw [hAdd]
  refine hSum.trans ((add_le_add hInv hRoot).trans ?_)
  have hLog := Real.rpow_le_rpow_of_exponent_le hL hBC
  have hNoise := mul_le_mul_of_nonneg_right
    (mul_le_mul hC1 hLog (Real.rpow_nonneg (zero_le_one.trans hL) _) hC.le)
    (inv_nonneg.mpr (mul_pos hM D.floorRange.1).le)
  have hSpatial := mul_le_mul_of_nonneg_right hC2
    (show 0 ≤ M^(-(2/3:ℝ))*u^(1/3:ℝ) by positivity)
  unfold baseDefect
  change _ ≤ C * (logSize D.N^C/(M*D.s)+M^(-(2/3:ℝ))*u^(1/3:ℝ))
  have hEq := add_le_add hNoise hSpatial
  convert hEq using 1 <;> (try dsimp only [R]) <;> ring

private theorem lowBandNoisePower {n : ℕ} {β ρ : ℝ} (hn : 0 < n) (hβ : 1 < β)
    (hρ : hardStart n ≤ ρ) (hA : ρ / hardStart n ≤ n) :
    ρ * ((n:ℝ)^(1/1000:ℝ) / (clockMass n β ρ * scheduledFloor n β)) ≤
      pressureBudget n * (ρ / hardStart n)^(-(1/5000:ℝ)) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb0 := zero_lt_one.trans hβ
  have ht0 := (pow_pos (radius_pos hn) 2).trans_le hρ
  have ha0 := div_pos ht0 (pow_pos (radius_pos hn) 2)
  have hs : 0 < scheduledTilt n := Real.rpow_pos_of_pos hn0 _
  have ht : (n:ℝ) * scheduledTilt n = (n:ℝ)^(21/25:ℝ) := by
    unfold scheduledTilt
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn0]
    norm_num
  calc
    _ = ((n:ℝ)^(1/1000:ℝ) / ((n:ℝ) * scheduledTilt n)) / β := by
      unfold clockMass fieldSpeed scheduledFloor
      field_simp
    _ ≤ (n:ℝ)^(1/1000:ℝ) / ((n:ℝ) * scheduledTilt n) := div_le_self (by positivity) hβ.le
    _ = (n:ℝ)^(-(839/1000:ℝ)) := by rw [ht, ← Real.rpow_sub hn0]; norm_num
    _ ≤ (n:ℝ)^(-(4/5:ℝ) + -(1/5000:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add hn0, ← radius_four]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha0 hA (by norm_num)) (by positivity)

private theorem lowBandSpatialPower {n : ℕ} {β ρ : ℝ} (hn : 0 < n) (hβ : 1 < β)
    (hρ : hardStart n ≤ ρ) :
    ρ * (baseDefect n β ρ * (rankCut (ρ/hardStart n))^(1/3:ℝ)) ≤
      2 * (pressureBudget n * (ρ / hardStart n)^(-(1/5000:ℝ))) := by
  let A := ρ / hardStart n
  have ha : 0 < hardStart n := pow_pos (radius_pos hn) 2
  have ht0 := ha.trans_le hρ
  have hA : 1 ≤ A := (one_le_div ha).mpr hρ
  have hA0 := zero_lt_one.trans_le hA
  have hBase : baseDefect n β ρ ≤ baseDefect n β (ρ/2) := by
    unfold baseDefect clockMass fieldSpeed
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hCut : 0 ≤ (rankCut A)^(1/3:ℝ) :=
    Real.rpow_nonneg (Real.rpow_nonneg hA0.le _) _
  have hPrice := mul_le_mul_of_nonneg_right (hBase.trans (halfBaseDefect hn hβ hρ)) hCut
  refine (mul_le_mul_of_nonneg_left hPrice ht0.le).trans ?_
  have hTime : ρ = hardStart n * A := (mul_div_cancel₀ _ ha.ne').symm
  have hScale : (A * A^(-(2/3:ℝ))) * (rankCut A)^(1/3:ℝ) ≤ A^(-(1/5000:ℝ)) := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one A]
    unfold rankCut
    rw [← Real.rpow_add hA0,← Real.rpow_mul hA0.le,← Real.rpow_add hA0]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  calc
    ρ * ((2 * (hardStart n * A^(-(2/3:ℝ)))) * (rankCut A)^(1/3:ℝ)) =
        (2 * pressureBudget n) * ((A * A^(-(2/3:ℝ))) * (rankCut A)^(1/3:ℝ)) := by
          rw [hTime]
          unfold pressureBudget hardStart
          ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hScale (by unfold pressureBudget; positivity)).trans_eq (by ring)

theorem lowNearVariance {β k : ℝ} (hβ : 1 < β) (hk : 0 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ →
      ∀ O : Trial, AtTimeSumNode n β ρ O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        let D := atProfile O μ
        ρ * integratedVariance D
          ((freeMeasure D).restrict (lowNearLevels D (rankCut (ρ/hardStart n)) k)) ≤
          K * (pressureBudget n * (ρ/hardStart n)^(-(1/5000:ℝ))) := by
  obtain ⟨C,hC,hBound⟩ := lowNearCore hβ hk
  refine ⟨3*C,by positivity,?_⟩
  have hClip := eventuallyClip (show 0 < (1:ℝ) by norm_num) hC.le
  filter_upwards [hClip,eventually_ge_atTop (2:ℕ)] with n hLog hn
  intro ρ hρ O hO μ hp
  let D := atProfile O μ
  obtain ⟨hnO,hβO,hρO,hsO⟩ := hO
  have hnD : D.N = n := hnO
  have hβD : D.β = β := hβO
  have hρD : D.ρ = ρ := hρO
  have hsD : D.s = scheduledFloor n β := hsO
  have hnpos : 0 < n := by omega
  have hρ0 : 0 < ρ := (pow_pos (radius_pos hnpos) 2).trans_le hρ
  have hMoment : MomentTrial D :=
    ⟨by simpa only [hnD] using hn,hβD.symm ▸ hβ,hp.1,(native.slope.1 D (trialCenter O) hp).2⟩
  have hStart : hardStart O.N ≤ O.ρ := by rwa [hnO,hρO]
  have hA := (centerScales O hStart).2.1
  rw [hnO,hρO] at hA
  let u := rankCut (ρ/hardStart n)
  have hu : 0 ≤ u :=
    Real.rpow_nonneg (div_nonneg hρ0.le (pow_pos (radius_pos hnpos) 2).le) _
  have h := hBound D hβD hMoment u hu
  rw [hnD,hβD,hρD,hsD] at h
  have hDen : 0 ≤ clockMass n β ρ * scheduledFloor n β := by
    have hβ0 := zero_lt_one.trans hβ
    unfold clockMass fieldSpeed scheduledFloor scheduledTilt
    positivity
  rw [one_mul] at hLog
  have hNoise := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLog hDen) hρ0.le).trans
    (lowBandNoisePower hnpos hβ hρ hA)
  have hSpatial := lowBandSpatialPower hnpos hβ hρ
  have hFull := mul_le_mul_of_nonneg_left h hρ0.le
  change ρ * integratedVariance D ((freeMeasure D).restrict (lowNearLevels D u k)) ≤ _
  linarith only [hFull,mul_le_mul_of_nonneg_left hNoise hC.le,mul_le_mul_of_nonneg_left hSpatial hC.le]

theorem mean_le_three_varianceMap (D : Trial) (hn : 2 ≤ D.N)
    (ht : D.ρ ≤ 1/2) {q : Level} (hq : q ∈ freeSupport D) :
    expectedSelfOverlap D q ≤ 3 * (varianceMap D q : ℝ) := by
  classical
  let x : ℝ := q
  have hAnchor : x ∈ clockAnchors D := Or.inl ⟨q,hq,rfl⟩
  have hq0 : 0 ≤ x := q.property.1
  have hq1 : x ≤ 1 := q.property.2
  have hG : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  have hE : expectedSelfOverlap D q ≤ extendedMean D q ∧ extendedMean D q ≤ 1 := by
    unfold extendedMean
    change _ ≤ (if x ∈ clockAnchors D then anchorMean D x else _) ∧
      (if x ∈ clockAnchors D then anchorMean D x else _) ≤ _
    simp only [hAnchor,ite_true]
    unfold anchorMean
    by_cases hx1 : x = 1
    · simpa only [hx1,ite_true] using And.intro hG.2 le_rfl
    by_cases hx0 : x = 0
    · have hqzero : q = 0 := Subtype.ext hx0
      have hgzero : expectedSelfOverlap D q = 0 := by
        rw [hqzero]
        exact QuantitativeFollowup.vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      simp [hx0,hgzero]
    simp only [hx1,ite_false,hx0]
    have hCast : projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1) x = q := by
      exact projIcc_of_mem zero_le_one q.property
    rw [hCast]
    exact ⟨le_rfl,hG.2⟩
  have hN1 : (2:ℝ) ≤ D.N := by exact_mod_cast hn
  have hN0 : 0 < (D.N:ℝ) := by linarith
  have hRoot : (1/2:ℝ) ≤ ((D.N:ℝ)-1)/(D.N:ℝ) := by
    apply (le_div_iff₀ hN0).2
    linarith
  have hF : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hI : 0 < incidentVariance D := by
    unfold incidentVariance oldTime
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos D.positiveBeta) (by linarith)) (by linarith)) hN0
  have hS : 0 < scalarSpeed D := add_pos_of_nonneg_of_pos hF hI
  have hFS : fieldSpeed D.β D.ρ ≤ 2*incidentVariance D := by
    unfold fieldSpeed incidentVariance oldTime
    have htime : D.ρ ≤ 2*((1-D.ρ)*(((D.N:ℝ)-1)/(D.N:ℝ))) := by
      nlinarith only [mul_le_mul_of_nonneg_left hRoot (show 0 ≤ 1-D.ρ by linarith),ht]
    have h := mul_le_mul_of_nonneg_left htime (sq_nonneg D.β)
    simpa only [mul_div_assoc,mul_left_comm,mul_assoc] using h
  have hClip : (fieldSpeed D.β D.ρ * x + incidentVariance D * extendedMean D q)/scalarSpeed D ∈
      Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (add_nonneg (mul_nonneg hF hq0)
        (mul_nonneg hI.le (hG.1.trans hE.1))) hS.le
    · apply (div_le_one hS).2
      unfold scalarSpeed
      exact add_le_add (mul_le_of_le_one_right hF hq1) (mul_le_of_le_one_right hI.le hE.2)
  change expectedSelfOverlap D q ≤
    3 * (projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1)
      ((fieldSpeed D.β D.ρ*x + incidentVariance D * extendedMean D q)/scalarSpeed D):ℝ)
  rw [projIcc_of_mem zero_le_one hClip]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hS).2
  unfold scalarSpeed
  nlinarith only [mul_le_mul_of_nonneg_right hFS hG.1,mul_le_mul_of_nonneg_left hE.1 hI.le,
    mul_nonneg hF hq0]

theorem hardNear_subset_lowNear (D : Trial) (hn : 2 ≤ D.N) (ht : D.ρ ≤ 1/2)
    {u k : ℝ} {j : ℕ} (hv : bandValue D.s j ≤ u) :
    hardNear D j k ∩ freeSupport D ⊆ lowNearLevels D u (3*k) := by
  intro q hq
  have h : bandValue D.s j ≤ 1 := hq.1.1.1
  have hj : j ∈ cutBandIndices D.s := by
    have hs := D.floorRange.1
    have hLog : 0 ≤ Real.logb 2 D.s⁻¹ :=
      Real.logb_nonneg (by norm_num) ((one_le_inv₀ hs).2 (D.floorRange.2.trans (by norm_num)))
    rw [cutBandIndices,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hLog]
    refine (Real.le_logb_iff_rpow_le (by norm_num) (inv_pos.mpr hs)).2 ?_
    rw [Real.rpow_natCast,le_inv_comm₀ (by positivity : 0 < (2:ℝ)^j) hs]
    calc
      D.s ≤ 1 / (2:ℝ)^j :=
        (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).2 (by simpa only [bandValue,mul_comm] using h)
      _ = _ := one_div _
  refine mem_biUnion (Finset.mem_filter.mpr ⟨hj,hv⟩) ⟨hq.1.1,?_⟩
  exact (mean_le_three_varianceMap D hn ht hq.2).trans
    ((mul_le_mul_of_nonneg_left hq.1.2 (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

theorem lowNearLevels_measurable (D : Trial) (u k : ℝ) :
    MeasurableSet (lowNearLevels D u k) := by
  classical
  unfold lowNearLevels
  exact Finset.measurableSet_biUnion _ (fun j _ => nearBorel D j k)

def LargeRelativeMiddleVarianceOnComplement (β α k : ℝ) : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ρ : ℝ, hardStart n ≤ ρ → ρ < scheduledTilt n → L < ρ/hardStart n →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      ρ * integratedVariance D ((freeMeasure D).restrict
          (lowNearLevels D (rankCut A) k)ᶜ) ≤
        C * pressureBudget n * (A^(-(1/5000:ℝ)) +
          (endpointWidth n)^(1/200:ℝ) * (defectRatio D)^α)

theorem largeRelative_of_lowNearComplement {β α k : ℝ} (hβ : 1 < β) (hk : 0 ≤ k)
    (h : LargeRelativeMiddleVarianceOnComplement β α k) : LargeRelativeMiddleVariance β α := by
  obtain ⟨L,C,hL,hC,hRest⟩ := h
  obtain ⟨K,hK,hLow⟩ := lowNearVariance hβ hk
  refine ⟨L,C+K,hL,by positivity,?_⟩
  filter_upwards [hRest,hLow] with n hRest hLow
  intro ρ hρ htilt hLρ O hO hOrd μ hp
  let D := atProfile O μ
  let A := ρ / hardStart n
  let S := lowNearLevels D (rankCut A) k
  have hRest := hRest ρ hρ htilt hLρ O hO hOrd μ hp
  have hLow := hLow ρ hρ O hO μ hp
  have hPos : 0 ≤ K * pressureBudget n *
      ((endpointWidth n)^(1/200:ℝ) * (defectRatio D)^α) := by
    have hd := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
      D.s D.β (oldTime D) (oldTimeBound D)
    unfold defectRatio pressureBudget endpointWidth
    have ht : 0 ≤ D.ρ := D.timeRange.1
    positivity
  have hI := (physicalTraceDecompositionV3 D hp.1).varianceIntegrable
  have hs : integratedVariance D ((freeMeasure D).restrict S) +
      integratedVariance D ((freeMeasure D).restrict Sᶜ) = integratedVariance D (freeMeasure D) :=
    integral_add_compl (lowNearLevels_measurable D _ k) hI
  linarith only [hRest,hLow,hPos,congrArg (fun x => ρ*x) hs]

end
end SKSharp
