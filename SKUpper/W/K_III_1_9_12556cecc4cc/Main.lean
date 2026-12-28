module
public import SKUpper.Statements.III.CompensatedSourceParts
import QuantitativeFollowup.FollowupVariationalSourceFacts
import QuantitativeFollowup.GaussianShiftFiniteMesh
import QuantitativePaper.VectorMeanProductMovingTime
import FourPapersCommon.BrownianClockRescaling
import FourPapersCommon.WienerExponential

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContDiff

namespace SKUpper

set_option maxHeartbeats 400000

private def retainedGrid (fixed : Set Level) (hf : fixed.Finite) (n : ℕ) : Finset Level :=
  insert 0 (insert 1 (hf.toFinset ∪ Finset.univ.image (Paper.parisiGridPoint n)))

private def roundUp (grid : Finset Level) (hOne : 1 ∈ grid) (q : Level) : Level :=
  ((grid.filter fun p => q ≤ p).min' ⟨1, Finset.mem_filter.mpr ⟨hOne, q.property.2⟩⟩)

private theorem roundUp_mem (grid : Finset Level) (hOne : 1 ∈ grid) (q : Level) :
    roundUp grid hOne q ∈ grid ∧ q ≤ roundUp grid hOne q :=
  Finset.mem_filter.mp (Finset.min'_mem _ _)

private theorem roundUp_le (grid : Finset Level) (hOne : 1 ∈ grid) {q p : Level}
    (hp : p ∈ grid) (hqp : q ≤ p) : roundUp grid hOne q ≤ p :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hp, hqp⟩)

private def upperMesh (fixed : Set Level) (hf : fixed.Finite) : RetainedMesh fixed := by
  let G := retainedGrid fixed hf
  have hOne (n : ℕ) : 1 ∈ G n := by simp [G, retainedGrid]
  have hMono (n : ℕ) : Monotone (roundUp (G n) (hOne n)) := by
    intro a b hab
    exact roundUp_le _ _ (roundUp_mem _ _ b).1 (hab.trans (roundUp_mem _ _ b).2)
  have hRetain (n : ℕ) {q : Level} (hq : q ∈ G n) : roundUp (G n) (hOne n) q = q :=
    le_antisymm (roundUp_le _ _ hq le_rfl) (roundUp_mem _ _ q).2
  refine {
    round := fun n => roundUp (G n) (hOne n)
    measurable := fun n => (hMono n).measurable
    monotone := hMono
    finite := fun n => (G n).finite_toSet.subset ?_
    zero := fun n => hRetain n (by simp [G, retainedGrid])
    one := fun n => hRetain n (hOne n)
    retain := fun n q hq => hRetain n (by simp [G, retainedGrid, hq])
    uniform := ?_ }
  · rintro _ ⟨q, rfl⟩
    exact (roundUp_mem _ _ q).1
  · intro ε hε
    have hstep : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hstep.eventually_lt_const hε] with n hn q
    have hGrid : Paper.parisiGridRound n q ∈ G n := by
      unfold G retainedGrid
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨Paper.parisiGridIndex n q, Finset.mem_univ _, rfl⟩)))
    have hq : (roundUp (G n) (hOne n) q : ℝ) ≤ (Paper.parisiGridRound n q : ℝ) :=
      roundUp_le (G n) (hOne n) hGrid (Paper.le_parisiGridRound n q)
    have hUpper : (q : ℝ) ≤ (roundUp (G n) (hOne n) q : ℝ) :=
      (roundUp_mem (G n) (hOne n) q).2
    rw [abs_of_nonneg (sub_nonneg.mpr hUpper)]
    exact (sub_le_sub_right hq (q : ℝ)).trans
      ((Paper.parisiGridRound_sub_lt_mesh n q).trans hn).le

private theorem upperMesh_ge (fixed : Set Level) (hf : fixed.Finite) (n : ℕ) (q : Level) :
    q ≤ (upperMesh fixed hf).round n q :=
  (roundUp_mem _ (by simp [retainedGrid]) q).2

private def reflectLevel (q : Level) : Level :=
  ⟨1 - (q : ℝ), ⟨sub_nonneg.mpr q.property.2, sub_le_self _ q.property.1⟩⟩

private theorem reflectLevel_antitone : Antitone reflectLevel :=
  fun _ _ h => sub_le_sub_left (show (_ : ℝ) ≤ (_ : ℝ) from h) (1 : ℝ)

private theorem reflectLevel_involutive : Function.Involutive reflectLevel := by
  intro q
  apply Subtype.ext
  change 1 - (1 - (q : ℝ)) = q
  ring

private theorem reflectLevel_zero : reflectLevel 0 = 1 := by
  apply Subtype.ext
  norm_num [reflectLevel]

private theorem reflectLevel_one : reflectLevel 1 = 0 := by
  rw [← reflectLevel_zero, reflectLevel_involutive]

private theorem retainedMeshExistence : RetainedMeshExistenceStatement := by
  intro fixed hf
  let M := upperMesh (reflectLevel '' fixed) (hf.image reflectLevel)
  have hMono (n : ℕ) : Monotone (fun q => reflectLevel (M.round n (reflectLevel q))) :=
    fun _ _ h => reflectLevel_antitone (M.monotone n (reflectLevel_antitone h))
  refine ⟨⟨{
    round := fun n q => reflectLevel (M.round n (reflectLevel q))
    measurable := fun n => (hMono n).measurable
    monotone := hMono
    finite := fun n => ((M.finite n).image reflectLevel).subset ?_
    zero := fun n => by rw [reflectLevel_zero, M.one, reflectLevel_one]
    one := fun n => by rw [reflectLevel_one, M.zero, reflectLevel_zero]
    retain := fun n q hq => by
      rw [M.retain n _ (mem_image_of_mem _ hq), reflectLevel_involutive]
    uniform := ?_ }, ?_⟩, ⟨upperMesh fixed hf, ?_⟩⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨M.round n (reflectLevel q), mem_range_self _, rfl⟩
  · intro ε hε
    filter_upwards [M.uniform ε hε] with n hn q
    have he := hn (reflectLevel q)
    change |1 - (M.round n (reflectLevel q) : ℝ) - (q : ℝ)| ≤ ε
    change |(M.round n (reflectLevel q) : ℝ) - (1 - (q : ℝ))| ≤ ε at he
    rwa [show 1 - (M.round n (reflectLevel q) : ℝ) - (q : ℝ) =
      -((M.round n (reflectLevel q) : ℝ) - (1 - (q : ℝ))) by ring, abs_neg]
  · intro n q
    have h := reflectLevel_antitone
      (upperMesh_ge (reflectLevel '' fixed) (hf.image reflectLevel) n (reflectLevel q))
    rw [show reflectLevel (reflectLevel q) = q from reflectLevel_involutive q] at h
    exact h
  · intro n q
    exact upperMesh_ge _ _ n q

private theorem eventually_round_lt {fixed : Set Level} (M : RetainedMesh fixed)
    {a b : Level} (hab : a < b) : ∀ᶠ n in atTop, M.round n a < M.round n b := by
  change (a : ℝ) < (b : ℝ) at hab
  filter_upwards [M.uniform ((b - a : ℝ) / 3) (by linarith)] with n hn
  have ha := (abs_le.mp (hn a)).2
  have hb := (abs_le.mp (hn b)).1
  change (M.round n a : ℝ) < (M.round n b : ℝ)
  linarith

private theorem freeQuantile_map (D : Trial) :
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D := by
  rw [freeRanks, restrict_Ioo_eq_restrict_Ioc]
  exact QuantitativeFollowup.parisiFreeQuantile_map _ _

private theorem retainedGridRankFiber : RetainedGridRankFiberStatement := by
  intro D fixed M z
  have : IsFiniteMeasure (freeRanks D.s) := by
    unfold freeRanks
    infer_instance
  have hm : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hmn (n : ℕ) : Measurable (fun w => M.round n (freeQuantile D w)) :=
    (M.measurable n).comp hm
  have heq : Tendsto (fun n => freeRanks D.s
      {w | M.round n (freeQuantile D w) = M.round n z}) atTop
      (𝓝 (freeRanks D.s {w | freeQuantile D w = z})) := by
    apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
    · intro n
      exact measurableSet_eq_fun (hmn n) measurable_const
    · intro w
      rcases lt_trichotomy (freeQuantile D w) z with h | h | h
      · filter_upwards [eventually_round_lt M h] with n hn
        simp [hn.ne, h.ne]
      · exact Eventually.of_forall (fun n => by simp [h])
      · filter_upwards [eventually_round_lt M h] with n hn
        simp [hn.ne', h.ne']
  have hle : Tendsto (fun n => freeRanks D.s
      {w | M.round n (freeQuantile D w) ≤ M.round n z}) atTop
      (𝓝 (freeRanks D.s {w | freeQuantile D w ≤ z})) := by
    apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
    · intro n
      exact measurableSet_le (hmn n) measurable_const
    · intro w
      by_cases h : freeQuantile D w ≤ z
      · exact Eventually.of_forall (fun n => by simp [h, M.monotone n h])
      · filter_upwards [eventually_round_lt M (lt_of_not_ge h)] with n hn
        simp [h, hn.not_ge]
  have ha : freeRanks D.s {w | freeQuantile D w = z} = freeMeasure D {z} := by
    rw [← freeQuantile_map D, Measure.map_apply hm (measurableSet_singleton z)]
    rfl
  have hc : D.s + (freeRanks D.s).real {w | freeQuantile D w ≤ z} = cdf D z := by
    have hcdf := QuantitativeFollowup.parisiFreeMeasure_cdf D.profile.val D.s (z : ℝ)
      ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ D.profile.property z.property
    change freeMeasure D (Iic z) = ENNReal.ofReal (cdf D z - D.s) at hcdf
    have hp : D.s ≤ cdf D z :=
      QuantitativePaper.scalarFloor_cdf_lower D.profile.property z.property.1
    change D.s + ((freeRanks D.s) (freeQuantile D ⁻¹' Iic z)).toReal = cdf D z
    rw [← Measure.map_apply hm (measurableSet_Iic (a := z)),
      freeQuantile_map D, hcdf, ENNReal.toReal_ofReal (sub_nonneg.mpr hp)]
    ring
  refine ⟨?_, ?_⟩
  · have ht := (ENNReal.continuousAt_toReal (measure_ne_top (freeRanks D.s) _)).tendsto.comp heq
    rw [ha] at ht
    exact ht
  · rw [← hc]
    exact ((ENNReal.continuousAt_toReal (measure_ne_top (freeRanks D.s) _)).tendsto.comp
      hle).const_add D.s

private theorem freeRanks_finite (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  unfold freeRanks
  infer_instance

private theorem quantile_mono (μ : Paper.ParisiMeasure) (s : ℝ) :
    Monotone (parisiFreeQuantile μ s) :=
  fun _ _ h => parisiQuantile_monotone μ (add_le_add_right h s)

private theorem freeQuantile_mono (D : Trial) : Monotone (freeQuantile D) :=
  quantile_mono D.profile.val D.s

private theorem rankMap_ae_eq {s : ℝ} {f g : ℝ → Level} (hf : Measurable f) (hg : Measurable g)
    (hfm : MonotoneOn f (Ioo 0 (1-s))) (hgm : MonotoneOn g (Ioo 0 (1-s)))
    (hmap : (freeRanks s).map f = (freeRanks s).map g) : f =ᵐ[freeRanks s] g := by
  have : IsFiniteMeasure (freeRanks s) := freeRanks_finite s
  have hin : ∀ᵐ w ∂freeRanks s, w ∈ Ioo 0 (1-s) := ae_restrict_mem measurableSet_Ioo
  have hcuts (r : ℚ) : ∀ᵐ w ∂freeRanks s, (f w : ℝ) ≤ (r : ℝ) ↔ (g w : ℝ) ≤ (r : ℝ) := by
    let S := {z : Level | (z : ℝ) ≤ (r : ℝ)}
    let A := f ⁻¹' S
    let B := g ⁻¹' S
    have hS : MeasurableSet S := measurable_subtype_coe measurableSet_Iic
    have he : freeRanks s A = freeRanks s B := by
      rw [← Measure.map_apply hf hS, ← Measure.map_apply hg hS, hmap]
    have hAB : (A ∩ Ioo 0 (1-s)) ⊆ B ∨ (B ∩ Ioo 0 (1-s)) ⊆ A := by
      by_cases h : (A ∩ Ioo 0 (1-s)) ⊆ B
      · exact Or.inl h
      · right
        obtain ⟨w, hw, hwB⟩ := not_subset.mp h
        intro v hv
        have hvw : v ≤ w := by
          by_contra! hh
          have hm : (g w : ℝ) ≤ (g v : ℝ) := hgm hw.2 hv.2 hh.le
          exact hwB (hm.trans (show (g v : ℝ) ≤ (r : ℝ) from hv.1))
        have hm : (f v : ℝ) ≤ (f w : ℝ) := hfm hv.2 hw.2 hvw
        exact hm.trans (show (f w : ℝ) ≤ (r : ℝ) from hw.1)
    have heq : A =ᵐ[freeRanks s] B := by
      rcases hAB with h | h
      · apply ae_eq_of_ae_subset_of_measure_ge _ he.ge (hf hS).nullMeasurableSet
          (measure_ne_top _ _)
        filter_upwards [hin] with w hw ha
        exact h ⟨ha, hw⟩
      · symm
        apply ae_eq_of_ae_subset_of_measure_ge _ he.le (hg hS).nullMeasurableSet
          (measure_ne_top _ _)
        filter_upwards [hin] with w hw hb
        exact h ⟨hb, hw⟩
    exact heq.mono (fun _ h => iff_of_eq h)
  filter_upwards [ae_all_iff.mpr hcuts] with w hw
  apply Subtype.ext
  rcases lt_trichotomy (f w : ℝ) (g w : ℝ) with h | h | h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
    exact ((hw r).mp hr.le).not_gt hr' |>.elim
  · exact h
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
    exact ((hw r).mpr hr.le).not_gt hr' |>.elim

private theorem trial_floor_closed (D : Trial) : D.s ∈ Icc (0 : ℝ) 1 :=
  ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩

private theorem rankMap_mass (s : ℝ) {q : ℝ → Level} (hq : Measurable q) :
    (freeRanks s).map q univ = ENNReal.ofReal (1-s) := by
  rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ, freeRanks,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

private def profileFromRanks (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (q : ℝ → Level) (hq : Measurable q) : Profile s :=
  ⟨profileOfFreeMeasure s ((freeRanks s).map q) hs (rankMap_mass s hq),
    profileOfFreeMeasure_mem_floor s _ hs (rankMap_mass s hq)⟩

private theorem profileFromRanks_quantile (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    {q : ℝ → Level} (hq : Measurable q) (hmono : MonotoneOn q (Ioo 0 (1-s))) :
    parisiFreeQuantile (profileFromRanks s hs q hq).val s =ᵐ[freeRanks s] q := by
  let μ := (profileFromRanks s hs q hq).val
  apply rankMap_ae_eq (parisiFreeQuantile_measurable μ s) hq ((quantile_mono μ s).monotoneOn _) hmono
  rw [freeRanks, restrict_Ioo_eq_restrict_Ioc, parisiFreeQuantile_map,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact profileOfFreeMeasure_free s _ hs (rankMap_mass s hq)

private theorem integral_fromRanks {μ : Paper.ParisiMeasure} {s : ℝ}
    {q : ℝ → Level} (hq : Measurable q)
    (hμ : (μ : Measure Level) = ENNReal.ofReal s • Measure.dirac (0 : Level) + (freeRanks s).map q)
    (hs : 0 ≤ s) {f : Level → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂(μ : Measure Level)) = s * f 0 + ∫ w, f (q w) ∂freeRanks s := by
  have : IsFiniteMeasure (freeRanks s) := freeRanks_finite s
  have : IsFiniteMeasure ((freeRanks s).map q) := Measure.isFiniteMeasure_map _ _
  rw [hμ, integral_add_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hs, smul_eq_mul, integral_map hq.aemeasurable hf.measurable.aestronglyMeasurable]
  · exact (integrable_dirac (by simp) : Integrable f (Measure.dirac 0)).smul_measure ENNReal.ofReal_ne_top
  · exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem trial_profile_fromRanks (D : Trial) :
    (D.profile.val : Measure Level) =
      ENNReal.ofReal D.s • Measure.dirac (0 : Level) + (freeRanks D.s).map (freeQuantile D) := by
  rw [freeQuantile_map D]
  exact (root_add_parisiFreeMeasure _ _ (trial_floor_closed D) D.profile.property).symm

private theorem tendsto_profileFromRanks (D : Trial) {Q : ℕ → ℝ → Level}
    (hQ : ∀ n, Measurable (Q n))
    (hlim : ∀ w, Tendsto (fun n => Q n w) atTop (𝓝 (freeQuantile D w))) :
    Tendsto (fun n => (profileFromRanks D.s (trial_floor_closed D) (Q n) (hQ n)).val)
      atTop (𝓝 D.profile.val) := by
  have : IsFiniteMeasure (freeRanks D.s) := freeRanks_finite _
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hleft (n : ℕ) :
      (∫ z, f z ∂((profileFromRanks D.s (trial_floor_closed D) (Q n) (hQ n)).val : Measure Level)) =
        D.s * f 0 + ∫ w, f (Q n w) ∂freeRanks D.s :=
    integral_fromRanks (hQ n) rfl D.floorRange.1.le f.continuous
  simp_rw [hleft, integral_fromRanks (parisiFreeQuantile_measurable _ _) (trial_profile_fromRanks D)
    D.floorRange.1.le f.continuous]
  apply Tendsto.const_add
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (.of_forall fun n => (f.continuous.measurable.comp (hQ n)).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun w => f.norm_coe_le_norm (Q n w))
    (integrable_const _) (.of_forall fun w => (f.continuous.tendsto _).comp (hlim w))

private theorem tendsto_meanOverlap_profile (D : Trial) {ν : ℕ → Paper.ParisiMeasure}
    (ht : oldTime D < 1) (hν : Tendsto ν atTop (𝓝 D.profile.val)) (q : Level) :
    Tendsto (fun n => vectorMeanOverlap (n := D.N) (ν n) D.β (oldTime D) D.s ht.le q)
      atTop (𝓝 (vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s ht.le q)) := by
  unfold vectorMeanOverlap
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  simpa only [vectorBaseMeanProduct, pow_two] using
    (tendsto_integral_vectorBaseMeanProduct_of_weak_and_time D.β (oldTime D) D.s ht hν
      (tendsto_const_nhds (x := q)) i i)

private theorem integrable_rankBounded {s : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (b : ℝ) (hb : ∀ w, |f w| ≤ b) :
    Integrable f (freeRanks s) := by
  have : IsFiniteMeasure (freeRanks s) := freeRanks_finite s
  exact (integrable_const b).mono' hf.aestronglyMeasurable
    (.of_forall fun w => by simpa only [Real.norm_eq_abs] using hb w)

private theorem sub_abs_le_one {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |x-y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem penalized_quantile (D : Trial) (C : ℝ → ℝ) (hP : Penalized D C)
    (ht : oldTime D < 1) :
    ∀ᵐ w ∂freeRanks D.s,
      2 * (freeQuantile D w : ℝ) =
        vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s ht.le (freeQuantile D w) + C w := by
  let d := fieldSpeed D.β D.ρ
  have hd : 0 < d := mul_pos (sq_pos_of_pos D.positiveBeta) hP.1
  have hs := trial_floor_closed D
  have : IsFiniteMeasure (freeRanks D.s) := freeRanks_finite D.s
  let q := freeQuantile D
  have hq : Measurable q := parisiFreeQuantile_measurable _ _
  let c := fun w => min 1 (max 0 (C w))
  have hc : Measurable c := measurable_const.min (measurable_const.max hP.2.1.1)
  have hcb (w : ℝ) : c w ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hc_eq : c =ᵐ[freeRanks D.s] C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 (1 - D.s)) measurableSet_Ioo] with w hw
    change min 1 (max 0 (C w)) = C w
    rw [max_eq_right (hP.2.1.2.2 w hw).1, min_eq_right (hP.2.1.2.2 w hw).2]
  let S := fun μ => vectorMeanOverlap (n := D.N) μ D.β (oldTime D) D.s ht.le
  have hS (μ : Paper.ParisiMeasure) : Continuous (S μ) := continuous_vectorMeanOverlap _ _ _ _ _
  have hSb (μ : Paper.ParisiMeasure) (z : Level) : S μ z ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _
  let b := fun w => (S D.profile.val (q w) + c w) / 2
  have hb : Measurable b := (((hS _).measurable.comp hq).add hc).div_const _
  have hbb (w : ℝ) : b w ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [b]; linarith [(hSb D.profile.val (q w)).1, (hcb w).1],
     by dsimp [b]; linarith [(hSb D.profile.val (q w)).2, (hcb w).2]⟩
  have hbm : MonotoneOn b (Ioo 0 (1-D.s)) := by
    intro u hu v hv huv
    have hSu := vectorMeanOverlap_monotone (n := D.N) D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' ht (freeQuantile_mono D huv)
    have hcu : c u ≤ c v := min_le_min le_rfl (max_le_max le_rfl (hP.2.1.2.1 hu hv huv))
    change S D.profile.val (q u) ≤ S D.profile.val (q v) at hSu
    dsimp [b]
    linarith
  let H := fun w => b w - (q w : ℝ)
  have hH : Measurable H := hb.sub (measurable_subtype_coe.comp hq)
  have hHb (w : ℝ) : |H w| ≤ 1 := sub_abs_le_one (hbb w) (q w).property
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he' (n : ℕ) : e n ≤ 1 := by
    apply div_le_one (by positivity : 0 < (n : ℝ) + 1) |>.mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Q := fun n w => (⟨(1-e n)*(q w : ℝ)+e n*b w,
    (convex_Icc (𝕜 := ℝ) 0 1) (q w).property (hbb w) (sub_nonneg.mpr (he' n))
      (he n).le (sub_add_cancel 1 (e n))⟩ : Level)
  have hQcoe (n : ℕ) (w : ℝ) : (Q n w : ℝ) = (q w : ℝ) + e n * H w := by
    dsimp [Q, H]
    ring
  have hQ (n : ℕ) : Measurable (Q n) :=
    (((measurable_subtype_coe.comp hq).const_mul (1-e n)).add (hb.const_mul (e n))).subtype_mk
  have hQmono (n : ℕ) : MonotoneOn (Q n) (Ioo 0 (1-D.s)) := by
    intro u hu v hv huv
    exact add_le_add (mul_le_mul_of_nonneg_left (freeQuantile_mono D huv) (sub_nonneg.mpr (he' n)))
      (mul_le_mul_of_nonneg_left (hbm hu hv huv) (he n).le)
  let ν := fun n => profileFromRanks D.s hs (Q n) (hQ n)
  have hν : Tendsto (fun n => (ν n).val) atTop (𝓝 D.profile.val) := by
    apply tendsto_profileFromRanks D hQ
    intro w
    apply tendsto_subtype_rng.mpr
    simpa only [hQcoe, zero_mul, add_zero] using (he0.mul_const (H w)).const_add (q w : ℝ)
  have hνQ (n : ℕ) : parisiFreeQuantile (ν n).val D.s =ᵐ[freeRanks D.s] Q n :=
    profileFromRanks_quantile _ hs (hQ n) (hQmono n)
  let P := fun (T : ℝ → Level) w => ((T w : ℝ) - c w)^2
  have hP_int (T : ℝ → Level) (hT : Measurable T) : Integrable (P T) (freeRanks D.s) := by
    apply integrable_rankBounded (((measurable_subtype_coe.comp hT).sub hc).pow_const _) 1
    intro w
    change |((T w : ℝ) - c w)^2| ≤ 1
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (sub_abs_le_one (T w).property (hcb w))
  have hpen_eq {T T' : ℝ → Level} (hh : T =ᵐ[freeRanks D.s] T') :
      (∫ w, ((T w : ℝ) - C w)^2 ∂freeRanks D.s) = ∫ w, P T' w ∂freeRanks D.s := by
    apply integral_congr_ae
    filter_upwards [hh, hc_eq] with w hw hw'
    simp [P, hw, hw']
  let J := fun n (z : Level) =>
    vectorOverlapDeficit (n := D.N) (ν n).val D.β (oldTime D) D.s ht.le z
  have hJ (n : ℕ) : Continuous (J n) :=
    (continuous_vectorOverlapDeficit _ _ _ _ _).comp continuous_subtype_val
  have hJ_int (n : ℕ) (T : ℝ → Level) (hT : Measurable T) :
      Integrable (fun w => J n (T w)) (freeRanks D.s) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hJ n).continuousOn
    exact integrable_rankBounded ((hJ n).measurable.comp hT) B
      (fun w => by simpa only [Real.norm_eq_abs] using hB (T w) (mem_univ _))
  let G := fun n w => (2*(q w : ℝ) - S (ν n).val (q w) - c w)*H w + e n*(H w)^2
  have hG (n : ℕ) : Measurable (G n) :=
    (((((measurable_subtype_coe.comp hq).const_mul 2).sub ((hS _).measurable.comp hq)).sub hc).mul
      hH).add ((hH.pow_const _).const_mul _)
  have hGb (n : ℕ) (w : ℝ) : |G n w| ≤ 3 := by
    have hcoef : |2*(q w : ℝ) - S (ν n).val (q w) - c w| ≤ 2 := by
      rw [show 2*(q w : ℝ) - S (ν n).val (q w) - c w =
          ((q w : ℝ) - S (ν n).val (q w)) + ((q w : ℝ) - c w) by ring]
      calc
        _ ≤ |(q w : ℝ) - S (ν n).val (q w)| + |(q w : ℝ) - c w| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (sub_abs_le_one (q w).property (hSb _ _))
          (sub_abs_le_one (q w).property (hcb w))
        _ = 2 := by norm_num
    have hp : |H w| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hHb w)
    calc
      |G n w| ≤ |2*(q w : ℝ) - S (ν n).val (q w) - c w| * |H w| +
          e n * |H w|^2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (he n)]
      _ ≤ 2*1+1*1 := add_le_add
        (mul_le_mul hcoef (hHb w) (abs_nonneg _) (by norm_num))
        (mul_le_mul (he' n) hp (sq_nonneg _) zero_le_one)
      _ = 3 := by norm_num
  have hGn (n : ℕ) : 0 ≤ ∫ w, G n w ∂freeRanks D.s := by
    have hmin := hP.2.2 (ν n)
    change vectorMeasureFunctional D.N D.profile.val D.β (oldTime D) D.s +
      d/4*(∫ w, ((q w : ℝ)-C w)^2 ∂freeRanks D.s) ≤
      vectorMeasureFunctional D.N (ν n).val D.β (oldTime D) D.s +
      d/4*(∫ w, ((parisiFreeQuantile (ν n).val D.s w : ℝ)-C w)^2 ∂freeRanks D.s) at hmin
    rw [hpen_eq (EventuallyEq.rfl : q =ᵐ[freeRanks D.s] q), hpen_eq (hνQ n)] at hmin
    have hcost := vectorMeasureFunctional_convex_deficit_bound D.positiveSize (ν n).val D.profile.val
      D.β (oldTime D) D.s D.positiveBeta.ne' ht hs.1
    have hd_eq : (1-oldTime D)*D.β^2 = d := by dsimp [oldTime, d, fieldSpeed]; ring
    rw [hd_eq] at hcost
    change d/2*((∫ z, J n z ∂(D.profile.val : Measure Level)) -
      (∫ z, J n z ∂((ν n).val : Measure Level))) ≤ _ at hcost
    rw [integral_fromRanks hq (trial_profile_fromRanks D) hs.1 (hJ n),
      integral_fromRanks (hQ n) rfl hs.1 (hJ n)] at hcost
    let f := fun w => (J n (Q n w)-J n (q w)) + (P (Q n) w-P q w)/2
    have hf_int : Integrable f (freeRanks D.s) :=
      ((hJ_int n (Q n) (hQ n)).sub (hJ_int n q hq)).add
        (((hP_int _ (hQ n)).sub (hP_int _ hq)).div_const 2)
    have hf_nonneg : 0 ≤ ∫ w, f w ∂freeRanks D.s := by
      have haux :
          0 ≤ d/2*((∫ w, J n (Q n w) ∂freeRanks D.s)-(∫ w, J n (q w) ∂freeRanks D.s) +
            ((∫ w, P (Q n) w ∂freeRanks D.s)-(∫ w, P q w ∂freeRanks D.s))/2) := by
        linarith only [hmin, hcost]
      unfold f
      have hsum := integral_add ((hJ_int n _ (hQ n)).sub (hJ_int n _ hq))
        (((hP_int _ (hQ n)).sub (hP_int _ hq)).div_const 2)
      have hdiff₁ := integral_sub (hJ_int n _ (hQ n)) (hJ_int n _ hq)
      have hdiff₂ := integral_sub (hP_int _ (hQ n)) (hP_int _ hq)
      simp only [Pi.sub_apply] at hsum hdiff₁ hdiff₂
      rw [hsum, hdiff₁, integral_div, hdiff₂]
      exact nonneg_of_mul_nonneg_right haux (by positivity)
    have hpoint (w : ℝ) : f w ≤ e n * G n w := by
      have htaylor := vectorOverlapDeficit_taylor (n := D.N) (ν n).val D.β (oldTime D) D.s
        D.positiveBeta.ne' ht (q w) (Q n w) (q w).property (Q n w).property
      have hre : vectorMeanOverlapReal (n := D.N) (ν n).val D.β (oldTime D) D.s ht.le (q w) =
          S (ν n).val (q w) := by
        unfold vectorMeanOverlapReal S
        congr 1
        exact Subtype.ext (by simp [projIcc_of_mem zero_le_one (q w).property])
      rw [hre] at htaylor
      change J n (Q n w) ≤ J n (q w) +
        ((q w : ℝ)-S (ν n).val (q w))*((Q n w : ℝ)-(q w : ℝ)) +
        ((Q n w : ℝ)-(q w : ℝ))^2/2 at htaylor
      dsimp only [f, P, G]
      rw [hQcoe] at htaylor ⊢
      linarith only [htaylor,
        show ((q w : ℝ) + e n * H w - c w)^2 - ((q w : ℝ) - c w)^2 =
          2*((q w : ℝ)-c w)*e n*H w + (e n*H w)^2 by ring,
        show ((q w : ℝ) + e n * H w - (q w : ℝ)) = e n * H w by ring]
    have hupper := integral_mono hf_int ((integrable_rankBounded (hG n) 3 (hGb n)).const_mul (e n)) hpoint
    rw [integral_const_mul] at hupper
    exact nonneg_of_mul_nonneg_right (hf_nonneg.trans hupper) (he n)
  have hGlim (w : ℝ) : Tendsto (fun n => G n w) atTop (𝓝 (-2*(H w)^2)) := by
    have hSlim := tendsto_meanOverlap_profile D ht hν (q w)
    change Tendsto (fun n => S (ν n).val (q w)) atTop (𝓝 (S D.profile.val (q w))) at hSlim
    have hval : (2*(q w : ℝ) - S D.profile.val (q w) - c w)*H w + 0*(H w)^2 = -2*(H w)^2 := by
      dsimp [H, b]
      ring
    rw [← hval]
    exact ((((tendsto_const_nhds (x := 2*(q w : ℝ))).sub hSlim).sub_const (c w)).mul_const (H w)).add
      (he0.mul_const ((H w)^2))
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := freeRanks D.s) (fun _ => (3 : ℝ)) (.of_forall fun n => (hG n).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun w => by simpa only [Real.norm_eq_abs] using hGb n w)
    (integrable_const _) (.of_forall hGlim)
  have hz := ge_of_tendsto' hlim hGn
  rw [integral_const_mul] at hz
  have hint : Integrable (fun w => (H w)^2) (freeRanks D.s) := by
    apply integrable_rankBounded (hH.pow_const _) 1
    intro w
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hHb w)
  have hnneg : 0 ≤ ∫ w, (H w)^2 ∂freeRanks D.s := integral_nonneg fun w => sq_nonneg _
  have hzero : (∫ w, (H w)^2 ∂freeRanks D.s) = 0 := by linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (H w)) hint).mp hzero
  filter_upwards [hae, hc_eq] with w hw hcw
  have hHw : H w = 0 := by
    change (H w)^2 = 0 at hw
    exact (sq_eq_zero_iff).mp hw
  change (S D.profile.val (q w) + c w)/2 - (q w : ℝ) = 0 at hHw
  rw [← hcw]
  linarith

private theorem rampedCenter_lt (O : Trial) (hN : 2 ≤ O.N) {base : ℝ → ℝ}
    {u v : ℝ} (huv : u < v) (hbase : base u ≤ base v) :
    rampedCenter O base u < rampedCenter O base v := by
  have hN' : (1 : ℝ) ≤ O.N := by exact_mod_cast (show 1 ≤ O.N by omega)
  have hweight : 0 < rampWeight O.N := Real.rpow_pos_of_pos (by positivity) _
  have hweight' : rampWeight O.N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num)
  have hs : 0 < 1 - O.s := by linarith [O.floorRange.2]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hweight'))
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv hweight) hs)

private theorem middleCenter_fiber_countable (O : Trial) (hN : 2 ≤ O.N) (z : ℝ) :
    {w | middleCenter O w = z}.Countable := by
  have hstrict : StrictMono (middleCenter O) :=
    fun _ _ h => rampedCenter_lt O hN h (freeQuantile_mono O h.le)
  exact (show {w | middleCenter O w = z}.Subsingleton from
    fun _ hu _ hv => hstrict.injective (hu.trans hv.symm)).countable

private def hardCenterBranch (O : Trial) (w : ℝ) : ℕ × Bool :=
  let i := ⌊w / endpointWidth O.N⌋₊
  (i, decide (increasingBlock O i ∧ blockLeft O.N i < w))

private theorem hardBase_le (O : Trial) (hρ : 0 < O.ρ) {u v : ℝ} (huv : u ≤ v)
    (hbranch : hardCenterBranch O u = hardCenterBranch O v) : hardBase O u ≤ hardBase O v := by
  let i := ⌊u / endpointWidth O.N⌋₊
  have hi : ⌊v / endpointWidth O.N⌋₊ = i := (congrArg Prod.fst hbranch).symm
  have hd := congrArg Prod.snd hbranch
  change decide (increasingBlock O i ∧ blockLeft O.N i < u) =
    decide (increasingBlock O ⌊v / endpointWidth O.N⌋₊ ∧
      blockLeft O.N ⌊v / endpointWidth O.N⌋₊ < v) at hd
  rw [hi, decide_eq_decide] at hd
  unfold hardBase
  dsimp only
  rw [hi]
  change (if increasingBlock O i ∧ blockLeft O.N i < u then _ else _) ≤
    (if increasingBlock O i ∧ blockLeft O.N i < v then _ else _)
  by_cases hcase : increasingBlock O i ∧ blockLeft O.N i < u
  · rw [ite_eq_left hcase, ite_eq_left (hd.mp hcase)]
    have hk : 0 < centerSlopeDenom O.N O.ρ := by
      unfold centerSlopeDenom hardStart endpointWidth
      have hN : (0 : ℝ) < O.N := by exact_mod_cast O.positiveSize
      exact div_pos hρ (sq_pos_of_pos (Real.rpow_pos_of_pos hN _))
    have hu : (freeQuantile O u : ℝ) ≤ (freeQuantile O v : ℝ) := freeQuantile_mono O huv
    gcongr
  · rw [ite_eq_right hcase, ite_eq_right (mt hd.mpr hcase)]

private theorem hardCenter_fiber_countable (O : Trial) (hN : 2 ≤ O.N)
    (hρ : 0 < O.ρ) (z : ℝ) : {w | hardCenter O w = z}.Countable := by
  apply countable_of_injective_of_countable_image (f := hardCenterBranch O)
  · intro u hu v hv hbranch
    by_contra! hne
    have hEq : hardCenter O u = hardCenter O v := hu.trans hv.symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact (rampedCenter_lt O hN h (hardBase_le O hρ h.le hbranch)).ne hEq
    · exact (rampedCenter_lt O hN h (hardBase_le O hρ h.le hbranch.symm)).ne hEq.symm
  · exact to_countable _

private theorem nonordinary_quantile (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hdom : sourceTestDomain D K tag) (hne : tag ≠ .ordinary) :
    (∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) ∧
    (∀ᵐ ww ∂(freeRanks D.s).prod (freeRanks D.s), freeQuantile D ww.1 ≠ freeQuantile D ww.2) := by
  have hSec := hdom.2.2
  have hN := hdom.2.1
  obtain ⟨C, hP, hfiber⟩ :
      ∃ C : ℝ → ℝ, Penalized D C ∧ ∀ z : ℝ, {w | C w = z}.Countable := by
    cases tag with
    | ordinary => exact (hne rfl).elim
    | hard =>
      obtain ⟨μ, hμ⟩ := (show HardTrial D from hSec.2.2.2.2)
      refine ⟨hardCenter (atProfile D μ), hμ.2.2, ?_⟩
      exact hardCenter_fiber_countable (atProfile D μ) hN hμ.2.2.1
    | middle =>
      obtain ⟨μ, _, hμ⟩ := (show MiddleTrial D from hSec.2.2.2.2).2
      exact ⟨middleCenter (atProfile D μ), hμ, middleCenter_fiber_countable _ hN⟩
  have ht : oldTime D < 1 := by unfold oldTime; linarith [hP.1]
  have hq := penalized_quantile D C hP ht
  have hsingle (z : Level) : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z := by
    let v := 2*(z : ℝ) -
      vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s ht.le z
    have hn : ∀ᵐ w ∂freeRanks D.s, C w ≠ v := by
      have : NullSingletonClass (freeRanks D.s) := by
        unfold freeRanks
        infer_instance
      change ∀ᵐ w ∂freeRanks D.s, w ∉ {w | C w = v}
      exact (hfiber v).ae_notMem _
    filter_upwards [hq, hn] with w hw hw' heq
    rw [heq] at hw
    apply hw'
    dsimp [v]
    linarith
  refine ⟨hsingle, ?_⟩
  have : IsFiniteMeasure (freeRanks D.s) := freeRanks_finite D.s
  have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable _ _
  have hpair : MeasurableSet {ww : ℝ × ℝ | freeQuantile D ww.1 ≠ freeQuantile D ww.2} :=
    (measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)).compl
  exact (Measure.ae_prod_iff_ae_ae hpair).mpr (.of_forall fun w => (hsingle (freeQuantile D w)).mono
    (fun _ h => Ne.symm h))

private theorem tendsto_rounded {fixed : Set Level} (M : RetainedMesh fixed) (z : Level) :
    Tendsto (fun n => M.round n z) atTop (𝓝 z) := by
  apply tendsto_subtype_rng.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [M.uniform (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq]
  exact (hn z).trans_lt (by linarith)

private theorem eventually_round_lt_iff {fixed : Set Level} (M : RetainedMesh fixed)
    (a b : Level) : ∀ᶠ n in atTop, (M.round n a < M.round n b ↔ a < b) := by
  by_cases hab : a < b
  · filter_upwards [eventually_round_lt M hab] with _ h
    simp only [hab, h]
  · exact .of_forall fun n => iff_of_false (not_lt_of_ge (M.monotone n (le_of_not_gt hab))) hab

private theorem rounded_floor {s : ℝ} {μ : Paper.ParisiMeasure} (hμ : μ ∈ scalarFloor s)
    {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ) :
    μ.map (M.round n) ∈ scalarFloor s := by
  change ENNReal.ofReal s ≤ (μ.map (M.round n) : Measure Level) {zeroOverlap}
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n) (measurableSet_singleton _)]
  exact hμ.trans (measure_mono (by
    rintro _ rfl
    exact M.zero n))

private theorem freeMeasure_rounded {s : ℝ} {μ : Paper.ParisiMeasure}
    (hs : s ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ scalarFloor s)
    {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ) :
    parisiFreeMeasure (μ.map (M.round n)) s = (parisiFreeMeasure μ s).map (M.round n) := by
  let ξ : Measure Level := ENNReal.ofReal s • Measure.dirac (0 : Level)
  have hξ : IsFiniteMeasure ξ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hξmap : ξ.map (M.round n) = ξ := by
    dsimp [ξ]
    rw [Measure.map_smul, Measure.map_dirac, M.zero]
    exact (M.measurable n).aemeasurable
  have hν := root_add_parisiFreeMeasure (μ.map (M.round n)) s hs (rounded_floor hμ M n)
  change ξ + _ = (μ.map (M.round n) : Measure Level) at hν
  rw [ProbabilityMeasure.toMeasure_map, ← root_add_parisiFreeMeasure μ s hs hμ,
    Measure.map_add _ _ (M.measurable n)] at hν
  change ξ + _ = ξ.map (M.round n) + _ at hν
  rw [hξmap] at hν
  exact (Measure.add_right_inj _ _ _).mp hν

private theorem tendsto_rounded_interval_integral {fixed : Set Level} (M : RetainedMesh fixed)
    {μ : Measure Level} [IsFiniteMeasure μ] (a b : Level) {u : ℕ → Level → ℝ} {v : Level → ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : ∀ r, Tendsto (fun n => u n (M.round n r)) atTop (𝓝 (v r)))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ r, |u n (M.round n r)| ≤ C) :
    Tendsto (fun n => ∫ r in Ioo (M.round n a) (M.round n b), u n r ∂μ.map (M.round n))
      atTop (𝓝 (∫ r in Ioo a b, v r ∂μ)) := by
  obtain ⟨C, hC, hbound⟩ := hb
  simp_rw [← integral_indicator measurableSet_Ioo,
    integral_map (M.measurable _).aemeasurable ((hu _).indicator measurableSet_Ioo).aestronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact .of_forall fun n => (((hu n).indicator measurableSet_Ioo).comp (M.measurable n)).aestronglyMeasurable
  · filter_upwards [hbound] with n hn
    exact .of_forall fun r => by
      simp only [Real.norm_eq_abs]
      by_cases hr : M.round n r ∈ Ioo (M.round n a) (M.round n b)
      · rw [indicator_of_mem hr]
        exact hn r
      · rw [indicator_of_notMem hr, abs_zero]
        exact hC
  · exact integrable_const _
  · apply Eventually.of_forall
    intro r
    have hmem : ∀ᶠ n in atTop, M.round n r ∈ Ioo (M.round n a) (M.round n b) ↔ r ∈ Ioo a b := by
      filter_upwards [eventually_round_lt_iff M a r, eventually_round_lt_iff M r b] with n ha hb
      exact and_congr ha hb
    by_cases hr : r ∈ Ioo a b
    · rw [indicator_of_mem hr]
      apply (hv r).congr'
      filter_upwards [hmem] with n hn
      exact (indicator_of_mem (hn.mpr hr) _).symm
    · rw [indicator_of_notMem hr]
      apply tendsto_const_nhds.congr'
      filter_upwards [hmem] with n hn
      exact (indicator_of_notMem (mt hn.mp hr) _).symm

private theorem tendsto_edgeField_rounded {m : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Continuous (R.clock i)) {fixed : Set Level} (M : RetainedMesh fixed)
    (a b : Level) (w : VectorBrownianSample m) {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ}
    (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun n => edgeField (M.row R n) (M.round n a) (xj n) w (M.round n b)) atTop
      (𝓝 (edgeField R a x w b)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht := ((hclock i).tendsto b).comp (tendsto_rounded M b) |>.sub
    (((hclock i).tendsto a).comp (tendsto_rounded M a))
  have hv := (continuous_real_toNNReal.tendsto _).comp ht
  exact ((tendsto_pi_nhds.mp hx) i).add (((Paper.continuous_canonicalBrownian (w i)).tendsto _).comp hv)

private theorem tendsto_fieldAlong_rounded {m j : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Continuous (R.clock i)) {fixed : Set Level} (M : RetainedMesh fixed)
    (q : ℕ → Level) (T : FourPapersCommon.FiniteTerminalGenealogy j)
    (r : Level) {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ} (hx : Tendsto xj atTop (𝓝 x))
    (a : SpinAddress T)
    (w : FourPapersCommon.FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T) :
    Tendsto (fun n => fieldAlong (M.row R n) (M.round n ∘ q) T a (xj n) w (M.round n r)) atTop
      (𝓝 (fieldAlong R q T a x w r)) := by
  induction T generalizing x xj with
  | leaf => exact hx
  | fork T U ihT ihU =>
    rcases a with a | a
    · exact ihT hx a w.1
    · exact ihU hx a w.2
  | @advance j U ih =>
    have hbranch : ∀ᶠ n in atTop, M.round n r ≤ M.round n (q j) ↔ r ≤ q j := by
      filter_upwards [eventually_round_lt_iff M (q j) r] with n hn
      simpa only [not_lt] using not_congr hn
    simp only [fieldAlong]
    by_cases h : r ≤ q j
    · rw [ite_eq_left h]
      have hseg := tendsto_edgeField_rounded R hclock M (q (j+1))
        (max (q (j+1)) (min (q j) r)) w.1 hx
      apply hseg.congr'
      filter_upwards [hbranch] with n hn
      simp only [Function.comp_apply, ite_eq_left (hn.mpr h), observedSegment,
        (M.monotone n).map_max, (M.monotone n).map_min]
    · rw [ite_eq_right h]
      have hprev := ih (tendsto_edgeField_rounded R hclock M (q (j+1)) (q j) w.1 hx) a w.2
      apply hprev.congr'
      filter_upwards [hbranch] with n hn
      simp only [Function.comp_apply, ite_eq_right (mt hn.mp h)]

private theorem tendsto_rounded_lower_masses {fixed : Set Level} (M : RetainedMesh fixed)
    (μ : Paper.ParisiMeasure) (z : Level) :
    Tendsto (fun n => (μ.map (M.round n) : Measure Level).real (Iio (M.round n z))) atTop
      (𝓝 ((μ : Measure Level).real (Iio z))) ∧
    Tendsto (fun n => Paper.parisiCDF (μ.map (M.round n)) (M.round n z)) atTop
      (𝓝 (Paper.parisiCDF μ z)) := by
  have hmass (S : ℕ → Set Level) (A : Set Level) (hS : ∀ n, MeasurableSet (S n))
      (hA : ∀ r, ∀ᶠ n in atTop, M.round n r ∈ S n ↔ r ∈ A) :
      Tendsto (fun n => (μ.map (M.round n) : Measure Level).real (S n)) atTop
        (𝓝 ((μ : Measure Level).real A)) := by
    simp_rw [Measure.real, ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable _) (hS _)]
    exact (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure Level) A)).tendsto.comp
      (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (μ : Measure Level)
        (fun n => M.measurable n (hS n)) hA)
  refine ⟨hmass _ _ (fun _ => measurableSet_Iio) (fun r => eventually_round_lt_iff M r z), ?_⟩
  change Tendsto (fun n => (μ.map (M.round n) : Measure Level).real (Iic (M.round n z))) atTop
    (𝓝 ((μ : Measure Level).real (Iic z)))
  apply hmass _ _ (fun _ => measurableSet_Iic)
  intro r
  filter_upwards [eventually_round_lt_iff M z r] with n hn
  exact iff_of_eq (by simp only [mem_Iic, ← not_lt, hn])

private def edgeLogWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
      Paper.parisiCDF R.μ a * rowPotential R g a x -
      ∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q) ∂parisiFreeMeasure R.μ R.s

private theorem tendsto_edgeLogWeight_rounded {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) (a b : Level)
    (w : VectorBrownianSample m) {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ} (hx : Tendsto xj atTop (𝓝 x))
    (hab : a ≤ b)
    (hPotential : ∀ r {y : Fin m → ℝ} {yj : ℕ → Fin m → ℝ}, Tendsto yj atTop (𝓝 y) →
      Tendsto (fun n => rowPotential (M.row R n) g (M.round n r) (yj n)) atTop (𝓝 (rowPotential R g r y)))
    (hMeas : ∀ n, Measurable (fun r => rowPotential (M.row R n) g r
      (edgeField (M.row R n) (M.round n a) (xj n) w r)))
    (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ r : Level,
      |rowPotential (M.row R n) g (M.round n r)
        (edgeField (M.row R n) (M.round n a) (xj n) w (M.round n r))| ≤ C) :
    Tendsto (fun n => edgeLogWeight (M.row R n) g (M.round n a) (M.round n b) (xj n) w) atTop
      (𝓝 (edgeLogWeight R g a b x w)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [edgeLogWeight]
  have hclock (i : Fin m) : Continuous (R.clock i) := by
    obtain ⟨C, hC⟩ := (hR.2.2.2 i).2.2
    exact hC.continuous
  have hfields (r : Level) := hPotential r (tendsto_edgeField_rounded R hclock M a r w hx)
  have hIntegral := tendsto_rounded_interval_integral M (μ := parisiFreeMeasure R.μ R.s) a b
    hMeas hfields hBound
  have hs : R.s ∈ Icc (0 : ℝ) 1 := ⟨hR.1.1.le, hR.1.2.le⟩
  have hIntegral' : Tendsto (fun n => ∫ r in Ioo (M.round n a) (M.round n b),
      rowPotential (M.row R n) g r (edgeField (M.row R n) (M.round n a) (xj n) w r)
        ∂parisiFreeMeasure (M.row R n).μ (M.row R n).s) atTop
      (𝓝 (∫ r in Ioo a b, rowPotential R g r (edgeField R a x w r) ∂parisiFreeMeasure R.μ R.s)) := by
    convert hIntegral using 1
    funext n
    rw [RetainedMesh.row, freeMeasure_rounded hs hR.2.1 M n]
  have hleft := ((tendsto_rounded_lower_masses M R.μ b).1.mul (hfields b)).sub
    ((tendsto_rounded_lower_masses M R.μ a).2.mul (hPotential a hx))
  unfold edgeLogWeight
  rw [ite_eq_right hab.ne]
  apply (hleft.sub hIntegral').congr'
  filter_upwards [eventually_round_lt M hab] with n hn
  rw [ite_eq_right hn.ne]
  rfl

private def diagonalGaussian {m : ℕ} (v : Fin m → ℝ≥0) : Measure (Fin m → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (v i))

private theorem diagonalGaussian_add {m : ℕ} (v u : Fin m → ℝ≥0) :
    ((diagonalGaussian v).prod (diagonalGaussian u)).map (fun z => z.1 + z.2) =
      diagonalGaussian (v + u) := by
  let g := fun (i : Fin m) => (gaussianReal 0 (v i)).prod (gaussianReal 0 (u i))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  have hE : (Measure.pi g).map e = (diagonalGaussian v).prod (diagonalGaussian u) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun i => gaussianReal 0 (v i)) (fun i => gaussianReal 0 (u i))).map_eq
  have hcomp : (fun z : (Fin m → ℝ) × (Fin m → ℝ) => z.1 + z.2) ∘ e =
      (fun z : Fin m → ℝ × ℝ => fun i => (z i).1 + (z i).2) := rfl
  rw [← hE, Measure.map_map (by fun_prop) e.measurable, hcomp]
  rw [Measure.pi_map_pi (μ := g) (f := fun _ z => z.1 + z.2) (fun _ => by fun_prop)]
  unfold diagonalGaussian
  congr
  ext i : 1
  change _ = gaussianReal 0 (v i + u i)
  exact (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v i) (v₂ := u i)).trans
    (by rw [zero_add])

private def rowNoise {m : ℕ} (v : Fin m → ℝ≥0) : Field m →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun i => Real.sqrt (v i : ℝ) • EuclideanSpace.proj i)

private theorem rowNoise_apply {m : ℕ} (v : Fin m → ℝ≥0) (z : Field m) (i : Fin m) :
    rowNoise v z i = Real.sqrt (v i : ℝ) * z i := rfl

private theorem map_rowNoise {m : ℕ} (v : Fin m → ℝ≥0) :
    (fieldGaussian m).map (rowNoise v) = diagonalGaussian v := by
  have hcomp : (rowNoise v) ∘ WithLp.toLp 2 =
      (fun z : Fin m → ℝ => fun i => Real.sqrt (v i : ℝ) * z i) := rfl
  unfold fieldGaussian SYK.standardGaussianMeasureOnEuclidean diagonalGaussian
  rw [Measure.map_map (rowNoise v).continuous.measurable (by fun_prop), hcomp]
  have hscalar (i : Fin m) :
      (gaussianReal 0 1).map (fun z => Real.sqrt (v i : ℝ)*z) = gaussianReal 0 (v i) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt (v i).coe_nonneg]
  rw [Measure.pi_map_pi (f := fun i z => Real.sqrt (v i : ℝ)*z) (fun _ => by fun_prop)]
  simp_rw [hscalar]

private theorem map_rowBrownian {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      diagonalGaussian v := by
  unfold vectorBrownianMeasure diagonalGaussian
  rw [Measure.pi_map_pi (f := fun i => Paper.canonicalBrownian (v i))
    (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable)]
  congr
  ext i : 1
  simpa only [Paper.canonicalBrownian_zero, sub_zero, one_mul, one_pow, NNReal.coe_zero,
    Real.toNNReal_coe] using (FRSB.hasLaw_scaledBrownian_increment 1 0 (v i) zero_le).map_eq

private def rowFieldEnergy (m : ℕ) : (Fin m → ℝ) →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun σ => ∑ i, x i * Paper.spinSign (σ i))
    map_add' := by
      intro x y
      ext σ
      change (∑ i, (x i + y i)*Paper.spinSign (σ i)) = _
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      ext σ
      change (∑ i, (c * x i)*Paper.spinSign (σ i)) = _
      simp [mul_assoc, Finset.mul_sum] }

private theorem rowFieldEnergy_apply {m : ℕ} (x : Fin m → ℝ) (σ : Configuration m) :
    rowFieldEnergy m x σ = ∑ i, x i * Paper.spinSign (σ i) := rfl

private theorem rowEnergy_eq_add {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) :
    rowEnergy R g x σ = rowFieldEnergy m x σ + rowEnergy R g 0 σ := by
  simp [rowEnergy, rowFieldEnergy_apply]

private def rowVariance {m : ℕ} (R : CascadeRow m) (a b : Level) (i : Fin m) : ℝ≥0 :=
  (R.clock i b - R.clock i a).toNNReal

private theorem rowVariance_add {m : ℕ} (R : CascadeRow m) (hR : ∀ i, Monotone (R.clock i))
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) :
    rowVariance R a b + rowVariance R b c = rowVariance R a c := by
  funext i
  apply NNReal.coe_injective
  simp only [Pi.add_apply, rowVariance, NNReal.coe_add,
    Real.coe_toNNReal _ (sub_nonneg.mpr (hR i hab)),
    Real.coe_toNNReal _ (sub_nonneg.mpr (hR i hbc)),
    Real.coe_toNNReal _ (sub_nonneg.mpr (hR i (hab.trans hbc)))]
  ring

private def rowStep {m : ℕ} (v : Fin m → ℝ≥0) (a : ℝ)
    (f : FiniteStateField (Configuration m) → ℝ) : FiniteStateField (Configuration m) → ℝ :=
  finiteStateGaussianStep a ((rowFieldEnergy m).comp (rowNoise v)) f

private theorem rowStep_eq_integral {m : ℕ} (v : Fin m → ℝ≥0) (a : ℝ)
    (f : FiniteStateField (Configuration m) → ℝ) (hf : Measurable f)
    (H : FiniteStateField (Configuration m)) :
    rowStep v a f H =
      if a = 0 then ∫ u, f (H + rowFieldEnergy m u) ∂diagonalGaussian v else
        Real.log (∫ u, Real.exp (a * f (H + rowFieldEnergy m u)) ∂diagonalGaussian v)/a := by
  unfold rowStep
  rw [← QuantitativeFollowup.gaussianShiftColeHopf_eq_finiteStateGaussianStep]
  unfold gaussianShiftColeHopf gaussianShiftAverage gaussianShiftPartition
  have h : Measurable (fun u => f (H + rowFieldEnergy m u)) :=
    hf.comp (continuous_const.add (rowFieldEnergy m).continuous).measurable
  rw [← map_rowNoise, integral_map (rowNoise v).continuous.measurable.aemeasurable h.aestronglyMeasurable,
    integral_map (rowNoise v).continuous.measurable.aemeasurable (h.const_mul a).exp.aestronglyMeasurable]
  rfl

private theorem rowStep_lipschitz {m : ℕ} (v : Fin m → ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (rowStep v a f) :=
  finiteStateGaussianStep_lipschitz f hf a ha _

private theorem rowStep_contDiff {m : ℕ} (v : Fin m → ℝ≥0) (a : ℝ)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f)
    (hs : ContDiff ℝ 1 f) : ContDiff ℝ 1 (rowStep v a f) :=
  contDiff_one_finiteStateGaussianStep a _ f hs 1 (fun _ => norm_fderiv_le_of_lipschitz ℝ hf)

private theorem rowStep_integrable {m : ℕ} (v : Fin m → ℝ≥0)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f)
    (H : FiniteStateField (Configuration m)) :
    Integrable (fun u => f (H + rowFieldEnergy m u)) (diagonalGaussian v) := by
  have hm : Measurable (fun u => f (H + rowFieldEnergy m u)) :=
    hf.continuous.measurable.comp (continuous_const.add (rowFieldEnergy m).continuous).measurable
  rw [← map_rowNoise, integrable_map_measure hm.aestronglyMeasurable
    (rowNoise v).continuous.measurable.aemeasurable, fieldGaussian_eq_stdGaussian]
  exact integrable_finiteStateGaussian_lipschitz _ hf ((rowFieldEnergy m).comp (rowNoise v)) H

private theorem rowStep_exp_integrable {m : ℕ} (v : Fin m → ℝ≥0) (a : ℝ)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f)
    (H : FiniteStateField (Configuration m)) :
    Integrable (fun u => Real.exp (a * f (H + rowFieldEnergy m u))) (diagonalGaussian v) := by
  have hm : Measurable (fun u => f (H + rowFieldEnergy m u)) :=
    hf.continuous.measurable.comp (continuous_const.add (rowFieldEnergy m).continuous).measurable
  rw [← map_rowNoise, integrable_map_measure (hm.const_mul a).exp.aestronglyMeasurable
    (rowNoise v).continuous.measurable.aemeasurable, fieldGaussian_eq_stdGaussian]
  exact integrable_exp_finiteStateGaussian_lipschitz _ hf ((rowFieldEnergy m).comp (rowNoise v)) H a

private theorem integral_diagonalGaussian_add {m : ℕ} (u v : Fin m → ℝ≥0)
    {f : (Fin m → ℝ) → ℝ} (hf : Integrable f (diagonalGaussian (u + v))) :
    (∫ z, f z ∂diagonalGaussian (u+v)) = ∫ x, ∫ y, f (x+y) ∂diagonalGaussian v ∂diagonalGaussian u := by
  have : IsProbabilityMeasure (diagonalGaussian v) := by unfold diagonalGaussian; infer_instance
  have : IsProbabilityMeasure (diagonalGaussian u) := by unfold diagonalGaussian; infer_instance
  rw [← diagonalGaussian_add] at hf ⊢
  have hAdd : Measurable (fun z : (Fin m → ℝ) × (Fin m → ℝ) => z.1+z.2) :=
    measurable_fst.add measurable_snd
  rw [integral_map hAdd.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable hAdd)

private theorem rowStep_add {m : ℕ} (u v : Fin m → ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f)
    (H : FiniteStateField (Configuration m)) :
    rowStep u a (rowStep v a f) H = rowStep (u+v) a f H := by
  rw [rowStep_eq_integral u a _ (rowStep_lipschitz _ _ ha hf).continuous.measurable,
    rowStep_eq_integral (u+v) a _ hf.continuous.measurable]
  simp_rw [rowStep_eq_integral v a _ hf.continuous.measurable]
  by_cases h : a = 0
  · simp only [ite_eq_left h]
    simpa only [map_add, add_assoc] using
      (integral_diagonalGaussian_add u v (rowStep_integrable (u+v) hf H)).symm
  · simp only [ite_eq_right h]
    have hpos (s : FiniteStateField (Configuration m)) :
        0 < ∫ y, Real.exp (a * f (s + rowFieldEnergy m y)) ∂diagonalGaussian v := by
      have : IsProbabilityMeasure (diagonalGaussian v) := by unfold diagonalGaussian; infer_instance
      exact integral_exp_pos (rowStep_exp_integrable v a hf s)
    simp_rw [mul_div_cancel₀ _ h, Real.exp_log (hpos _)]
    rw [integral_diagonalGaussian_add u v (rowStep_exp_integrable (u+v) a hf H)]
    simp only [map_add, add_assoc]

private theorem rowStep_input_bound {m : ℕ} (v : Fin m → ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    {f g : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    {C : ℝ} (h : ∀ H, |f H-g H| ≤ C) (H : FiniteStateField (Configuration m)) :
    |rowStep v a f H - rowStep v a g H| ≤ C := by
  unfold rowStep
  simp_rw [← QuantitativeFollowup.gaussianShiftColeHopf_eq_finiteStateGaussianStep]
  exact gaussianShiftColeHopf_input_abs_sub_le _ _ 1 hf hg _ _ ha C h H

private theorem rowNoise_norm_le {m : ℕ} (v : Fin m → ℝ≥0) :
    ‖rowNoise v‖ ≤ Real.sqrt (∑ i, (v i : ℝ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  intro i
  rw [rowNoise_apply, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul _ (PiLp.norm_apply_le z i) (norm_nonneg _)
    (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => (v j).coe_nonneg)
    (Finset.mem_univ i))

private theorem rowStep_mass_bound {m : ℕ} (v : Fin m → ℝ≥0) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f)
    (hs : ContDiff ℝ 1 f) (H : FiniteStateField (Configuration m)) :
    |rowStep v a f H - rowStep v b f H| ≤ ‖rowFieldEnergy m‖^2 * (∑ i, (v i : ℝ)) * |a-b| := by
  unfold rowStep
  simp_rw [← QuantitativeFollowup.gaussianShiftColeHopf_eq_finiteStateGaussianStep]
  have h := gaussianShiftColeHopf_mass_abs_sub_le _ 1 hf hs ((rowFieldEnergy m).comp (rowNoise v))
    H a b ha hb
  simp only [NNReal.coe_one, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hle := (ContinuousLinearMap.opNorm_comp_le (rowFieldEnergy m) (rowNoise v)).trans
    (mul_le_mul_of_nonneg_left (rowNoise_norm_le v) (norm_nonneg _))
  calc
    _ ≤ (‖rowFieldEnergy m‖ * Real.sqrt (∑ i, (v i : ℝ)))^2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => (v i).coe_nonneg)]

private def dyadicLevel (a : Level) (k j : ℕ) : Level :=
  projIcc 0 1 zero_le_one (1 - (1-(a : ℝ))*(j : ℝ)/(k : ℝ))

private theorem dyadicLevel_antitone (a : Level) (k : ℕ) : Antitone (dyadicLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg k)) 1

private theorem dyadicLevel_coe (a : Level) {k j : ℕ} (hjk : j ≤ k) (hk : 0 < k) :
    (dyadicLevel a k j : ℝ) = 1 - (1-(a : ℝ))*(j : ℝ)/(k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have ha : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
  unfold dyadicLevel
  rw [projIcc_of_mem zero_le_one]
  exact ⟨by rw [sub_nonneg, div_le_iff₀ hk']; nlinarith [a.property.1],
    sub_le_self _ (div_nonneg (mul_nonneg ha hj') hk'.le)⟩

private theorem dyadicLevel_zero (a : Level) (k : ℕ) : dyadicLevel a k 0 = 1 := by
  unfold dyadicLevel
  simp

private theorem dyadicLevel_end (a : Level) (k : ℕ) (hk : 0 < k) : dyadicLevel a k k = a := by
  apply Subtype.ext
  rw [dyadicLevel_coe a le_rfl hk, mul_div_cancel_right₀ _ (by positivity), sub_sub_cancel]

private theorem dyadicLevel_double (a : Level) (k j : ℕ) :
    dyadicLevel a (2*k) (2*j) = dyadicLevel a k j := by
  unfold dyadicLevel
  push_cast
  congr 1
  rw [show (1-(a : ℝ))*(2*(j : ℝ)) = 2*((1-(a : ℝ))*(j : ℝ)) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem dyadicLevel_width (a : Level) {k j : ℕ} (hjk : j < k) :
    (dyadicLevel a k j : ℝ) - (dyadicLevel a k (j+1) : ℝ) = (1-(a : ℝ))/(k : ℝ) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hjk)
  rw [dyadicLevel_coe a hjk.le (by omega), dyadicLevel_coe a hjk (by omega)]
  push_cast
  ring

private def rowCascade {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level) (k : ℕ)
    (mass : ℕ → ℝ) : ℕ → FiniteStateField (Configuration m) → ℝ
  | 0 => SpinGlass.AT.gtStateLogPartition (rowEnergy R g 0)
  | j+1 => rowStep (rowVariance R (dyadicLevel a k (j+1)) (dyadicLevel a k j)) (mass j)
      (rowCascade R g a k mass j)

private theorem rowCascade_lipschitz {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k : ℕ) (mass : ℕ → ℝ) (hmass : ∀ j, 0 ≤ mass j) (j : ℕ) :
    LipschitzWith 1 (rowCascade R g a k mass j) := by
  induction j with
  | zero => exact finiteStateGaussianTerminal_lipschitz _
  | succ j ih => exact rowStep_lipschitz _ _ (hmass j) ih

private theorem rowCascade_contDiff {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k : ℕ) (mass : ℕ → ℝ) (hmass : ∀ j, 0 ≤ mass j) (j : ℕ) :
    ContDiff ℝ 1 (rowCascade R g a k mass j) := by
  induction j with
  | zero => exact (SpinGlass.AT.contDiff_gtStateLogPartition _).of_le (by norm_num)
  | succ j ih => exact rowStep_contDiff _ _ (rowCascade_lipschitz _ _ _ _ _ hmass _) ih

private def gridMass {m : ℕ} (R : CascadeRow m) (a : Level) (k j : ℕ) : ℝ :=
  Paper.parisiCDF R.μ (dyadicLevel a k (j+1))

private theorem gridMass_nonneg {m : ℕ} (R : CascadeRow m) (a : Level) (k j : ℕ) :
    0 ≤ gridMass R a k j := Paper.parisiCDF_nonneg _ _

private theorem gridPotential_eq_rowCascade {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a k j x =
      rowCascade R g a k (gridMass R a k) j (rowFieldEnergy m x) := by
  induction j generalizing x with
  | zero =>
    unfold gridPotential rowCascade SpinGlass.AT.gtStateLogPartition SpinGlass.AT.gtStatePartition
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [rowEnergy_eq_add R g x σ]
  | succ j ih =>
    let l := dyadicLevel a k (j+1)
    let r := dyadicLevel a k j
    let v := rowVariance R l r
    let f := rowCascade R g a k (gridMass R a k) j
    let A := gridMass R a k j
    have hf : Measurable f :=
      (rowCascade_lipschitz R g a k (gridMass R a k) (gridMass_nonneg R a k) j).continuous.measurable
    have hW : Measurable (fun (w : VectorBrownianSample m) i => Paper.canonicalBrownian (v i) (w i)) :=
      Measurable.of_eval fun i => (Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)
    have hu : ∀ w, gridPotential R g a k j (edgeField R l x w r) =
        f (rowFieldEnergy m x + rowFieldEnergy m (fun i => Paper.canonicalBrownian (v i) (w i))) := by
      intro w
      rw [ih, ← map_add]
      rfl
    change (if A = 0 then ∫ w, gridPotential R g a k j (edgeField R l x w r) ∂vectorBrownianMeasure m
      else Real.log (∫ w, Real.exp (A * gridPotential R g a k j (edgeField R l x w r)) ∂vectorBrownianMeasure m)/A) =
      rowStep v A f (rowFieldEnergy m x)
    rw [rowStep_eq_integral v A f hf, ← map_rowBrownian v]
    have h₁ : Measurable (fun u => f (rowFieldEnergy m x + rowFieldEnergy m u)) :=
      hf.comp (continuous_const.add (rowFieldEnergy m).continuous).measurable
    rw [integral_map hW.aemeasurable h₁.aestronglyMeasurable,
      integral_map hW.aemeasurable (h₁.const_mul A).exp.aestronglyMeasurable]
    simp_rw [hu]

private theorem rowVariance_sum_le {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (K : Fin m → ℝ≥0)
    (hK : ∀ i, LipschitzWith (K i) (R.clock i)) {a b : Level} (hab : a ≤ b) :
    (∑ i, (rowVariance R a b i : ℝ)) ≤ (∑ i, (K i : ℝ))*((b : ℝ)-(a : ℝ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hd := (hK i).dist_le_mul b a
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hR i hab)),
    Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))] at hd
  simpa only [rowVariance, Real.coe_toNNReal _ (sub_nonneg.mpr (hR i hab))] using hd

private def rowClockBound {m : ℕ} (K : Fin m → ℝ≥0) : ℝ :=
  ‖rowFieldEnergy m‖^2 * ∑ i, (K i : ℝ)

private theorem rowClockBound_nonneg {m : ℕ} (K : Fin m → ℝ≥0) :
    0 ≤ rowClockBound K :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => (K i).coe_nonneg)

private theorem rowStep_clock_mass_bound {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (K : Fin m → ℝ≥0)
    (hK : ∀ i, LipschitzWith (K i) (R.clock i)) {p q : Level} (hpq : p ≤ q)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : FiniteStateField (Configuration m) → ℝ} (hf : LipschitzWith 1 f)
    (hs : ContDiff ℝ 1 f) (H : FiniteStateField (Configuration m)) :
    |rowStep (rowVariance R p q) a f H - rowStep (rowVariance R p q) b f H| ≤
      rowClockBound K * ((q : ℝ)-(p : ℝ)) * |a-b| := by
  refine (rowStep_mass_bound _ a b ha hb hf hs H).trans ?_
  unfold rowClockBound
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rowVariance_sum_le R hR K hK hpq) (sq_nonneg _))
    (abs_nonneg (a-b))

private theorem rowCascade_double_bound {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hR : ∀ i, Monotone (R.clock i)) (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i))
    (a : Level) {k : ℕ} (_hk : 0 < k) (j : ℕ) (hj : j ≤ k) (H : FiniteStateField (Configuration m)) :
    |rowCascade R g a (2*k) (gridMass R a (2*k)) (2*j) H -
      rowCascade R g a k (gridMass R a k) j H| ≤
    (rowClockBound K * ((1-(a : ℝ))/(k : ℝ))) *
      (Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ (dyadicLevel a k j)) := by
  let B := rowClockBound K * ((1-(a : ℝ))/(k : ℝ))
  have hB : 0 ≤ B := mul_nonneg (rowClockBound_nonneg K)
    (div_nonneg (sub_nonneg.mpr a.property.2) (Nat.cast_nonneg _))
  induction j generalizing H with
  | zero => simp [rowCascade, dyadicLevel_zero]
  | succ j ih =>
    let l := dyadicLevel a k (j+1)
    let r := dyadicLevel a k j
    let p := dyadicLevel a (2*k) (2*j+1)
    let v := rowVariance R l p
    let u := rowVariance R p r
    let c := Paper.parisiCDF R.μ l
    let d := Paper.parisiCDF R.μ p
    let f := rowCascade R g a (2*k) (gridMass R a (2*k)) (2*j)
    let h := rowCascade R g a k (gridMass R a k) j
    have hpl : l ≤ p := by
      change dyadicLevel a k (j+1) ≤ dyadicLevel a (2*k) (2*j+1)
      rw [← dyadicLevel_double a k (j+1)]
      exact dyadicLevel_antitone _ _ (by omega)
    have hpr : p ≤ r := by
      change dyadicLevel a (2*k) (2*j+1) ≤ dyadicLevel a k j
      rw [← dyadicLevel_double a k j]
      exact dyadicLevel_antitone _ _ (by omega)
    have hcd : c ≤ d := Paper.parisiCDF_monotone _ hpl
    have hc : 0 ≤ c := Paper.parisiCDF_nonneg _ _
    have hd : 0 ≤ d := Paper.parisiCDF_nonneg _ _
    have hf : LipschitzWith 1 f :=
      rowCascade_lipschitz _ _ _ _ _ (gridMass_nonneg _ _ _) _
    have hh : LipschitzWith 1 h :=
      rowCascade_lipschitz _ _ _ _ _ (gridMass_nonneg _ _ _) _
    have hs : ContDiff ℝ 1 h := rowCascade_contDiff _ _ _ _ _ (gridMass_nonneg _ _ _) _
    have hfine : rowCascade R g a (2*k) (gridMass R a (2*k)) (2*(j+1)) =
        rowStep v c (rowStep u d f) := by
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      simp only [rowCascade, gridMass]
      rw [show 2*j+1+1 = 2*(j+1) by omega, dyadicLevel_double a k (j+1), dyadicLevel_double a k j]
    have hcoarse : rowCascade R g a k (gridMass R a k) (j+1) H =
        rowStep v c (rowStep u c h) H := by
      rw [rowStep_add _ _ _ hc hh, rowVariance_add _ hR hpl hpr]
      rfl
    rw [hfine, hcoarse]
    have hinner (X : FiniteStateField (Configuration m)) :
        |rowStep u d f X - rowStep u c h X| ≤
          B * (Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ l) := by
      have h1 := rowStep_input_bound u d hd hf hh (ih (by omega)) X
      have h2 := rowStep_clock_mass_bound R hR K hK hpr d c hd hc hh hs X
      have hart : rowClockBound K * ((r : ℝ)-(p : ℝ)) ≤ B := by
        calc
          _ ≤ rowClockBound K * ((r : ℝ)-(l : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sub_le_sub_left (show (l : ℝ) ≤ (p : ℝ) from hpl) (r : ℝ)) (rowClockBound_nonneg K)
          _ = B := by
            change rowClockBound K * ((dyadicLevel a k j : ℝ)-(dyadicLevel a k (j+1) : ℝ)) = B
            rw [dyadicLevel_width a (by omega : j < k)]
      have h2' : |rowStep u d h X - rowStep u c h X| ≤
          B * (Paper.parisiCDF R.μ r - Paper.parisiCDF R.μ l) := by
        refine h2.trans ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hcd)]
        exact mul_le_mul hart (sub_le_sub_right (Paper.parisiCDF_monotone R.μ hpr) c)
          (sub_nonneg.mpr hcd) hB
      calc
        _ ≤ |rowStep u d f X - rowStep u d h X| + |rowStep u d h X - rowStep u c h X| :=
          abs_sub_le _ _ _
        _ ≤ _ := by
          change |rowStep u d f X - rowStep u d h X| ≤
            B * (Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ r) at h1
          linarith only [h1, h2']
    exact rowStep_input_bound v c hc (rowStep_lipschitz _ _ hd hf) (rowStep_lipschitz _ _ hc hh) hinner H

private theorem gridPotential_geometric_bound {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hR : ∀ i, Monotone (R.clock i)) (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i))
    (a : Level) (x : Fin m → ℝ) (j : ℕ) :
    |gridPotential R g a (2^(j+1)) (2^(j+1)) x - gridPotential R g a (2^j) (2^j) x| ≤
      rowClockBound K * (1/2 : ℝ)^j := by
  have hk : 0 < (2 : ℕ)^j := by positivity
  have h := rowCascade_double_bound R g hR K hK a hk (2^j) le_rfl (rowFieldEnergy m x)
  simp only [← gridPotential_eq_rowCascade, ← pow_succ', dyadicLevel_end a _ hk] at h
  refine h.trans ?_
  have ha := a.property.1
  have hb := a.property.2
  have hcdf : Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ a ≤ 1 := by
    linarith [Paper.parisiCDF_le_one R.μ 1, Paper.parisiCDF_nonneg R.μ a]
  have hcdf₀ : 0 ≤ Paper.parisiCDF R.μ 1 - Paper.parisiCDF R.μ a :=
    sub_nonneg.mpr (Paper.parisiCDF_monotone R.μ hb)
  have hvar : (1-(a : ℝ))/((2 : ℕ)^j : ℝ) ≤ (1/2 : ℝ)^j := by
    simp only [div_pow, one_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using
    (mul_le_mul (mul_le_mul_of_nonneg_left hvar (rowClockBound_nonneg K)) hcdf hcdf₀
      (mul_nonneg (rowClockBound_nonneg K) (by positivity)))

private theorem tendsto_gridPotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun j : ℕ => gridPotential R g a (2^j) (2^j) x) atTop (𝓝 (rowPotential R g a x)) := by
  choose K hK using fun i => (hR.2.2.2 i).2.2
  apply CauchySeq.tendsto_limUnder
  apply cauchySeq_of_le_geometric (1/2) (rowClockBound K) (by norm_num)
  intro j
  rw [Real.dist_eq, abs_sub_comm]
  exact gridPotential_geometric_bound R g (fun i => (hR.2.2.2 i).2.1) K hK a x j

private theorem admissible_rounded {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ) :
    AdmissibleRow (M.row R n) :=
  ⟨hR.1, rounded_floor hR.2.1 M n, hR.2.2⟩

private theorem gridPotential_limit_bound {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i)) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) (j : ℕ) :
    |gridPotential R g a (2^j) (2^j) x - rowPotential R g a x| ≤
      (2*rowClockBound K)*(1/2 : ℝ)^j := by
  have ht := dist_le_of_le_geometric_of_tendsto (r := (1/2 : ℝ)) (C := rowClockBound K)
    (by norm_num) (fun l => by
      rw [Real.dist_eq, abs_sub_comm]
      exact gridPotential_geometric_bound R g (fun i => (hR.2.2.2 i).2.1) K hK a x l)
    (tendsto_gridPotential R hR g a x) j
  rw [Real.dist_eq] at ht
  convert ht using 1
  ring

private theorem rowCascade_mass_comparison {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hR : ∀ i, Monotone (R.clock i)) (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i))
    (a : Level) (k : ℕ) (c d : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (j : ℕ) (hj : j ≤ k) (H : FiniteStateField (Configuration m)) :
    |rowCascade R g a k c j H - rowCascade R g a k d j H| ≤
      (rowClockBound K * ((1-(a : ℝ))/(k : ℝ))) * ∑ i ∈ Finset.range j, |c i - d i| := by
  let B := rowClockBound K * ((1-(a : ℝ))/(k : ℝ))
  induction j generalizing H with
  | zero => simp [rowCascade]
  | succ j ih =>
    let v := rowVariance R (dyadicLevel a k (j+1)) (dyadicLevel a k j)
    let f := rowCascade R g a k c j
    let u := rowCascade R g a k d j
    change |rowStep v (c j) f H - rowStep v (d j) u H| ≤ B * ∑ i ∈ Finset.range (j+1), |c i - d i|
    have hF : LipschitzWith 1 f := rowCascade_lipschitz _ _ _ _ _ hc _
    have hU : LipschitzWith 1 u := rowCascade_lipschitz _ _ _ _ _ hd _
    have hD : ContDiff ℝ 1 u := rowCascade_contDiff _ _ _ _ _ hd _
    have h1 := rowStep_input_bound v (c j) (hc j) hF hU (ih (by omega)) H
    have h2 := rowStep_clock_mass_bound R hR K hK
      (dyadicLevel_antitone a k (show j ≤ j+1 by omega)) (c j) (d j) (hc j) (hd j) hU hD H
    rw [dyadicLevel_width a (by omega : j < k)] at h2
    rw [Finset.sum_range_succ, mul_add]
    exact (abs_sub_le _ (rowStep v (c j) u H) _).trans (add_le_add h1 h2)

private theorem continuous_rowNoise {m : ℕ} : Continuous (rowNoise (m := m)) := by
  have h (v : Fin m → ℝ≥0) :
      rowNoise v = ∑ i, (Real.sqrt (v i : ℝ)) •
        ((ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i).comp (EuclideanSpace.proj i)) := by
    ext z i
    rw [rowNoise_apply]
    simp [ContinuousLinearMap.single_apply, Pi.single_apply]
  change Continuous (fun v => rowNoise v)
  simp_rw [h]
  exact continuous_finsetSum _ (fun i _ =>
    (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_apply i))).smul continuous_const)

private theorem continuous_dyadicLevel (k j : ℕ) : Continuous (fun a => dyadicLevel a k j) := by
  unfold dyadicLevel
  exact continuous_projIcc.comp (by fun_prop)

private theorem continuous_rowCascade_fixedMass {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hR : ∀ i, Continuous (R.clock i)) (k : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (j : ℕ) :
    Continuous (fun z : Level × FiniteStateField (Configuration m) => rowCascade R g z.1 k c j z.2) := by
  induction j with
  | zero => exact (SpinGlass.AT.contDiff_gtStateLogPartition _).continuous.comp continuous_snd
  | succ j ih =>
    have hvar : Continuous (fun a => rowVariance R (dyadicLevel a k (j+1)) (dyadicLevel a k j)) := by
      apply continuous_pi
      intro i
      exact continuous_real_toNNReal.comp
        (((hR i).comp (continuous_dyadicLevel k j)).sub ((hR i).comp (continuous_dyadicLevel k (j+1))))
    have hL : Continuous (fun z : Level × FiniteStateField (Configuration m) =>
        (rowFieldEnergy m).comp (rowNoise (rowVariance R (dyadicLevel z.1 k (j+1)) (dyadicLevel z.1 k j)))) :=
      continuous_const.clm_comp (continuous_rowNoise.comp (hvar.comp continuous_fst))
    exact continuous_finiteStateGaussianStep_family (c j)
      (fun z : Level × FiniteStateField (Configuration m) => rowCascade R g z.1 k c j)
      (ih.comp (continuous_fst.fst.prodMk continuous_snd))
      1 (fun z => rowCascade_lipschitz R g z.1 k c hc j) _ hL _ continuous_snd

private theorem rowCascade_rounded_fixedMass {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ) (a : Level) (k : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    rowCascade (M.row R n) g a k c j = rowCascade R g a k c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rowCascade, ih]
    rfl

private theorem parisiCDF_map_order {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ)
    (μ : Paper.ParisiMeasure) (l r t : ℝ)
    (hlo : ∀ z : Level, (z : ℝ) ≤ l → (M.round n z : ℝ) ≤ r)
    (hhi : ∀ z : Level, (M.round n z : ℝ) ≤ r → (z : ℝ) ≤ t) :
    Paper.parisiCDF μ l ≤ Paper.parisiCDF (μ.map (M.round n)) r ∧
      Paper.parisiCDF (μ.map (M.round n)) r ≤ Paper.parisiCDF μ t := by
  have hm : MeasurableSet {z : Level | (z : ℝ) ≤ r} := measurable_subtype_coe measurableSet_Iic
  unfold Paper.parisiCDF
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n) hm]
  exact ⟨ENNReal.toReal_mono (measure_ne_top (μ : Measure Level) _) (measure_mono hlo),
    ENNReal.toReal_mono (measure_ne_top (μ : Measure Level) _) (measure_mono hhi)⟩

private theorem eventually_rounded_mass_sum {m : ℕ} (R : CascadeRow m)
    {fixed : Set Level} (M : RetainedMesh fixed) (a : Level) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, (∑ j ∈ Finset.range k,
      |gridMass (M.row R n) (M.round n a) k j - gridMass R a k j|) ≤ 2 := by
  by_cases ha : a = 1
  · subst a
    have hμ (μ : Paper.ParisiMeasure) : Paper.parisiCDF μ 1 = 1 := by
      unfold Paper.parisiCDF
      rw [show {z : Level | (z : ℝ) ≤ 1} = univ by ext z; simp [z.property.2]]
      simp
    exact .of_forall fun n => by
      simp [gridMass, dyadicLevel, M.one, RetainedMesh.row, hμ]
  let q := fun j : ℕ => 1 - (1 - (a : ℝ)) * (j : ℝ) / (k : ℝ)
  let δ := (1 - (a : ℝ)) / (k : ℝ)
  have hδ : 0 < δ := div_pos
    (sub_pos.mpr (lt_of_le_of_ne a.property.2 (fun h => ha (Subtype.ext h)))) (by exact_mod_cast hk)
  have hq (j : ℕ) : q j - q (j+1) = δ := by dsimp [δ,q]; push_cast; ring
  have hqle (j : ℕ) : q (j+1) ≤ q j := sub_nonneg.mp ((hq j).trans_ge hδ.le)
  let A := fun j => Paper.parisiCDF R.μ (q j)
  have hA (j : ℕ) : A (j+1) ≤ A j := Paper.parisiCDF_monotone _ (hqle j)
  filter_upwards [M.uniform (δ/3) (by positivity)] with n hn
  have hdiff (j : ℕ) (hj : j < k) :
      |gridMass (M.row R n) (M.round n a) k j - gridMass R a k j| ≤ A j - A (j+2) := by
    have hjk : j+1 ≤ k := by omega
    let r := (dyadicLevel (M.round n a) k (j+1) : ℝ)
    have hr : |r - q (j+1)| ≤ δ/3 := by
      dsimp only [r, q]
      rw [dyadicLevel_coe _ hjk hk,
        show 1 - (1 - (M.round n a : ℝ)) * ((j+1 : ℕ) : ℝ) / (k : ℝ) -
          (1 - (1-(a : ℝ)) * ((j+1 : ℕ) : ℝ)/(k : ℝ)) =
          ((M.round n a : ℝ)-(a : ℝ))*((j+1 : ℕ) : ℝ)/(k : ℝ) by ring]
      simp only [abs_div, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ ((j+1 : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg _)]
      calc
        _ ≤ |(M.round n a : ℝ) - (a : ℝ)| * (k : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hjk) (abs_nonneg _))
            (Nat.cast_nonneg _)
        _ = |(M.round n a : ℝ) - (a : ℝ)| := mul_div_cancel_right₀ _ (by exact_mod_cast hk.ne')
        _ ≤ δ/3 := hn a
    have hord := parisiCDF_map_order M n R.μ (q (j+2)) r (q j) (fun z hz => by
      linarith only [hz, (abs_le.mp (hn z)).2, (abs_le.mp hr).1, hq (j+1), hδ]) (fun z hz => by
      linarith only [hz, (abs_le.mp (hn z)).1, (abs_le.mp hr).2, hq j, hδ])
    have hval : gridMass R a k j = A (j+1) := by
      unfold gridMass A
      rw [dyadicLevel_coe a hjk hk]
    rw [hval]
    change |Paper.parisiCDF (R.μ.map (M.round n)) r - A (j+1)| ≤ A j - A (j+2)
    apply abs_le.mpr
    exact ⟨by linarith only [hord.1, hA j], by linarith only [hord.2, hA (j+1)]⟩
  calc
    _ ≤ ∑ j ∈ Finset.range k, (A j - A (j+2)) :=
      Finset.sum_le_sum (fun j hj => hdiff j (Finset.mem_range.mp hj))
    _ = (A 0 + A 1) - (A k + A (k+1)) := by
      simp_rw [show ∀ j, A j - A (j+2) = (A j + A (j+1)) - (A (j+1) + A (j+1+1)) by
        intro j; ring, Finset.sum_range_sub']
    _ ≤ 2 := by
      linarith [Paper.parisiCDF_le_one R.μ (q 0), Paper.parisiCDF_le_one R.μ (q 1),
        Paper.parisiCDF_nonneg R.μ (q k), Paper.parisiCDF_nonneg R.μ (q (k+1))]

private theorem tendsto_rowPotential_rounded {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) (a : Level)
    {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun n => rowPotential (M.row R n) g (M.round n a) (xj n)) atTop
      (𝓝 (rowPotential R g a x)) := by
  choose K hK using fun i => (hR.2.2.2 i).2.2
  have hMono (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  have hCl (i : Fin m) : Continuous (R.clock i) := (hK i).continuous
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E := fun j : ℕ => (2*rowClockBound K)*(1/2 : ℝ)^j
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ)<1)).const_mul (2*rowClockBound K)
  obtain ⟨j, hj⟩ := (hE.eventually_lt_const (show 0 < ε/4 by positivity)).exists
  let k := (2 : ℕ)^j
  have hk : 0 < k := by dsimp [k]; positivity
  have heq : (2*rowClockBound K)/(k : ℝ) = E j := by
    unfold E k
    simp [div_eq_mul_inv]
  let c := gridMass R a k
  let V := gridPotential R g a k k x
  let U := rowPotential R g a x
  let Vj := fun n => gridPotential (M.row R n) g (M.round n a) k k (xj n)
  let Uj := fun n => rowPotential (M.row R n) g (M.round n a) (xj n)
  let Wj := fun n => rowCascade R g (M.round n a) k c k (rowFieldEnergy m (xj n))
  have hW : Tendsto Wj atTop (𝓝 V) := by
    unfold Wj V
    rw [gridPotential_eq_rowCascade R g a k k x]
    exact ((continuous_rowCascade_fixedMass R g hCl k c (gridMass_nonneg R a k) k).tendsto _).comp
      ((tendsto_rounded M a).prodMk_nhds (((rowFieldEnergy m).continuous.tendsto x).comp hx))
  filter_upwards [(Metric.tendsto_nhds.mp hW) (ε/4) (by positivity),
    eventually_rounded_mass_sum R M a hk] with n hn hmass
  have hΔ : |Vj n - Wj n| ≤ E j := by
    unfold Vj Wj
    rw [gridPotential_eq_rowCascade, rowCascade_rounded_fixedMass]
    refine (rowCascade_mass_comparison R g hMono K hK (M.round n a) k
      (gridMass (M.row R n) (M.round n a) k) c (gridMass_nonneg _ _ _) (gridMass_nonneg _ _ _)
      k le_rfl _).trans ?_
    have hw : 0 ≤ (1-(M.round n a : ℝ))/(k : ℝ) :=
      div_nonneg (sub_nonneg.mpr (M.round n a).property.2) (Nat.cast_nonneg _)
    have hw' : (1-(M.round n a : ℝ))/(k : ℝ) ≤ 1/(k : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_self _ (M.round n a).property.1) (Nat.cast_nonneg _)
    rw [← heq]
    calc
      _ ≤ (rowClockBound K * ((1-(M.round n a : ℝ))/(k : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg (rowClockBound_nonneg K) hw)
      _ ≤ (rowClockBound K * (1/(k : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (rowClockBound_nonneg K)) (by norm_num)
      _ = _ := by ring
  have hL : |Uj n - Vj n| ≤ E j := by
    rw [abs_sub_comm]
    exact gridPotential_limit_bound (M.row R n) (admissible_rounded R hR M n) K hK g
      (M.round n a) (xj n) j
  have hR' : |V - U| ≤ E j := gridPotential_limit_bound R hR K hK g a x j
  rw [Real.dist_eq] at hn ⊢
  change |Uj n - U| < ε
  calc
    _ ≤ |Uj n - Vj n| + (|Vj n - Wj n| + (|Wj n - V| + |V - U|)) := by
      linarith only [abs_sub_le (Uj n) (Vj n) U, abs_sub_le (Vj n) (Wj n) U,
        abs_sub_le (Wj n) V U]
    _ < ε := by linarith only [hL, hΔ, hn, hR', hj]

private theorem measurable_edgeField_param {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) {A : Type*} [MeasurableSpace A]
    {a b : A → Level} {x : A → Fin m → ℝ} {w : A → VectorBrownianSample m}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => edgeField R (a p) (x p) (w p) (b p)) := by
  have hB : Measurable (Function.uncurry Paper.canonicalBrownian) :=
    measurable_uncurry_of_continuous_of_measurable
      Paper.continuous_canonicalBrownian Paper.measurable_canonicalBrownian
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp hx).add (hB.comp
    ((measurable_real_toNNReal.comp (((hc i).comp hb).sub ((hc i).comp ha))).prodMk
      ((measurable_pi_apply i).comp hw)))

private theorem continuous_rowEnergy {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Continuous (fun p : Couplings m × (Fin m → ℝ) => rowEnergy R p.1 p.2 σ) := by
  unfold rowEnergy
  fun_prop

private theorem measurable_rowEnergy_joint {m : ℕ} (R : CascadeRow m) :
    Measurable (fun p : (Couplings m × (Fin m → ℝ)) × Configuration m => rowEnergy R p.1.1 p.1.2 p.2) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact (continuous_rowEnergy R σ).measurable

private theorem measurable_gridPotential {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i))
    (k j : ℕ) :
    Measurable (fun p : Couplings m × Level × (Fin m → ℝ) => gridPotential R p.1 p.2.1 k j p.2.2) := by
  induction j with
  | zero =>
    simp only [gridPotential]
    refine Measurable.log (Finset.measurable_sum _ (fun σ _ => ?_))
    exact ((continuous_rowEnergy R σ).measurable.comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd))).exp
  | succ j ih =>
    let A := Couplings m × Level × (Fin m → ℝ)
    let l := fun p : A => dyadicLevel p.2.1 k (j+1)
    let r := fun p : A => dyadicLevel p.2.1 k j
    have hl : Measurable l := (continuous_dyadicLevel _ _).measurable.comp (measurable_fst.comp measurable_snd)
    have hr : Measurable r := (continuous_dyadicLevel _ _).measurable.comp (measurable_fst.comp measurable_snd)
    let b := fun p : A => Paper.parisiCDF R.μ (l p)
    have hb : Measurable b := (Paper.parisiCDF_measurable R.μ).comp (measurable_subtype_coe.comp hl)
    let f := fun p : A × VectorBrownianSample m =>
      gridPotential R p.1.1 p.1.2.1 k j (edgeField R (l p.1) p.1.2.2 p.2 (r p.1))
    have hf : Measurable f := ih.comp (((measurable_fst.comp measurable_fst)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_edgeField_param R hc (hl.comp measurable_fst) (hr.comp measurable_fst)
          (measurable_snd.comp (measurable_snd.comp measurable_fst)) measurable_snd)))
    have he : Measurable (fun p : A × VectorBrownianSample m => Real.exp (b p.1 * f p)) :=
      ((hb.comp measurable_fst).mul hf).exp
    change Measurable (fun p : A => if b p = 0 then ∫ w, f (p,w) ∂vectorBrownianMeasure m else
      Real.log (∫ w, Real.exp (b p * f (p,w)) ∂vectorBrownianMeasure m) / b p)
    exact Measurable.ite (measurableSet_eq_fun hb measurable_const)
      (hf.stronglyMeasurable.integral_prod_right' (ν := vectorBrownianMeasure m)).measurable
      ((he.stronglyMeasurable.integral_prod_right' (ν := vectorBrownianMeasure m)).measurable.log.div hb)

private theorem row_clock_measurable {m : ℕ} {R : CascadeRow m} (hR : AdmissibleRow R) (i : Fin m) :
    Measurable (R.clock i) := by
  obtain ⟨C, hC⟩ := (hR.2.2.2 i).2.2
  exact hC.continuous.measurable

private theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Measurable (fun p : Couplings m × Level × (Fin m → ℝ) => rowPotential R p.1 p.2.1 p.2.2) := by
  apply measurable_of_tendsto_metrizable (fun j => measurable_gridPotential R (row_clock_measurable hR) (2^j) (2^j))
  exact tendsto_pi_nhds.mpr (fun p => tendsto_gridPotential R hR p.1 p.2.1 p.2.2)

private def rowBondLinear {m : ℕ} (R : CascadeRow m) : Couplings m →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g => WithLp.toLp 2 (fun σ =>
      ∑ e : Edge m, (Real.sqrt (R.bondVar e) * Paper.spinSign (σ e.val.1) *
        Paper.spinSign (σ e.val.2)) * g e)
    map_add' := by
      intro g u
      ext σ
      simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c g
      ext σ
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      change (∑ e : Edge m, _ * (c * g e)) = c * ∑ e : Edge m, _ * g e
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring) }

private theorem rowBondLinear_add {m : ℕ} (R : CascadeRow m) (g : Couplings m) (σ : Configuration m) :
    rowEnergy R g 0 σ = rowEnergy R 0 0 σ + rowBondLinear R g σ := by
  have hb : rowBondLinear R g σ = ∑ e : Edge m,
      (Real.sqrt (R.bondVar e) * Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) * g e := rfl
  rw [hb]
  simp only [rowEnergy, Pi.zero_apply, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem rowTerminal_bound {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (H : FiniteStateField (Configuration m)) :
    |SpinGlass.AT.gtStateLogPartition (rowEnergy R g 0) H| ≤
      |SpinGlass.AT.gtStateLogPartition (rowEnergy R 0 0) 0| + (‖H‖ + ‖rowBondLinear R‖ * ‖g‖) := by
  have h : SpinGlass.AT.gtStateLogPartition (rowEnergy R g 0) H =
      SpinGlass.AT.gtStateLogPartition (rowEnergy R 0 0) (H + rowBondLinear R g) := by
    unfold SpinGlass.AT.gtStateLogPartition SpinGlass.AT.gtStatePartition
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    simp only [rowBondLinear_add R g σ, PiLp.add_apply]
    congr 1
    ring
  rw [h]
  let f := SpinGlass.AT.gtStateLogPartition (rowEnergy R 0 0)
  have hf := (finiteStateGaussianTerminal_lipschitz (rowEnergy R 0 0)).norm_sub_le (H + rowBondLinear R g) 0
  simp only [Real.norm_eq_abs, sub_zero, NNReal.coe_one, one_mul] at hf
  have htri := abs_sub_le (f (H + rowBondLinear R g)) (f 0) 0
  simp only [sub_zero] at htri
  have hg := (norm_add_le H (rowBondLinear R g)).trans
    (add_le_add_right ((rowBondLinear R).le_opNorm g) ‖H‖)
  linarith only [htri, hf, hg]

private def rowPotentialConst {m : ℕ} (R : CascadeRow m) (K : Fin m → ℝ≥0) : ℝ :=
  3 * rowClockBound K +
    |SpinGlass.AT.gtStateLogPartition (rowEnergy R 0 0) 0| +
    (‖rowFieldEnergy m‖ * Real.sqrt (∑ i, (K i : ℝ))) *
      (∫ z, ‖z‖ ∂stdGaussian (Field m))

private theorem rowPotentialConst_nonneg {m : ℕ} (R : CascadeRow m) (K : Fin m → ℝ≥0) :
    0 ≤ rowPotentialConst R K := by
  unfold rowPotentialConst
  have : 0 ≤ ∫ z, ‖z‖ ∂stdGaussian (Field m) := integral_nonneg fun _ => norm_nonneg _
  positivity [rowClockBound_nonneg K]

private theorem rowPotential_abs_bound {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i))
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    |rowPotential R g a x| ≤ rowPotentialConst R K + ‖rowBondLinear R‖ * ‖g‖ + ‖rowFieldEnergy m‖ * ‖x‖ := by
  let H := rowFieldEnergy m x
  let v := rowVariance R a 1
  let A := (rowFieldEnergy m).comp (rowNoise v)
  let f := SpinGlass.AT.gtStateLogPartition (rowEnergy R g 0)
  let G := gridPotential R g a 1 1 x
  have hG : G = rowStep v (Paper.parisiCDF R.μ a) f H := by
    unfold G
    rw [gridPotential_eq_rowCascade, rowCascade, gridMass, dyadicLevel_zero, dyadicLevel_end a 1 one_pos]
    rfl
  have hf : LipschitzWith 1 f := finiteStateGaussianTerminal_lipschitz _
  have hF := rowTerminal_bound R g H
  have hL : |rowPotential R g a x - G| ≤ 2*rowClockBound K := by
    rw [abs_sub_comm]
    simpa only [pow_zero, mul_one] using gridPotential_limit_bound R hR K hK g a x 0
  have hB : |G - rowStep v 0 f H| ≤ rowClockBound K := by
    rw [hG]
    have h := rowStep_clock_mass_bound R (fun i => (hR.2.2.2 i).2.1) K hK
      (show a ≤ 1 from a.property.2) (Paper.parisiCDF R.μ a) 0 (Paper.parisiCDF_nonneg _ _) le_rfl
      hf ((SpinGlass.AT.contDiff_gtStateLogPartition _).of_le (by norm_num)) H
    have hc : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
    apply h.trans
    rw [sub_zero, abs_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    calc
      _ ≤ rowClockBound K * (1-(a : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (Paper.parisiCDF_le_one _ _) (mul_nonneg (rowClockBound_nonneg K) hc)
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (sub_le_self 1 a.property.1) (rowClockBound_nonneg K)
  have hA : ‖A‖ ≤ ‖rowFieldEnergy m‖ * Real.sqrt (∑ i, (K i : ℝ)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (rowNoise_norm_le v).trans (Real.sqrt_le_sqrt ?_)
    refine (rowVariance_sum_le R (fun i => (hR.2.2.2 i).2.1) K hK (a := a) (b := 1) a.property.2).trans ?_
    exact mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => (K i).coe_nonneg)
      (sub_le_self _ a.property.1)
  have hstep : |rowStep v 0 f H - f H| ≤ ‖A‖ * (∫ z, ‖z‖ ∂stdGaussian (Field m)) := by
    have hi := integrable_finiteStateGaussian_lipschitz f hf A H
    have hn := (IsGaussian.integrable_id (μ := stdGaussian (Field m))).norm
    have he : rowStep v 0 f H = ∫ z, f (H+A z) ∂stdGaussian (Field m) := by
      unfold rowStep finiteStateGaussianStep OverlapPaper.sourceLogAverage
      simp [A]
    have hconst : (∫ _ : Field m, f H ∂stdGaussian (Field m)) = f H := by simp
    calc
      _ = ‖∫ z, f (H+A z) - f H ∂stdGaussian (Field m)‖ := by
        rw [he, integral_sub hi (integrable_const _), hconst, Real.norm_eq_abs]
      _ ≤ _ := ?_
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hi.sub (integrable_const _)).norm (hn.const_mul _) (fun z => ?_))
    have h := hf.norm_sub_le (H+A z) H
    simp only [NNReal.coe_one, one_mul, add_sub_cancel_left] at h
    exact h.trans (A.le_opNorm z)
  have hnorm : 0 ≤ ∫ z, ‖z‖ ∂stdGaussian (Field m) := integral_nonneg fun _ => norm_nonneg _
  have he := hstep.trans (mul_le_mul_of_nonneg_right hA hnorm)
  have ht₁ := abs_sub_le (rowPotential R g a x) G 0
  have ht₂ := abs_sub_le G (rowStep v 0 f H) 0
  have ht₃ := abs_sub_le (rowStep v 0 f H) (f H) 0
  simp only [sub_zero] at ht₁ ht₂ ht₃
  change |f H| ≤ _ at hF
  unfold rowPotentialConst
  linarith only [hL, hB, he, hF, (rowFieldEnergy m).le_opNorm x, ht₁, ht₂, ht₃]

private theorem integrable_exp_couplingNorm (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun g : Couplings m => Real.exp (A * ‖g‖)) (couplingLaw m) := by
  have h : Integrable (fun g : Couplings m => ∏ e : Edge m, Real.exp (A * ‖g e‖)) (couplingLaw m) :=
    Integrable.fintype_prod (fun _ => integrable_exp_mul_norm_gaussian (gaussianReal 0 1) A)
  simp_rw [← Real.exp_sum, ← Finset.mul_sum] at h
  apply h.mono' (by fun_prop)
  exact .of_forall fun g => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ hA)
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

private theorem measurable_rootExp {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Measurable (fun g => Real.exp (R.s * rowPotential R g 0 0)) := by
  have hm : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  exact (((measurable_rowPotential R hR).comp hm).const_mul R.s).exp

private theorem rootExp_le {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i)) (g : Couplings m) :
    Real.exp (R.s * rowPotential R g 0 0) ≤ Real.exp (rowPotentialConst R K + ‖rowBondLinear R‖ * ‖g‖) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |R.s * rowPotential R g 0 0| := le_abs_self _
    _ = R.s * |rowPotential R g 0 0| := by rw [abs_mul, abs_of_nonneg hR.1.1.le]
    _ ≤ |rowPotential R g 0 0| := mul_le_of_le_one_left (abs_nonneg _) hR.1.2.le
    _ ≤ _ := by simpa only [norm_zero, mul_zero, add_zero] using rowPotential_abs_bound R hR K hK g 0 0

private theorem integrable_rootEnvelope {m : ℕ} (R : CascadeRow m) (K : Fin m → ℝ≥0) :
    Integrable (fun g => Real.exp (rowPotentialConst R K + ‖rowBondLinear R‖ * ‖g‖)) (couplingLaw m) := by
  simp only [Real.exp_add]
  exact (integrable_exp_couplingNorm m (norm_nonneg (rowBondLinear R))).const_mul _

private theorem rootNormalizer_pos {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    0 < rootNormalizer R := by
  choose K hK using fun i => (hR.2.2.2 i).2.2
  apply integral_exp_pos
  apply (integrable_rootEnvelope R K).mono' (measurable_rootExp R hR).aestronglyMeasurable
  exact .of_forall fun g => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact rootExp_le R hR K hK g

private theorem tendsto_rootNormalizer_rounded {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) :
    Tendsto (fun n => rootNormalizer (M.row R n)) atTop (𝓝 (rootNormalizer R)) := by
  choose K hK using fun i => (hR.2.2.2 i).2.2
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun g => Real.exp (rowPotentialConst R K + ‖rowBondLinear R‖ * ‖g‖))
  · exact .of_forall fun n => (measurable_rootExp _ (admissible_rounded R hR M n)).aestronglyMeasurable
  · exact .of_forall fun n => .of_forall fun g => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact rootExp_le (M.row R n) (admissible_rounded R hR M n) K hK g
  · exact integrable_rootEnvelope R K
  · exact .of_forall fun g => by
      have h := tendsto_rowPotential_rounded R hR M g 0 (tendsto_const_nhds (x := (0 : Fin m → ℝ)))
      simp only [M.zero] at h
      exact (Real.continuous_exp.tendsto _).comp (h.const_mul R.s)

private def clockLine (T : ℝ≥0) : C(Icc (0 : ℝ) 1, ℝ≥0) :=
  ⟨fun q => T * (q : ℝ).toNNReal, continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)⟩

private def rowPathSize (T : ℝ≥0) (w : Paper.BrownianSample) : ℝ :=
  ‖clockBrownianPath (clockLine T) w‖

private theorem rowPathSize_nonneg (T : ℝ≥0) (w : Paper.BrownianSample) : 0 ≤ rowPathSize T w :=
  norm_nonneg _

private theorem integrable_exp_rowPathSize (T : ℝ≥0) (hT : 0 < T) (A : ℝ) :
    Integrable (fun w => Real.exp (A * rowPathSize T w)) Paper.canonicalBrownianMeasure := by
  let b := Real.sqrt (T : ℝ)
  have hb : 0 < b := Real.sqrt_pos.mpr (show (0 : ℝ) < T from hT)
  have hsq : (b^2).toNNReal = T := by rw [Real.sq_sqrt T.coe_nonneg, Real.toNNReal_coe]
  have he (w : Paper.BrownianSample) :
      rescaledClockBrownianPath b (clockLine T) w = b • Paper.canonicalBrownianPath w := by
    ext q
    change b * Paper.canonicalBrownian (T * (q : ℝ).toNNReal / (b^2).toNNReal) w =
      b * Paper.canonicalBrownian (q : ℝ).toNNReal w
    rw [hsq, mul_div_cancel_left₀ _ hT.ne']
  let f : C(Icc (0 : ℝ) 1, ℝ) → ℝ := fun p => Real.exp (A*‖p‖)
  have hf : Measurable f := (measurable_norm.const_mul A).exp
  have hlaw := clockBrownianPath_rescaling_law b hb.ne' (clockLine T)
  change Integrable (f ∘ clockBrownianPath (clockLine T)) _
  rw [← integrable_map_measure hf.aestronglyMeasurable (measurable_clockBrownianPath _).aemeasurable,
    hlaw, integrable_map_measure hf.aestronglyMeasurable (measurable_rescaledClockBrownianPath _ _).aemeasurable]
  change Integrable (fun w => Real.exp (A * ‖rescaledClockBrownianPath b (clockLine T) w‖)) _
  simp_rw [he, norm_smul, Real.norm_of_nonneg hb.le, ← mul_assoc]
  exact integrable_exp_norm_canonicalBrownianPath (A*b)

private theorem canonicalBrownian_le_pathSize (T : ℝ≥0) (hT : 0 < T) {t : ℝ≥0} (ht : t ≤ T)
    (w : Paper.BrownianSample) : ‖Paper.canonicalBrownian t w‖ ≤ rowPathSize T w := by
  let q : Icc (0 : ℝ) 1 :=
    ⟨(t : ℝ)/(T : ℝ), ⟨by positivity, (div_le_one (show (0 : ℝ) < T from hT)).mpr ht⟩⟩
  have h := (clockBrownianPath (clockLine T) w).norm_coe_le_norm q
  change ‖Paper.canonicalBrownian (T * (((t : ℝ)/(T : ℝ))).toNNReal) w‖ ≤ rowPathSize T w at h
  rwa [Real.toNNReal_div, Real.toNNReal_coe, Real.toNNReal_coe, mul_div_cancel₀ _ hT.ne'] at h
  exact t.coe_nonneg

private def rowHorizon {m : ℕ} (R : CascadeRow m) : ℝ≥0 := 1 + ∑ i, (R.clock i 1).toNNReal

private theorem rowHorizon_pos {m : ℕ} (R : CascadeRow m) : 0 < rowHorizon R := by
  unfold rowHorizon
  positivity

private def rowNoiseSize {m : ℕ} (R : CascadeRow m) (w : VectorBrownianSample m) : ℝ :=
  ∑ i, rowPathSize (rowHorizon R) (w i)

private theorem rowNoiseSize_nonneg {m : ℕ} (R : CascadeRow m) (w : VectorBrownianSample m) :
    0 ≤ rowNoiseSize R w := Finset.sum_nonneg fun i _ => rowPathSize_nonneg _ (w i)

private theorem integrable_exp_rowNoiseSize {m : ℕ} (R : CascadeRow m) (A : ℝ) :
    Integrable (fun w => Real.exp (A * rowNoiseSize R w)) (vectorBrownianMeasure m) := by
  unfold rowNoiseSize
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod (fun _ => integrable_exp_rowPathSize _ (rowHorizon_pos R) A)

private theorem norm_edgeField_le {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    ‖edgeField R a x w b‖ ≤ ‖x‖ + rowNoiseSize R w := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (rowNoiseSize_nonneg _ _))]
  intro i
  have ha : 0 ≤ R.clock i a := by
    rw [← (hR.2.2.2 i).1]
    exact (hR.2.2.2 i).2.1 a.property.1
  have htime : rowVariance R a b i ≤ rowHorizon R := by
    unfold rowVariance rowHorizon
    exact (Real.toNNReal_mono ((sub_le_self _ ha).trans ((hR.2.2.2 i).2.1 b.property.2))).trans
      ((Finset.single_le_sum (fun j _ => show 0 ≤ (R.clock j 1).toNNReal from zero_le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
  exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm x i)
    ((canonicalBrownian_le_pathSize _ (rowHorizon_pos R) htime (w i)).trans
      (Finset.single_le_sum (fun j _ => rowPathSize_nonneg _ (w j)) (Finset.mem_univ i))))

private theorem measurable_edgePotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) {A : Type*} [MeasurableSpace A]
    {g : A → Couplings m} {x : A → Fin m → ℝ} {w : A → VectorBrownianSample m} {q : A → Level}
    (hg : Measurable g) (hx : Measurable x) (hw : Measurable w) (hq : Measurable q) :
    Measurable (fun p => rowPotential R (g p) (q p) (edgeField R a (x p) (w p) (q p))) := by
  have he : Measurable (fun p => edgeField R a (x p) (w p) (q p)) :=
    measurable_edgeField_param R (row_clock_measurable hR) measurable_const hq hx hw
  have hh : Measurable (fun p => (g p, q p, edgeField R a (x p) (w p) (q p))) :=
    hg.prodMk (hq.prodMk he)
  exact (measurable_rowPotential R hR).comp hh

private theorem measurable_edgeLogWeight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) {A : Type*} [MeasurableSpace A]
    {g : A → Couplings m} {x : A → Fin m → ℝ} {w : A → VectorBrownianSample m}
    (hg : Measurable g) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => edgeLogWeight R (g p) a b (x p) (w p)) := by
  by_cases h : a = b
  · simp [edgeLogWeight, h]
  simp only [edgeLogWeight, ite_eq_right h]
  have hb := (measurable_edgePotential R hR a hg hx hw (q := fun _ => b) measurable_const).const_mul
    ((R.μ : Measure Level).real (Iio b))
  have ha := ((measurable_rowPotential R hR).comp
    (hg.prodMk ((measurable_const (a := a)).prodMk hx))).const_mul
    (Paper.parisiCDF R.μ a)
  have hU := measurable_edgePotential R hR a (hg.comp measurable_fst) (hx.comp measurable_fst)
    (hw.comp measurable_fst) measurable_snd
  exact (hb.sub ha).sub ((hU.stronglyMeasurable.integral_prod_right'
    (ν := (parisiFreeMeasure R.μ R.s).restrict (Ioo a b))).measurable)

private def rowGrowth {m : ℕ} (R : CascadeRow m) (K : Fin m → ℝ≥0) : ℝ :=
  rowPotentialConst R K + ‖rowBondLinear R‖ + ‖rowFieldEnergy m‖

private theorem rowGrowth_nonneg {m : ℕ} (R : CascadeRow m) (K : Fin m → ℝ≥0) :
    0 ≤ rowGrowth R K := by unfold rowGrowth; positivity [rowPotentialConst_nonneg R K]

private theorem edgeLogWeight_abs_le {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i))
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    |edgeLogWeight R g a b x w| ≤ 3 * rowGrowth R K * (1 + ‖g‖ + ‖x‖ + rowNoiseSize R w) := by
  let A := rowGrowth R K
  let B := 1 + ‖g‖ + ‖x‖ + rowNoiseSize R w
  have hA : 0 ≤ A := rowGrowth_nonneg R K
  have hB : 0 ≤ B := by dsimp [B]; positivity [rowNoiseSize_nonneg R w]
  by_cases hab : a = b
  · simp only [edgeLogWeight, ite_eq_left hab, abs_zero]
    positivity
  have hu (q : Level) : |rowPotential R g q (edgeField R a x w q)| ≤ A*B := by
    have h := rowPotential_abs_bound R hR K hK g q (edgeField R a x w q)
    have hX := norm_edgeField_le R hR a q x w
    refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hX (norm_nonneg (rowFieldEnergy m)))).trans ?_)
    dsimp [A, rowGrowth, B]
    nlinarith [rowPotentialConst_nonneg R K, norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy m),
      norm_nonneg g, norm_nonneg x, rowNoiseSize_nonneg R w]
  have hx : |rowPotential R g a x| ≤ A*B := by
    have h := rowPotential_abs_bound R hR K hK g a x
    refine h.trans ?_
    dsimp [A, rowGrowth, B]
    nlinarith [rowPotentialConst_nonneg R K, norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy m),
      norm_nonneg g, norm_nonneg x, rowNoiseSize_nonneg R w]
  let μ : Measure Level := parisiFreeMeasure R.μ R.s
  have hμ : μ.real (Ioo a b) ≤ 1 := by
    refine (measureReal_mono (subset_univ (Ioo a b))).trans ?_
    rw [Measure.real, show μ univ = ENNReal.ofReal (1-R.s) from parisiFreeMeasure_univ _ _,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hR.1.2.le)]
    linarith [hR.1.1.le]
  have hI : |∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q) ∂μ| ≤ A*B := by
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict (Ioo a b))
      (C := A*B) (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hu q)
    rw [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] at h
    exact h.trans (by simpa only [mul_one, Measure.real] using
      mul_le_mul_of_nonneg_left hμ (mul_nonneg hA hB))
  have hleft (q : Level) : (R.μ : Measure Level).real (Iio q) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h₁ : |(R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b)| ≤ A*B := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hleft b)).trans (hu b)
  have h₂ : |Paper.parisiCDF R.μ a * rowPotential R g a x| ≤ A*B := by
    rw [abs_mul, abs_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans hx
  unfold edgeLogWeight
  rw [ite_eq_right hab]
  have h₃ := abs_sub ((R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b))
    (Paper.parisiCDF R.μ a * rowPotential R g a x)
  exact (abs_sub _ _).trans (by dsimp only [A, B] at h₁ h₂ hI; linarith only [h₁, h₂, hI, h₃])

private theorem tendsto_edgeLogWeight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) {a b : Level}
    (hab : a ≤ b) (w : VectorBrownianSample m) {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ}
    (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun n => edgeLogWeight (M.row R n) g (M.round n a) (M.round n b) (xj n) w)
      atTop (𝓝 (edgeLogWeight R g a b x w)) := by
  refine tendsto_edgeLogWeight_rounded R hR M g a b w hx hab
    (by intro q y yj hy; exact tendsto_rowPotential_rounded R hR M g q hy) (fun n => ?_) ?_
  · exact measurable_edgePotential (M.row R n) (admissible_rounded R hR M n) (M.round n a)
      measurable_const measurable_const measurable_const measurable_id
  · choose K hK using fun i => (hR.2.2.2 i).2.2
    refine ⟨rowPotentialConst R K + ‖rowBondLinear R‖ * ‖g‖ +
      ‖rowFieldEnergy m‖ * (‖x‖+1+rowNoiseSize R w), ?_, ?_⟩
    · positivity [rowPotentialConst_nonneg R K, rowNoiseSize_nonneg R w]
    · filter_upwards [hx.norm.eventually_lt_const (show ‖x‖ < ‖x‖+1 by linarith)] with n hn r
      have h := rowPotential_abs_bound (M.row R n) (admissible_rounded R hR M n) K hK g (M.round n r)
        (edgeField (M.row R n) (M.round n a) (xj n) w (M.round n r))
      have hX := norm_edgeField_le (M.row R n) (admissible_rounded R hR M n) (M.round n a)
        (M.round n r) (xj n) w
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hX.trans (add_le_add hn.le le_rfl)) (norm_nonneg _)))

private theorem bind_withDensity_pair {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (f : A → ℝ≥0∞) (g : A × B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).bind (fun a => (ν.withDensity (fun b => g (a,b))).map (Prod.mk a)) =
      (μ.prod ν).withDensity (fun z => f z.1 * g z) := by
  let Q := fun a => (ν.withDensity (fun b => g (a,b))).map (Prod.mk a)
  have hQ_apply (a : A) (S : Set (A × B)) (hS : MeasurableSet S) :
      Q a S = ∫⁻ b, S.indicator g (a,b) ∂ν := by
    have hm : Measurable (Prod.mk a : B → A × B) := measurable_const.prodMk measurable_id
    unfold Q
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), ← lintegral_indicator (hm hS)]
    apply lintegral_congr
    intro b
    rfl
  have hQ : Measurable Q := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [hQ_apply _ S hS]
    exact (hg.indicator hS).lintegral_prod_right'
  change (μ.withDensity f).bind Q = _
  apply Measure.ext
  intro S hS
  have hm : Measurable (fun a => Q a S) := (Measure.measurable_coe hS).comp hQ
  have hprod : Measurable (fun z : A × B => f z.1 * g z) := (hf.comp measurable_fst).mul hg
  rw [Measure.bind_apply hS hQ.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hf hm,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_prod _ (hprod.indicator hS).aemeasurable]
  apply lintegral_congr
  intro a
  have hsection : Measurable (fun b : B => S.indicator g (a,b)) :=
    (hg.indicator hS).comp (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply, hQ_apply a S hS, ← lintegral_const_mul _ hsection]
  apply lintegral_congr
  intro b
  by_cases h : (a,b) ∈ S <;> simp [h]

private def rowGibbsWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) : ℝ :=
  Real.exp (rowEnergy R g x σ) / ∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)

private theorem rowPartition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    0 < ∑ τ : Configuration m, Real.exp (rowEnergy R g x τ) :=
  Finset.sum_pos' (fun τ _ => (Real.exp_pos (rowEnergy R g x τ)).le)
    ⟨Classical.choice inferInstance, Finset.mem_univ _, Real.exp_pos _⟩

private theorem rowGibbsWeight_nonneg_le_one {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) :
    0 ≤ rowGibbsWeight R g x σ ∧ rowGibbsWeight R g x σ ≤ 1 := by
  unfold rowGibbsWeight
  exact ⟨div_nonneg (Real.exp_pos _).le (rowPartition_pos R g x).le,
    (div_le_one (rowPartition_pos R g x)).mpr
      (Finset.single_le_sum (fun τ _ => (Real.exp_pos (rowEnergy R g x τ)).le) (Finset.mem_univ σ))⟩

private theorem measurable_rowGibbsWeight {m : ℕ} (R : CascadeRow m) {A : Type*} [MeasurableSpace A]
    {g : A → Couplings m} {x : A → Fin m → ℝ} {σ : A → Configuration m}
    (hg : Measurable g) (hx : Measurable x) (hσ : Measurable σ) :
    Measurable (fun p => rowGibbsWeight R (g p) (x p) (σ p)) := by
  apply Measurable.div
  · exact ((measurable_rowEnergy_joint R).comp ((hg.prodMk hx).prodMk hσ)).exp
  · exact Finset.measurable_sum _ (fun τ _ =>
      ((continuous_rowEnergy R τ).measurable.comp (hg.prodMk hx)).exp)

private abbrev TreeRecord (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T

private def rowTreeWeight {m j : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) : TreeRecord m T → ℝ :=
  match T with
  | .leaf => fun σ => rowGibbsWeight R g x σ
  | .fork S U => fun z => rowTreeWeight R g q S x z.1 * rowTreeWeight R g q U x z.2
  | @FiniteTerminalGenealogy.advance d U => fun z =>
    Real.exp (edgeLogWeight R g (q (d+1)) (q d) x z.1) *
      rowTreeWeight R g q U (edgeField R (q (d+1)) x z.1 (q d)) z.2
termination_by structural T

private theorem rowTreeWeight_nonneg {m j : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) (w : TreeRecord m T) :
    0 ≤ rowTreeWeight R g q T x w := by
  induction T generalizing x with
  | leaf => exact (rowGibbsWeight_nonneg_le_one R g x w).1
  | fork S T ihS ihT => exact mul_nonneg (ihS x w.1) (ihT x w.2)
  | advance U ih => exact mul_nonneg (Real.exp_pos _).le (ih _ w.2)

private theorem measurable_rowTreeWeight {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) {A : Type*} [MeasurableSpace A]
    {g : A → Couplings m} {x : A → Fin m → ℝ} {w : A → TreeRecord m T}
    (hg : Measurable g) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => rowTreeWeight R (g p) q T (x p) (w p)) := by
  induction T generalizing x with
  | leaf => exact measurable_rowGibbsWeight R hg hx hw
  | fork S T ihS ihT =>
    exact (ihS hx (measurable_fst.comp hw)).mul (ihT hx (measurable_snd.comp hw))
  | @advance d U ih =>
    have h₁ := measurable_edgeLogWeight R hR (q (d+1)) (q d) hg hx (measurable_fst.comp hw)
    have h₂ := ih (measurable_edgeField_param R (row_clock_measurable hR)
      (measurable_const (a := q (d+1))) (measurable_const (a := q d)) hx (measurable_fst.comp hw))
      (measurable_snd.comp hw)
    exact h₁.exp.mul h₂

private theorem finite_referenceContinuation {m j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf =>
    change IsFiniteMeasure (Measure.count : Measure (Configuration m))
    infer_instance
  | fork S T ihS ihT =>
    change IsFiniteMeasure ((referenceContinuation m S).prod (referenceContinuation m T))
    infer_instance
  | advance U ih =>
    change IsFiniteMeasure ((vectorBrownianMeasure m).prod (referenceContinuation m U))
    infer_instance

private theorem treeContinuation_eq_density {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) :
    treeContinuation R g q T x = (referenceContinuation m T).withDensity
      (fun w => ENNReal.ofReal (rowTreeWeight R g q T x w)) := by
  induction T generalizing x with
  | leaf => rfl
  | fork S T ihS ihT =>
    have := finite_referenceContinuation (m := m) S
    have := finite_referenceContinuation (m := m) T
    have hS : Measurable (fun w : TreeRecord m S => rowTreeWeight R g q S x w) :=
      measurable_rowTreeWeight R hR q S measurable_const measurable_const measurable_id
    have hT : Measurable (fun w : TreeRecord m T => rowTreeWeight R g q T x w) :=
      measurable_rowTreeWeight R hR q T measurable_const measurable_const measurable_id
    rw [treeContinuation, ihS, ihT, prod_withDensity
      hS.ennreal_ofReal hT.ennreal_ofReal]
    congr 1
    funext w
    change ENNReal.ofReal (rowTreeWeight R g q S x w.1) * ENNReal.ofReal (rowTreeWeight R g q T x w.2) =
      ENNReal.ofReal (rowTreeWeight R g q S x w.1 * rowTreeWeight R g q T x w.2)
    rw [ENNReal.ofReal_mul (rowTreeWeight_nonneg R g q S x w.1)]
  | @advance d U ih =>
    have := finite_referenceContinuation (m := m) U
    let a := q (d+1)
    let b := q d
    let f := fun w => ENNReal.ofReal (Real.exp (edgeLogWeight R g a b x w))
    let F := fun z : VectorBrownianSample m × TreeRecord m U =>
      ENNReal.ofReal (rowTreeWeight R g q U (edgeField R a x z.1 b) z.2)
    have hf : Measurable f :=
      (measurable_edgeLogWeight R hR a b measurable_const measurable_const measurable_id).exp.ennreal_ofReal
    have hF : Measurable F := (measurable_rowTreeWeight R hR q U measurable_const
      (measurable_edgeField_param R (row_clock_measurable hR) measurable_const measurable_const
        measurable_const measurable_fst) measurable_snd).ennreal_ofReal
    rw [treeContinuation]
    change ((vectorBrownianMeasure m).withDensity f).bind (fun w =>
      (treeContinuation R g q U (edgeField R a x w b)).map (Prod.mk w)) = _
    simp_rw [ih]
    rw [bind_withDensity_pair (vectorBrownianMeasure m) (referenceContinuation m U) f F hf hF]
    congr 1
    funext w
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

private def oldWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ :=
  Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R

private theorem measurable_oldWeight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Measurable (oldWeight R) :=
  (measurable_rootExp R hR).div_const _

private theorem oldWeight_nonneg {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) :
    0 ≤ oldWeight R g := div_nonneg (Real.exp_pos _).le (rootNormalizer_pos R hR).le

private theorem tendsto_oldWeight_rounded {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) :
    Tendsto (fun n => oldWeight (M.row R n) g) atTop (𝓝 (oldWeight R g)) := by
  have h := tendsto_rowPotential_rounded R hR M g 0 (tendsto_const_nhds (x := (0 : Fin m → ℝ)))
  simp only [M.zero] at h
  exact ((Real.continuous_exp.tendsto _).comp (h.const_mul R.s)).div
    (tendsto_rootNormalizer_rounded R hR M) (rootNormalizer_pos R hR).ne'

private theorem rawLaw_eq_density {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    rawLaw R q T = ((couplingLaw m).prod (referenceContinuation m T)).withDensity
      (fun w => ENNReal.ofReal (oldWeight R w.1 * rowTreeWeight R w.1 q T 0 w.2)) := by
  have := finite_referenceContinuation (m := m) T
  let f := fun g => ENNReal.ofReal (oldWeight R g)
  let F := fun z : Couplings m × TreeRecord m T => ENNReal.ofReal (rowTreeWeight R z.1 q T 0 z.2)
  change ((couplingLaw m).withDensity f).bind
    (fun g => (treeContinuation R g q T 0).map (Prod.mk g)) = _
  simp_rw [treeContinuation_eq_density R hR]
  refine (bind_withDensity_pair (couplingLaw m) (referenceContinuation m T) f F
    (measurable_oldWeight R hR).ennreal_ofReal
    (measurable_rowTreeWeight R hR q T measurable_fst measurable_const measurable_snd).ennreal_ofReal).trans ?_
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (oldWeight_nonneg R hR z.1)).symm

private theorem tendsto_rowTreeWeight_rounded {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) (q : ℕ → Level) (hq : Antitone q)
    (T : FiniteTerminalGenealogy j) (w : TreeRecord m T)
    {x : Fin m → ℝ} {xj : ℕ → Fin m → ℝ} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun n => rowTreeWeight (M.row R n) g (M.round n ∘ q) T (xj n) w) atTop
      (𝓝 (rowTreeWeight R g q T x w)) := by
  induction T generalizing x xj with
  | leaf =>
    have h (σ : Configuration m) : Continuous (fun y => Real.exp (rowEnergy R g y σ)) :=
      Real.continuous_exp.comp ((continuous_rowEnergy R σ).comp (continuous_const.prodMk continuous_id))
    have hG : Continuous (fun y => rowGibbsWeight R g y w) :=
      (h w).div (continuous_finsetSum _ (fun σ _ => h σ)) (fun y => (rowPartition_pos R g y).ne')
    exact (hG.tendsto x).comp hx
  | fork S T ihS ihT =>
    exact (ihS w.1 hx).mul (ihT w.2 hx)
  | @advance d U ih =>
    have hc (i : Fin m) : Continuous (R.clock i) := by
      obtain ⟨C, hC⟩ := (hR.2.2.2 i).2.2
      exact hC.continuous
    have h₁ := tendsto_edgeLogWeight R hR M g (hq (show d ≤ d+1 by omega)) w.1 hx
    have h₂ := ih w.2 (tendsto_edgeField_rounded R hc M (q (d+1)) (q d) w.1 hx)
    exact ((Real.continuous_exp.tendsto _).comp h₁).mul h₂

private def treeNoiseSize {m j : ℕ} (R : CascadeRow m) (T : FiniteTerminalGenealogy j) :
    TreeRecord m T → ℝ :=
  match T with
  | .leaf => fun _ => 0
  | .fork S U => fun w => treeNoiseSize R S w.1 + treeNoiseSize R U w.2
  | .advance U => fun w => rowNoiseSize R w.1 + treeNoiseSize R U w.2
termination_by structural T

private def treeAdvanceCount {j : ℕ} (T : FiniteTerminalGenealogy j) : ℕ :=
  match T with
  | .leaf => 0
  | .fork S U => treeAdvanceCount S + treeAdvanceCount U
  | .advance U => 1 + treeAdvanceCount U
termination_by structural T

private theorem treeNoiseSize_nonneg {m j : ℕ} (R : CascadeRow m)
    (T : FiniteTerminalGenealogy j) (w : TreeRecord m T) : 0 ≤ treeNoiseSize R T w := by
  induction T with
  | leaf => exact le_rfl
  | fork S U ihS ihU => exact add_nonneg (ihS w.1) (ihU w.2)
  | advance U ih => exact add_nonneg (rowNoiseSize_nonneg R w.1) (ih w.2)

private theorem treeNoiseSize_rounded {m j : ℕ} (R : CascadeRow m) {fixed : Set Level}
    (M : RetainedMesh fixed) (n : ℕ) (T : FiniteTerminalGenealogy j) (w : TreeRecord m T) :
    treeNoiseSize (M.row R n) T w = treeNoiseSize R T w := by
  induction T with
  | leaf => rfl
  | fork S U ihS ihU => simp only [treeNoiseSize, ihS, ihU]
  | advance U ih =>
    simp only [treeNoiseSize, ih]
    rfl

private theorem integrable_exp_treeNoiseSize {m j : ℕ} (R : CascadeRow m)
    (T : FiniteTerminalGenealogy j) (A : ℝ) :
    Integrable (fun w => Real.exp (A * treeNoiseSize R T w)) (referenceContinuation m T) := by
  induction T with
  | leaf =>
    have := finite_referenceContinuation (m := m) (FiniteTerminalGenealogy.leaf)
    simpa only [treeNoiseSize, mul_zero, Real.exp_zero] using
      (integrable_const (μ := referenceContinuation m FiniteTerminalGenealogy.leaf) (1 : ℝ))
  | fork S U ihS ihU =>
    have := finite_referenceContinuation (m := m) S
    have := finite_referenceContinuation (m := m) U
    simpa only [treeNoiseSize, mul_add, Real.exp_add, referenceContinuation] using ihS.mul_prod ihU
  | advance U ih =>
    have := finite_referenceContinuation (m := m) U
    simpa only [treeNoiseSize, mul_add, Real.exp_add, referenceContinuation] using
      (integrable_exp_rowNoiseSize R A).mul_prod ih

private theorem rowTreeWeight_le {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (K : Fin m → ℝ≥0) (hK : ∀ i, LipschitzWith (K i) (R.clock i))
    (g : Couplings m) (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) (w : TreeRecord m T) :
    rowTreeWeight R g q T x w ≤ Real.exp
      ((treeAdvanceCount T : ℝ) * (3*rowGrowth R K) * (1 + ‖g‖ + ‖x‖ + treeNoiseSize R T w)) := by
  let A := 3*rowGrowth R K
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (rowGrowth_nonneg R K)
  induction T generalizing x with
  | leaf =>
    simpa only [rowTreeWeight, treeAdvanceCount, Nat.cast_zero, zero_mul, Real.exp_zero] using
      (rowGibbsWeight_nonneg_le_one R g x w).2
  | fork S U ihS ihU =>
    let B := 1 + ‖g‖ + ‖x‖ + (treeNoiseSize R S w.1 + treeNoiseSize R U w.2)
    have hS : 1+‖g‖+‖x‖+treeNoiseSize R S w.1 ≤ B := by
      dsimp [B]
      linarith only [treeNoiseSize_nonneg R U w.2]
    have hU : 1+‖g‖+‖x‖+treeNoiseSize R U w.2 ≤ B := by
      dsimp [B]
      linarith only [treeNoiseSize_nonneg R S w.1]
    have hbS := (ihS x w.1).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hS (mul_nonneg (Nat.cast_nonneg _) hA)))
    have hbU := (ihU x w.2).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hU (mul_nonneg (Nat.cast_nonneg _) hA)))
    change rowTreeWeight R g q S x w.1 * rowTreeWeight R g q U x w.2 ≤
      Real.exp (((treeAdvanceCount S + treeAdvanceCount U : ℕ) : ℝ)*A*B)
    rw [Nat.cast_add, add_mul, add_mul, Real.exp_add]
    exact mul_le_mul hbS hbU (rowTreeWeight_nonneg R g q U x w.2) (Real.exp_pos _).le
  | @advance d U ih =>
    let y := edgeField R (q (d+1)) x w.1 (q d)
    let B := 1 + ‖g‖ + ‖x‖ + (rowNoiseSize R w.1 + treeNoiseSize R U w.2)
    have hY : 1+‖g‖+‖y‖+treeNoiseSize R U w.2 ≤ B := by
      dsimp [B]
      linarith only [norm_edgeField_le R hR (q (d+1)) (q d) x w.1]
    have hE : 1+‖g‖+‖x‖+rowNoiseSize R w.1 ≤ B := by
      dsimp [B]
      linarith only [treeNoiseSize_nonneg R U w.2]
    have he : Real.exp (edgeLogWeight R g (q (d+1)) (q d) x w.1) ≤ Real.exp (A*B) := by
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans ((edgeLogWeight_abs_le R hR K hK g (q (d+1)) (q d) x w.1).trans
        (mul_le_mul_of_nonneg_left hE hA))
    have hsub := (ih y w.2).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hY (mul_nonneg (Nat.cast_nonneg _) hA)))
    change Real.exp (edgeLogWeight R g (q (d+1)) (q d) x w.1) * rowTreeWeight R g q U y w.2 ≤
      Real.exp (((1+treeAdvanceCount U : ℕ) : ℝ)*A*B)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, Real.exp_add]
    exact mul_le_mul he hsub (rowTreeWeight_nonneg R g q U y w.2) (Real.exp_pos _).le

private theorem measurable_fieldAlong {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (a : SpinAddress T) (r : Level)
    {A : Type*} [MeasurableSpace A] {x : A → Fin m → ℝ} {w : A → TreeRecord m T}
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => fieldAlong R q T a (x p) (w p) r) := by
  induction T generalizing x with
  | leaf => exact hx
  | fork S U ihS ihU =>
    rcases a with a | a
    · exact ihS a hx (measurable_fst.comp hw)
    · exact ihU a hx (measurable_snd.comp hw)
  | @advance d U ih =>
    simp only [fieldAlong]
    by_cases h : r ≤ q d
    · simp only [ite_eq_left h, observedSegment]
      exact measurable_edgeField_param R (row_clock_measurable hR) measurable_const measurable_const hx
        (measurable_fst.comp hw)
    · simp only [ite_eq_right h]
      exact ih a (measurable_edgeField_param R (row_clock_measurable hR) measurable_const
        measurable_const hx (measurable_fst.comp hw)) (measurable_snd.comp hw)

private def recordObservation {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) (z : Couplings m × TreeRecord m G.tree) :
    ObservedTreeSample m k l :=
  (z.1, (fun i => spinAt (E := VectorBrownianSample m) (S := Configuration m) (G.labels i) z.2),
    fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 z.2 (mark i))

private theorem measurable_recordObservation {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (path : Fin l → Fin k) (mark : Fin l → Level) :
    Measurable (recordObservation R G path mark) := by
  apply measurable_fst.prodMk
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i =>
      (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  · exact Measurable.of_eval fun i => measurable_fieldAlong R hR _ _ _ _ measurable_const measurable_snd

private theorem integral_observedTreeLaw_eq {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (path : Fin l → Fin k) (mark : Fin l → Level)
    (F : ObservedTreeSample m k l → ℝ) (hF : Measurable F) :
    (∫ z, F z ∂observedTreeLaw R G path mark) =
      ∫ z, (oldWeight R z.1 * rowTreeWeight R z.1 G.level G.tree 0 z.2) * F (recordObservation R G path mark z)
        ∂(couplingLaw m).prod (referenceContinuation m G.tree) := by
  let H := fun z : Couplings m × TreeRecord m G.tree => oldWeight R z.1 *
    rowTreeWeight R z.1 G.level G.tree 0 z.2
  have hH : Measurable H := ((measurable_oldWeight R hR).comp measurable_fst).mul
    (measurable_rowTreeWeight R hR G.level G.tree measurable_fst measurable_const measurable_snd)
  change (∫ z, F z ∂(rawLaw R G.level G.tree).map (recordObservation R G path mark)) = _
  rw [integral_map (measurable_recordObservation R hR G path mark).aemeasurable hF.aestronglyMeasurable,
    rawLaw_eq_density R hR G.level G.tree]
  rw [integral_withDensity_eq_integral_toReal_smul hH.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun z => by
    have hz : 0 ≤ H z := mul_nonneg (oldWeight_nonneg R hR z.1)
      (rowTreeWeight_nonneg R z.1 G.level G.tree 0 z.2)
    change (ENNReal.ofReal (H z)).toReal • F (recordObservation R G path mark z) =
      H z * F (recordObservation R G path mark z)
    rw [ENNReal.toReal_ofReal hz, smul_eq_mul]

private theorem retainedGridConvergence : RetainedGridConvergenceStatement := by
  intro m k l R hR G path mark fixed M F hF hFx hB
  obtain ⟨C, hC⟩ := hB
  choose K hK using fun i => (hR.2.2.2 i).2.2
  let T := G.tree
  let μ := (couplingLaw m).prod (referenceContinuation m T)
  have := finite_referenceContinuation (m := m) T
  let B := max 0 C
  have hB₀ : 0 ≤ B := le_max_left _ _
  have hB₁ (z : ObservedTreeSample m k l) : |F z| ≤ B := (hC z).trans (le_max_right _ _)
  let Z := rootNormalizer R / 2
  have hZ : 0 < Z := half_pos (rootNormalizer_pos R hR)
  have hZn : ∀ᶠ n in atTop, Z < rootNormalizer (M.row R n) :=
    (tendsto_rootNormalizer_rounded R hR M).eventually
      (Ioi_mem_nhds (half_lt_self (rootNormalizer_pos R hR)))
  let a := rowPotentialConst R K
  let b := ‖rowBondLinear R‖
  let c := (treeAdvanceCount T : ℝ) * (3*rowGrowth R K)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (rowGrowth_nonneg R K))
  let bound := fun z : Couplings m × TreeRecord m T =>
    (B / Z * Real.exp (a+c)) * (Real.exp ((b+c)*‖z.1‖) * Real.exp (c*treeNoiseSize R T z.2))
  have hbound : Integrable bound μ :=
    ((integrable_exp_couplingNorm m (add_nonneg (norm_nonneg _) hc)).mul_prod
      (integrable_exp_treeNoiseSize R T c)).const_mul _
  let f := fun (S : CascadeRow m) (H : OriginalTree k) (marks : Fin l → Level)
      (z : Couplings m × TreeRecord m H.tree) =>
    (oldWeight S z.1 * rowTreeWeight S z.1 H.level H.tree 0 z.2) * F (recordObservation S H path marks z)
  have hf (S : CascadeRow m) (hS : AdmissibleRow S) (H : OriginalTree k) (marks : Fin l → Level) :
      Measurable (f S H marks) := by
    exact (((measurable_oldWeight S hS).comp measurable_fst).mul
      (measurable_rowTreeWeight S hS H.level H.tree measurable_fst measurable_const measurable_snd)).mul
      (hF.comp (measurable_recordObservation S hS H path marks))
  have hint (n : ℕ) :
      (∫ z, F z ∂observedTreeLaw (M.row R n) (M.tree G n) path (M.round n ∘ mark)) =
        ∫ z, f (M.row R n) (M.tree G n) (M.round n ∘ mark) z ∂μ :=
    integral_observedTreeLaw_eq _ (admissible_rounded R hR M n) _ _ _ F hF
  simp_rw [hint, integral_observedTreeLaw_eq R hR G path mark F hF]
  change Tendsto (fun n => ∫ z, f (M.row R n) (M.tree G n) (M.round n ∘ mark) z ∂μ) atTop
    (𝓝 (∫ z, f R G mark z ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact .of_forall fun n =>
      (hf (M.row R n) (admissible_rounded R hR M n) (M.tree G n) (M.round n ∘ mark)).aestronglyMeasurable
  · filter_upwards [hZn] with n hZn'
    apply Eventually.of_forall
    intro z
    let Rn := M.row R n
    have hRn : AdmissibleRow Rn := admissible_rounded R hR M n
    have hold : oldWeight Rn z.1 ≤ Real.exp (a+b*‖z.1‖)/Z := by
      refine (div_le_div_of_nonneg_right (rootExp_le Rn hRn K hK z.1)
        (rootNormalizer_pos Rn hRn).le).trans ?_
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hZ hZn'.le
    have htree : rowTreeWeight Rn z.1 (M.round n ∘ G.level) T 0 z.2 ≤
        Real.exp (c * (1+‖z.1‖+treeNoiseSize R T z.2)) := by
      have h := rowTreeWeight_le Rn hRn K hK z.1 (M.round n ∘ G.level) T 0 z.2
      rw [treeNoiseSize_rounded R M n T z.2] at h
      rw [show rowGrowth Rn K = rowGrowth R K from rfl] at h
      simpa only [norm_zero, add_zero] using h
    have htree₀ := rowTreeWeight_nonneg Rn z.1 (M.round n ∘ G.level) T 0 z.2
    have hold₀ := oldWeight_nonneg Rn hRn z.1
    have hs := hB₁ (recordObservation Rn (M.tree G n) path (M.round n ∘ mark) z)
    change ‖(oldWeight Rn z.1 * rowTreeWeight Rn z.1 (M.round n ∘ G.level) T 0 z.2) *
      F (recordObservation Rn (M.tree G n) path (M.round n ∘ mark) z)‖ ≤ bound z
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hold₀, abs_of_nonneg htree₀]
    calc
      _ ≤ (Real.exp (a+b*‖z.1‖)/Z * Real.exp (c * (1+‖z.1‖+treeNoiseSize R T z.2))) * B :=
        mul_le_mul (mul_le_mul hold htree htree₀ (by positivity)) hs (abs_nonneg _) (by positivity)
      _ = (B / Z) * Real.exp ((a+b*‖z.1‖) + c * (1+‖z.1‖+treeNoiseSize R T z.2)) := by
        simp only [Real.exp_add]
        ring
      _ = bound z := by
        rw [show (a+b*‖z.1‖) + c*(1+‖z.1‖+treeNoiseSize R T z.2) =
          (a+c) + ((b+c)*‖z.1‖ + c*treeNoiseSize R T z.2) by ring]
        simp only [bound, Real.exp_add, mul_assoc]
  · exact hbound
  · apply Eventually.of_forall
    intro z
    have hclock (i : Fin m) : Continuous (R.clock i) := (hK i).continuous
    have h0 := tendsto_oldWeight_rounded R hR M z.1
    have ht := tendsto_rowTreeWeight_rounded R hR M z.1 G.level G.schedule.1 T z.2
      (tendsto_const_nhds (x := (0 : Fin m → ℝ)))
    let σ := fun i => spinAt (E := VectorBrownianSample m) (S := Configuration m) (G.labels i) z.2
    let X := fun i => fieldAlong R G.level T (G.labels (path i)) 0 z.2 (mark i)
    have hX : Tendsto (fun n i => fieldAlong (M.row R n) (M.round n ∘ G.level) T
        (G.labels (path i)) 0 z.2 (M.round n (mark i))) atTop (𝓝 X) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact tendsto_fieldAlong_rounded R hclock M G.level T (mark i)
        (tendsto_const_nhds (x := (0 : Fin m → ℝ))) (G.labels (path i)) z.2
    have ho := ((hFx z.1 σ).tendsto X).comp hX
    exact (h0.mul ht).mul ho

public theorem compensatedSourceMarkedLimitWithAtoms_of_deps :
    CompensatedSourceMarkedLimitWithAtomsStatement :=
  ⟨retainedMeshExistence, retainedGridConvergence, retainedGridRankFiber, nonordinary_quantile⟩

end SKUpper
