module
public import SKUpper.Statements.I.ScalarReferenceComparison
public import FRSB.MStochasticL2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal
namespace SKUpper

private theorem scalarReferencePrimitive_continuous (β : ℝ) (μ : Paper.ParisiMeasure) :
    Continuous (scalarReferencePrimitive β μ) := by
  let f : ℝ → ℝ := fun z =>
    Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z
  have hf : ∀ a b, IntervalIntegrable f volume a b := by
    intro a b
    exact (Paper.parisiCDF_intervalIntegrable μ a b).sub
      (Paper.parisiCDF_intervalIntegrable (scalarReference β) a b)
  have hprim : Continuous (fun p : ℝ => ∫ z in (0 : ℝ)..p, f z) :=
    intervalIntegral.continuous_primitive hf 0
  have hrepr (p : ℝ) : scalarReferencePrimitive β μ p =
      (∫ z in (0 : ℝ)..1, f z) - ∫ z in (0 : ℝ)..p, f z := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hf 0 p) (hf p 1)
    change (∫ z in p..1, f z) = _
    linarith
  have heq : scalarReferencePrimitive β μ = fun p =>
      (∫ z in (0 : ℝ)..1, f z) - ∫ z in (0 : ℝ)..p, f z := by
    funext p
    exact hrepr p
  rw [heq]
  exact continuous_const.sub hprim

private theorem scalarReferenceWeightedClock_tendsto (β : ℝ) (μ : Paper.ParisiMeasure) :
    Tendsto (scalarReferenceWeightedClock β μ) atTop
      (𝓝 (scalarReferencePrimitiveEnergy β μ)) := by
  have hg := scalarReferencePrimitive_continuous β μ
  have hsq : Continuous (fun p : ℝ =>
      scalarReferencePrimitive β μ p * scalarReferencePrimitive β μ p) := by fun_prop
  have h := FRSB.uniform_left_riemann_tendsto
    (fun p : ℝ => scalarReferencePrimitive β μ p * scalarReferencePrimitive β μ p)
    hsq (1 : ℝ≥0)
  convert h using 1
  · funext n
    simp [scalarReferenceWeightedClock, pow_two]
  · simp [scalarReferencePrimitiveEnergy, pow_two]

private theorem scalarReferencePartialSum_memLp (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (N i : ℕ) :
    MemLp
      (StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess
        (Paper.canonicalDiracShiftMartingale β 0)
        (FRSB.stoppedCurvature β hβ (scalarReference β)) 1 N
        (StochasticCalculus.uniformPartitionTime 1 N i))
      2 Paper.canonicalBrownianMeasure := by
  let J := Paper.canonicalDiracShiftMartingale β 0
  let H := FRSB.stoppedCurvature β hβ (scalarReference β)
  let t i := StochasticCalculus.uniformPartitionTime 1 N i
  let f : ℕ → Paper.BrownianSample → ℝ := fun j ω =>
    H (t j) ω * (J (min (t i) (t (j + 1))) ω - J (min (t i) (t j)) ω)
  have hf (j : ℕ) : MemLp (f j) 2 Paper.canonicalBrownianMeasure := by
    have hD : MemLp (fun ω => J (min (t i) (t (j + 1))) ω -
        J (min (t i) (t j)) ω) 2 Paper.canonicalBrownianMeasure :=
      (Paper.memLp_canonicalDiracShiftMartingale β 0 _).sub
        (Paper.memLp_canonicalDiracShiftMartingale β 0 _)
    have hH : AEStronglyMeasurable (H (t j)) Paper.canonicalBrownianMeasure :=
      ((FRSB.stronglyAdapted_stoppedCurvature β hβ (scalarReference β) (t j)).mono
        (Paper.canonicalBrownianFiltration.le _)).aestronglyMeasurable
    have hbound : ∀ ω, ‖H (t j) ω‖ ≤
        (FRSB.uniformSpatialConstant β 1).toNNReal := by
      intro ω
      rw [Real.coe_toNNReal _ (FRSB.uniformSpatialConstant_pos β 1).le]
      exact FRSB.norm_stoppedCurvature_le β hβ (scalarReference β) (t j) ω
    have h := FRSB.memLp_two_mul_bounded (H (t j))
      (fun ω => J (min (t i) (t (j + 1))) ω - J (min (t i) (t j)) ω)
      hH hD (FRSB.uniformSpatialConstant β 1).toNNReal hbound
    simpa only [f, Pi.sub_apply] using h
  have hsum : MemLp (fun ω => ∑ j ∈ Finset.range N, f j ω) 2
      Paper.canonicalBrownianMeasure :=
    memLp_finsetSum (Finset.range N) (fun j hj => hf j)
  have heq : (StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess J H 1 N (t i)) =
      fun ω => ∑ j ∈ Finset.range N, f j ω := by
    funext ω
    simp [StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess,
      StochasticCalculus.elementaryMartingaleIntegralSum,
      StochasticCalculus.elementaryMartingaleIntegralProcess, f, J, H, t]
  rw [heq]
  exact hsum

private def scalarReferencePartialSum (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (N i : ℕ) : Paper.BrownianSample → ℝ :=
  StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess
    (Paper.canonicalDiracShiftMartingale β 0)
    (FRSB.stoppedCurvature β hβ (scalarReference β)) 1 N
    (StochasticCalculus.uniformPartitionTime 1 N i)

private def scalarReferencePartialError (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (N i : ℕ) : Paper.BrownianSample → ℝ :=
  scalarReferencePartialSum β hβ μ N i -
    FRSB.stoppedMagnetization β hβ (scalarReference β)
      (StochasticCalculus.uniformPartitionTime 1 N i)

private theorem scalarReferencePartialError_martingale (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (N : ℕ) :
    Martingale (scalarReferencePartialError β hβ μ N)
      (StochasticCalculus.uniformPartitionFiltration Paper.canonicalBrownianFiltration 1 N)
      Paper.canonicalBrownianMeasure := by
  let J := Paper.canonicalDiracShiftMartingale β 0
  let H := FRSB.stoppedCurvature β hβ (scalarReference β)
  have hJ : Martingale J Paper.canonicalBrownianFiltration Paper.canonicalBrownianMeasure :=
    FRSB.martingale_scaled_canonicalBrownian β
  have hH : StronglyAdapted Paper.canonicalBrownianFiltration H :=
    FRSB.stronglyAdapted_stoppedCurvature β hβ (scalarReference β)
  have hHK : ∀ t ω, ‖H t ω‖ ≤ FRSB.uniformSpatialConstant β 1 := by
    intro t ω
    exact FRSB.norm_stoppedCurvature_le β hβ (scalarReference β) t ω
  have hA : Martingale (StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess
      J H 1 N) Paper.canonicalBrownianFiltration Paper.canonicalBrownianMeasure :=
    StochasticCalculus.martingale_uniformAdaptedMartingaleLeftSumProcess
      hJ hH (FRSB.uniformSpatialConstant β 1) hHK 1 N
  have hM : Martingale (FRSB.stoppedMagnetization β hβ (scalarReference β))
      Paper.canonicalBrownianFiltration Paper.canonicalBrownianMeasure :=
    FRSB.martingale_stoppedMagnetization β hβ (scalarReference β)
  have hsub := hA.sub hM
  change Martingale
    (fun i => StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess J H 1 N
      (StochasticCalculus.uniformPartitionTime 1 N i) -
      FRSB.stoppedMagnetization β hβ (scalarReference β)
        (StochasticCalculus.uniformPartitionTime 1 N i))
    (StochasticCalculus.uniformPartitionFiltration Paper.canonicalBrownianFiltration 1 N)
    Paper.canonicalBrownianMeasure
  exact StochasticCalculus.martingale_comp_monotone hsub
    (StochasticCalculus.uniformPartitionTime 1 N)
    (StochasticCalculus.monotone_uniformPartitionTime_general 1 N)

private def scalarReferencePartialErrorMax (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (n : ℕ) : Paper.BrownianSample → ℝ :=
  fun ω => (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one
    (fun i => |scalarReferencePartialError β hβ μ (n + 1) i ω|)

private theorem scalarReferencePartialErrorMax_tendstoInMeasure (β : ℝ)
    (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    TendstoInMeasure Paper.canonicalBrownianMeasure
      (scalarReferencePartialErrorMax β hβ μ) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hterm : Tendsto
      (fun n => ∫ ω, (scalarReferencePartialError β hβ μ (n + 1) (n + 1) ω)^2
        ∂Paper.canonicalBrownianMeasure) atTop (𝓝 0) := by
    have h := FRSB.tendsto_optimalMLeftSum_L2 β hβ (scalarReference β)
      (1 : ℝ≥0) (by norm_num)
    apply h.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [] with ω
    have ht : StochasticCalculus.uniformPartitionTime 1 (n + 1) (n + 1) = 1 := by
      simp [StochasticCalculus.uniformPartitionTime]
    rw [scalarReferencePartialError, scalarReferencePartialSum, ht]
    rw [FRSB.optimalMLeftSum]
    have hzero := FRSB.stoppedMagnetization_initial β hβ (scalarReference β) ω
    change (FRSB.stoppedMagnetization β hβ (scalarReference β) 1 ω -
        FRSB.stoppedMagnetization β hβ (scalarReference β) 0 ω -
        StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess
          (Paper.canonicalDiracShiftMartingale β 0)
          (FRSB.stoppedCurvature β hβ (scalarReference β)) 1 (n + 1) 1 ω)^2 =
      (StochasticCalculus.uniformAdaptedMartingaleLeftSumProcess
          (Paper.canonicalDiracShiftMartingale β 0)
          (FRSB.stoppedCurvature β hβ (scalarReference β)) 1 (n + 1) 1 ω -
        FRSB.stoppedMagnetization β hβ (scalarReference β) 1 ω)^2
    rw [hzero]
    ring
  let δ : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  let Q (n : ℕ) (ω : Paper.BrownianSample) :=
    (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one
      (fun i => (scalarReferencePartialError β hβ μ (n + 1) i ω)^2)
  have hDoob (n : ℕ) : δ * Paper.canonicalBrownianMeasure
      {ω | (δ : ℝ) ≤ Q n ω} ≤ ENNReal.ofReal
        (∫ ω, (scalarReferencePartialError β hβ μ (n + 1) (n + 1) ω)^2
          ∂Paper.canonicalBrownianMeasure) := by
    exact StochasticCalculus.martingale_maximal_sq_ineq
      (scalarReferencePartialError_martingale β hβ μ (n + 1))
      (by
        intro i
        have hA := scalarReferencePartialSum_memLp β hβ μ (n + 1) i
        have hM := FRSB.memLp_stoppedMagnetization β hβ (scalarReference β)
          (StochasticCalculus.uniformPartitionTime 1 (n + 1) i)
        have hE := hA.sub hM
        simpa only [scalarReferencePartialError, scalarReferencePartialSum,
          Real.norm_eq_abs, sq_abs] using hE.integrable_norm_pow')
      δ (n + 1)
  have hbound (n : ℕ) : Paper.canonicalBrownianMeasure.real
        {ω | ε ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω‖} ≤
      (∫ ω, (scalarReferencePartialError β hβ μ (n + 1) (n + 1) ω)^2
        ∂Paper.canonicalBrownianMeasure) / ε ^ 2 := by
    let E := scalarReferencePartialError β hβ μ (n + 1)
    have hmaxnonneg (ω : Paper.BrownianSample) :
        0 ≤ scalarReferencePartialErrorMax β hβ μ n ω := by
      have hmem : 0 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      exact (abs_nonneg (E 0 ω)).trans
        (Finset.le_sup' (fun i => |E i ω|) hmem)
    have hδ : (δ : ℝ) = ε ^ 2 := rfl
    have hreal : (δ : ℝ) * Paper.canonicalBrownianMeasure.real
        {ω | (δ : ℝ) ≤ Q n ω} ≤
        ∫ ω, (E (n + 1) ω)^2 ∂Paper.canonicalBrownianMeasure := by
      have hI : 0 ≤ ∫ ω, (E (n + 1) ω)^2 ∂Paper.canonicalBrownianMeasure :=
        integral_nonneg (fun ω => sq_nonneg _)
      have hreal0 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDoob n)
      simpa [E, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI] using hreal0
    have hset : {ω | ε ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω‖} ⊆
        {ω | (δ : ℝ) ≤ Q n ω} := by
      intro ω hω
      have heq : ‖scalarReferencePartialErrorMax β hβ μ n ω‖ =
          scalarReferencePartialErrorMax β hβ μ n ω :=
        Real.norm_of_nonneg (hmaxnonneg ω)
      change ε ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω‖ at hω
      rw [heq] at hω
      obtain ⟨i, hi, hEi⟩ := (Finset.le_sup'_iff
        (s := Finset.range (n + 2)) Finset.nonempty_range_add_one
        (f := fun i => |E i ω|) (a := ε)).mp hω
      have hsq : ε ^ 2 ≤ (E i ω) ^ 2 := by
        have hh := (sq_le_sq₀ hε.le (abs_nonneg (E i ω))).2 hEi
        simpa only [sq_abs] using hh
      have hsq' : (δ : ℝ) ≤ (E i ω)^2 := by rw [hδ]; exact hsq
      exact hsq'.trans (Finset.le_sup' (fun j => (E j ω)^2)
        hi)
    have hmono := measureReal_mono (μ := Paper.canonicalBrownianMeasure) hset
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    rw [mul_comm]
    calc
      ε ^ 2 * Paper.canonicalBrownianMeasure.real
          {ω | ε ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω‖} ≤
          ε ^ 2 * Paper.canonicalBrownianMeasure.real {ω | (δ : ℝ) ≤ Q n ω} := by
        exact mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)
      _ ≤ ∫ ω, (E (n + 1) ω)^2 ∂Paper.canonicalBrownianMeasure := by
        simpa [hδ] using hreal
  apply squeeze_zero (fun _ => measureReal_nonneg)
  · intro n
    simpa using hbound n
  · simpa only [zero_div] using hterm.div_const (ε ^ 2)

open StochasticCalculus

private def wMz (β : ℝ) (hβ : β ≠ 0) (x : ℝ) (ω : Paper.BrownianSample) : ℝ :=
  FRSB.stoppedMagnetization β hβ (scalarReference β) x.toNNReal ω

private def pT (N j : ℕ) : ℝ := ((uniformPartitionTime 1 N j : ℝ≥0) : ℝ)

private def dInc (β : ℝ) (hβ : β ≠ 0) (N j : ℕ) (ω : Paper.BrownianSample) : ℝ :=
  FRSB.stoppedCurvature β hβ (scalarReference β) (uniformPartitionTime 1 N j) ω *
    (Paper.canonicalDiracShiftMartingale β 0 (uniformPartitionTime 1 N (j + 1)) ω -
      Paper.canonicalDiracShiftMartingale β 0 (uniformPartitionTime 1 N j) ω)

private def lSum (β : ℝ) (hβ : β ≠ 0) (N i : ℕ) (ω : Paper.BrownianSample) : ℝ :=
  ∑ j ∈ Finset.range i, dInc β hβ N j ω

private def cellA (β : ℝ) (μ : Paper.ParisiMeasure) (N j : ℕ) : ℝ :=
  ∫ z in pT N j..pT N (j + 1), |Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z|

private def cellI (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (N j : ℕ)
    (ω : Paper.BrownianSample) : ℝ :=
  ∫ z in pT N j..pT N (j + 1),
    |Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z| *
      |wMz β hβ (pT N (j + 1)) ω - wMz β hβ z ω|

private def Qn (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), cellI β hβ μ (n + 1) j ω

private def Kc (β : ℝ) (μ : Paper.ParisiMeasure) : ℝ :=
  ∫ z in (0 : ℝ)..1, |Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z|

private theorem Kc_nonneg (β : ℝ) (μ : Paper.ParisiMeasure) : 0 ≤ Kc β μ :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)

private theorem pT_zero (N : ℕ) : pT N 0 = 0 := by
  simp [pT, uniformPartitionTime]

private theorem pT_last {N : ℕ} (hN : 0 < N) : pT N N = 1 := by
  have hN' : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  simp [pT, uniformPartitionTime, hN']

private theorem pT_mem {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) : pT N k ∈ Icc (0 : ℝ) 1 := by
  have h := uniformPartitionTime_mem_Icc_of_le 1 hN hk
  exact ⟨NNReal.coe_nonneg _, by exact_mod_cast h.2⟩

private theorem pT_succ_sub {N : ℕ} (hN : 0 < N) (j : ℕ) :
    pT N (j + 1) - pT N j = 1 / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold pT uniformPartitionTime
  push_cast
  field_simp
  ring

private theorem pT_le {N : ℕ} (hN : 0 < N) (j : ℕ) : pT N j ≤ pT N (j + 1) := by
  have h := pT_succ_sub hN j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  linarith

private theorem fint (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ℝ) :
    IntervalIntegrable (fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)
      volume a b :=
  (Paper.parisiCDF_intervalIntegrable μ a b).sub
    (Paper.parisiCDF_intervalIntegrable (scalarReference β) a b)

private theorem prim_diff (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ℝ) :
    scalarReferencePrimitive β μ a - scalarReferencePrimitive β μ b =
      ∫ z in a..b, (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) := by
  unfold scalarReferencePrimitive
  have h := intervalIntegral.integral_add_adjacent_intervals (fint β μ a b) (fint β μ b 1)
  linarith

private theorem prim_one (β : ℝ) (μ : Paper.ParisiMeasure) :
    scalarReferencePrimitive β μ 1 = 0 := by
  unfold scalarReferencePrimitive
  exact intervalIntegral.integral_same

private theorem uls_apply {W : Type*} (M H : ℝ≥0 → W → ℝ) (T : ℝ≥0) (N : ℕ) (t : ℝ≥0)
    (ω : W) :
    uniformAdaptedMartingaleLeftSumProcess M H T N t ω =
      ∑ j ∈ Finset.range N, H (uniformPartitionTime T N j) ω *
        (M (min t (uniformPartitionTime T N (j + 1))) ω -
          M (min t (uniformPartitionTime T N j)) ω) := by
  simp only [uniformAdaptedMartingaleLeftSumProcess, elementaryMartingaleIntegralSum,
    elementaryMartingaleIntegralProcess, Finset.sum_apply]

private theorem sum_range_prefix {A : Type*} [AddCommMonoid A] (f : ℕ → A) (i m : ℕ)
    (h : ∀ x, f (i + x) = 0) : ∑ j ∈ Finset.range (i + m), f j = ∑ j ∈ Finset.range i, f j := by
  rw [Finset.sum_range_add]
  simp [h]

private theorem abel_aux (g d : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, g k * d k =
      (∑ j ∈ Finset.range N, (g j - g (j + 1)) * (∑ k ∈ Finset.range (j + 1), d k)) +
        g N * (∑ k ∈ Finset.range N, d k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun k => g k * d k) N, ih,
      Finset.sum_range_succ (fun j => (g j - g (j + 1)) * (∑ k ∈ Finset.range (j + 1), d k)) N,
      Finset.sum_range_succ d N]
    ring

private theorem partial_eq_lSum (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (N i : ℕ)
    (hi : i ≤ N) (ω : Paper.BrownianSample) :
    scalarReferencePartialSum β hβ μ N i ω = lSum β hβ N i ω := by
  unfold scalarReferencePartialSum
  rw [uls_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  refine (sum_range_prefix _ i m ?_).trans ?_
  · intro x
    rw [min_eq_left (monotone_uniformPartitionTime 1 (i + m) (show i ≤ i + x + 1 by omega)),
      min_eq_left (monotone_uniformPartitionTime 1 (i + m) (show i ≤ i + x by omega)),
      sub_self, mul_zero]
  · unfold lSum
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < i := Finset.mem_range.mp hj
    simp only [dInc]
    rw [min_eq_right (monotone_uniformPartitionTime 1 (i + m) (show j + 1 ≤ i by omega)),
      min_eq_right (monotone_uniformPartitionTime 1 (i + m) (show j ≤ i by omega))]

private theorem weighted_eq (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) :
    scalarReferenceWeightedLeftSum β hβ μ n ω =
      ∑ j ∈ Finset.range (n + 1),
        scalarReferencePrimitive β μ (pT (n + 1) j) * dInc β hβ (n + 1) j ω := by
  unfold scalarReferenceWeightedLeftSum
  rw [uls_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  have h1 : uniformPartitionTime 1 (n + 1) (j + 1) ≤ 1 :=
    (uniformPartitionTime_mem_Icc_of_le 1 (Nat.succ_pos n) (by omega)).2
  have h2 : uniformPartitionTime 1 (n + 1) j ≤ 1 :=
    (uniformPartitionTime_mem_Icc_of_le 1 (Nat.succ_pos n) (by omega)).2
  rw [min_eq_right h1, min_eq_right h2]
  simp only [dInc, pT]
  ring

private theorem weighted_abel (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) :
    scalarReferenceWeightedLeftSum β hβ μ n ω =
      ∑ j ∈ Finset.range (n + 1),
        (scalarReferencePrimitive β μ (pT (n + 1) j) -
          scalarReferencePrimitive β μ (pT (n + 1) (j + 1))) * lSum β hβ (n + 1) (j + 1) ω := by
  have h := abel_aux (fun k => scalarReferencePrimitive β μ (pT (n + 1) k))
    (fun k => dInc β hβ (n + 1) k ω) (n + 1)
  have hN1 : 0 < n + 1 := by omega
  have hlast : scalarReferencePrimitive β μ (pT (n + 1) (n + 1)) = 0 := by
    rw [pT_last hN1, prim_one]
  rw [weighted_eq]
  rw [h, hlast, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rfl

private theorem stoppedMag_cont (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (ω : Paper.BrownianSample) :
    Continuous (fun t : ℝ≥0 => FRSB.stoppedMagnetization β hβ μ t ω) := by
  have hm : Continuous (fun t : ℝ≥0 => min t 1) := continuous_id.min continuous_const
  have hs : Continuous (fun t : ℝ≥0 => Paper.selectedParisiItoState β 0 hβ μ t ω) :=
    Paper.continuous_canonicalParisiItoState β 0 μ (fun s x => Paper.parisiGradient β μ (s, x))
      (Paper.continuous_parisiGradient β μ) (fun s x => Paper.norm_parisiGradient_le_one β μ (s, x))
      (Paper.lipschitzWith_parisiGradient β hβ μ) ω
  exact (Paper.continuous_parisiGradient β μ).comp
    ((NNReal.continuous_coe.comp hm).prodMk (hs.comp hm))

private theorem wMz_cont (β : ℝ) (hβ : β ≠ 0) (ω : Paper.BrownianSample) :
    Continuous (fun x : ℝ => wMz β hβ x ω) :=
  (stoppedMag_cont β hβ (scalarReference β) ω).comp continuous_real_toNNReal

private theorem wMz_meas (β : ℝ) (hβ : β ≠ 0) (x : ℝ) :
    Measurable (fun ω : Paper.BrownianSample => wMz β hβ x ω) :=
  ((FRSB.stronglyAdapted_stoppedMagnetization β hβ (scalarReference β) x.toNNReal).mono
    (Paper.canonicalBrownianFiltration.le _)).measurable

private theorem wMz_joint (β : ℝ) (hβ : β ≠ 0) :
    Measurable (fun p : ℝ × Paper.BrownianSample => wMz β hβ p.1 p.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun x ω => wMz β hβ x ω)
    (fun ω => wMz_cont β hβ ω) (fun x => wMz_meas β hβ x)

private theorem wMz_abs_le (β : ℝ) (hβ : β ≠ 0) (x : ℝ) (ω : Paper.BrownianSample) :
    |wMz β hβ x ω| ≤ 1 := by
  have h := FRSB.norm_stoppedMagnetization_le_one β hβ (scalarReference β) x.toNNReal ω
  rw [Real.norm_eq_abs] at h
  exact h

private theorem wMz_diff_le (β : ℝ) (hβ : β ≠ 0) (x z : ℝ) (ω : Paper.BrownianSample) :
    |wMz β hβ x ω - wMz β hβ z ω| ≤ 2 := by
  obtain ⟨h1a, h1b⟩ := abs_le.mp (wMz_abs_le β hβ x ω)
  obtain ⟨h2a, h2b⟩ := abs_le.mp (wMz_abs_le β hβ z ω)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem errMax_ge (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n i : ℕ)
    (hi : i ≤ n + 1) (ω : Paper.BrownianSample) :
    |scalarReferencePartialError β hβ μ (n + 1) i ω| ≤
      scalarReferencePartialErrorMax β hβ μ n ω := by
  unfold scalarReferencePartialErrorMax
  exact Finset.le_sup' (fun i => |scalarReferencePartialError β hβ μ (n + 1) i ω|)
    (Finset.mem_range.mpr (by omega))

private theorem errMax_nonneg (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) : 0 ≤ scalarReferencePartialErrorMax β hβ μ n ω :=
  (abs_nonneg _).trans (errMax_ge β hβ μ n 0 (Nat.zero_le _) ω)

private theorem cellI_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (N j : ℕ) (hN : 0 < N)
    (ω : Paper.BrownianSample) (c : ℝ)
    (hc : ∀ z ∈ Icc (pT N j) (pT N (j + 1)), |wMz β hβ (pT N (j + 1)) ω - wMz β hβ z ω| ≤ c) :
    cellI β hβ μ N j ω ≤ cellA β μ N j * c := by
  have hle : pT N j ≤ pT N (j + 1) := pT_le hN j
  unfold cellI cellA
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on hle
  · exact ((fint β μ _ _).abs).mul_continuousOn
      ((continuous_const.sub (wMz_cont β hβ ω)).abs.continuousOn)
  · exact ((fint β μ _ _).abs).mul_continuousOn continuous_const.continuousOn
  · intro z hz
    exact mul_le_mul_of_nonneg_left (hc z hz) (abs_nonneg _)

private theorem sum_cellA (β : ℝ) (μ : Paper.ParisiMeasure) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), cellA β μ (n + 1) j = Kc β μ := by
  have hN1 : 0 < n + 1 := by omega
  unfold cellA Kc
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := pT (n + 1))
    (fun k _ => (fint β μ (pT (n + 1) k) (pT (n + 1) (k + 1))).abs)]
  rw [pT_zero, pT_last hN1]

private theorem sum_abs_cell_le (β : ℝ) (μ : Paper.ParisiMeasure) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      |∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)| ≤ Kc β μ := by
  have hN1 : 0 < n + 1 := by omega
  rw [← sum_cellA β μ n]
  apply Finset.sum_le_sum
  intro j _
  exact intervalIntegral.abs_integral_le_integral_abs (pT_le hN1 j)

private theorem control_eq_sum (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (N : ℕ)
    (hN : 0 < N) (ω : Paper.BrownianSample) :
    scalarReferenceControlShift β μ ω =
      ∑ j ∈ Finset.range N, ∫ z in pT N j..pT N (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) * wMz β hβ z ω := by
  have hcong : scalarReferenceControlShift β μ ω =
      ∫ z in (0 : ℝ)..1,
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) * wMz β hβ z ω := by
    unfold scalarReferenceControlShift
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    have h1 := congrFun
      (FRSB.selectedParisiFeedbackControl_eq_process β 0 hβ (scalarReference β) z hz) ω
    have h2 : min z.toNNReal 1 = z.toNNReal := min_eq_left ((Real.toNNReal_le_one).2 hz.2)
    show (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
        Paper.selectedParisiFeedbackControl β 0 (scalarReference β) z ω =
      (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) * wMz β hβ z ω
    rw [h1]
    congr 1
    unfold wMz FRSB.stoppedMagnetization
    rw [h2]
  rw [hcong, intervalIntegral.sum_integral_adjacent_intervals (a := pT N)]
  · rw [pT_zero, pT_last hN]
  · intro k _
    exact (fint β μ (pT N k) (pT N (k + 1))).mul_continuousOn
      (wMz_cont β hβ ω).continuousOn

private theorem cell_term_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n j : ℕ)
    (hj : j < n + 1) (ω : Paper.BrownianSample) :
    ‖(scalarReferencePrimitive β μ (pT (n + 1) j) -
          scalarReferencePrimitive β μ (pT (n + 1) (j + 1))) * lSum β hβ (n + 1) (j + 1) ω -
      ∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) * wMz β hβ z ω‖ ≤
      |∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)| *
        scalarReferencePartialErrorMax β hβ μ n ω + cellI β hβ μ (n + 1) j ω := by
  have hN : 0 < n + 1 := by omega
  have hle : pT (n + 1) j ≤ pT (n + 1) (j + 1) := pT_le hN j
  have hL : |lSum β hβ (n + 1) (j + 1) ω - wMz β hβ (pT (n + 1) (j + 1)) ω| ≤
      scalarReferencePartialErrorMax β hβ μ n ω := by
    have h1 := errMax_ge β hβ μ n (j + 1) (by omega) ω
    have hcoe : (pT (n + 1) (j + 1)).toNNReal = uniformPartitionTime 1 (n + 1) (j + 1) := by
      unfold pT
      exact Real.toNNReal_coe
    have h2 : scalarReferencePartialError β hβ μ (n + 1) (j + 1) ω =
        lSum β hβ (n + 1) (j + 1) ω - wMz β hβ (pT (n + 1) (j + 1)) ω := by
      have hp := partial_eq_lSum β hβ μ (n + 1) (j + 1) (by omega) ω
      show scalarReferencePartialSum β hβ μ (n + 1) (j + 1) ω -
          FRSB.stoppedMagnetization β hβ (scalarReference β)
            (uniformPartitionTime 1 (n + 1) (j + 1)) ω =
        lSum β hβ (n + 1) (j + 1) ω - wMz β hβ (pT (n + 1) (j + 1)) ω
      rw [hp]
      unfold wMz
      rw [hcoe]
    rw [← h2]
    exact h1
  have hint2 : IntervalIntegrable (fun z => (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
      wMz β hβ (pT (n + 1) (j + 1)) ω) volume (pT (n + 1) j) (pT (n + 1) (j + 1)) :=
    (fint β μ _ _).mul_continuousOn continuous_const.continuousOn
  have hint3 : IntervalIntegrable (fun z => (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
      (wMz β hβ (pT (n + 1) (j + 1)) ω - wMz β hβ z ω)) volume (pT (n + 1) j) (pT (n + 1) (j + 1)) :=
    (fint β μ _ _).mul_continuousOn (continuous_const.sub (wMz_cont β hβ ω)).continuousOn
  have hsplit : ∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) * wMz β hβ z ω =
      (∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)) *
        wMz β hβ (pT (n + 1) (j + 1)) ω -
      ∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
          (wMz β hβ (pT (n + 1) (j + 1)) ω - wMz β hβ z ω) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hint2 hint3]
    congr 1
    funext z
    ring
  have hJ : ‖∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
          (wMz β hβ (pT (n + 1) (j + 1)) ω - wMz β hβ z ω)‖ ≤
      cellI β hβ μ (n + 1) j ω := by
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans (le_of_eq ?_)
    unfold cellI
    congr 1
    funext z
    simp only [norm_mul, Real.norm_eq_abs]
  rw [prim_diff β μ (pT (n + 1) j) (pT (n + 1) (j + 1)), hsplit]
  have hrw : (∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)) *
          lSum β hβ (n + 1) (j + 1) ω -
        ((∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)) *
          wMz β hβ (pT (n + 1) (j + 1)) ω -
        ∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
            (wMz β hβ (pT (n + 1) (j + 1)) ω - wMz β hβ z ω)) =
      (∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)) *
        (lSum β hβ (n + 1) (j + 1) ω - wMz β hβ (pT (n + 1) (j + 1)) ω) +
      ∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
            (wMz β hβ (pT (n + 1) (j + 1)) ω - wMz β hβ z ω) := by
    ring
  rw [hrw]
  calc _ ≤ ‖(∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)) *
          (lSum β hβ (n + 1) (j + 1) ω - wMz β hβ (pT (n + 1) (j + 1)) ω)‖ +
        ‖∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
            (wMz β hβ (pT (n + 1) (j + 1)) ω - wMz β hβ z ω)‖ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      · exact hJ

private theorem cellI_meas (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (N j : ℕ)
    (hN : 0 < N) : Measurable (fun ω : Paper.BrownianSample => cellI β hβ μ N j ω) := by
  have hle : pT N j ≤ pT N (j + 1) := pT_le hN j
  unfold cellI
  simp only [intervalIntegral.integral_of_le hle]
  have hF : Measurable (fun p : ℝ × Paper.BrownianSample =>
      |Paper.parisiCDF μ p.1 - Paper.parisiCDF (scalarReference β) p.1| *
        |wMz β hβ (pT N (j + 1)) p.2 - wMz β hβ p.1 p.2|) := by
    have h1 : Measurable (fun p : ℝ × Paper.BrownianSample =>
        |Paper.parisiCDF μ p.1 - Paper.parisiCDF (scalarReference β) p.1|) :=
      continuous_abs.measurable.comp
        (((Paper.parisiCDF_measurable μ).comp measurable_fst).sub
          ((Paper.parisiCDF_measurable (scalarReference β)).comp measurable_fst))
    have h2 : Measurable (fun p : ℝ × Paper.BrownianSample =>
        |wMz β hβ (pT N (j + 1)) p.2 - wMz β hβ p.1 p.2|) :=
      continuous_abs.measurable.comp
        (((wMz_meas β hβ (pT N (j + 1))).comp measurable_snd).sub (wMz_joint β hβ))
    exact h1.mul h2
  exact (hF.stronglyMeasurable.integral_prod_left').measurable

private theorem Qn_meas (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ) :
    Measurable (fun ω : Paper.BrownianSample => Qn β hβ μ n ω) := by
  unfold Qn
  exact Finset.measurable_sum _ (fun j _ => cellI_meas β hβ μ (n + 1) j (Nat.succ_pos n))

private theorem Qn_nonneg (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) : 0 ≤ Qn β hβ μ n ω := by
  unfold Qn
  apply Finset.sum_nonneg
  intro j _
  unfold cellI
  exact intervalIntegral.integral_nonneg (pT_le (Nat.succ_pos n) j)
    (fun z _ => by positivity)

private theorem Qn_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) : Qn β hβ μ n ω ≤ Kc β μ * 2 := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  unfold Qn
  calc ∑ j ∈ Finset.range (n + 1), cellI β hβ μ (n + 1) j ω
      ≤ ∑ j ∈ Finset.range (n + 1), cellA β μ (n + 1) j * 2 :=
        Finset.sum_le_sum (fun j _ =>
          cellI_le β hβ μ (n + 1) j hN ω 2 (fun z _ => wMz_diff_le β hβ _ z ω))
    _ = (∑ j ∈ Finset.range (n + 1), cellA β μ (n + 1) j) * 2 := by rw [Finset.sum_mul]
    _ = Kc β μ * 2 := by rw [sum_cellA]

private theorem Qn_tendsto (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (ω : Paper.BrownianSample) :
    Tendsto (fun n => Qn β hβ μ n ω) atTop (𝓝 0) := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    (wMz_cont β hβ ω).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hK0 := Kc_nonneg β μ
  have hK1 : (0 : ℝ) < Kc β μ + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε / (Kc β μ + 1)) (div_pos hε hK1)
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with n hn
  have hN : 0 < n + 1 := Nat.succ_pos n
  have hcell : ∀ j ∈ Finset.range (n + 1),
      cellI β hβ μ (n + 1) j ω ≤ cellA β μ (n + 1) j * (ε / (Kc β μ + 1)) := by
    intro j hj
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    apply cellI_le β hβ μ (n + 1) j hN ω
    intro z hz
    have hjm := pT_mem hN (show j ≤ n + 1 by omega)
    have hj1m := pT_mem hN (show j + 1 ≤ n + 1 by omega)
    have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hjm.1.trans hz.1, hz.2.trans hj1m.2⟩
    have hdist : dist (pT (n + 1) (j + 1)) z < δ := by
      rw [Real.dist_eq]
      have hs := pT_succ_sub hN j
      have hcast : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1) := by
        push_cast
        ring
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hthis := hδ' (pT (n + 1) (j + 1)) hj1m z hz1 hdist
    rw [Real.dist_eq] at hthis
    exact hthis.le
  have hsum : ∑ j ∈ Finset.range (n + 1), cellI β hβ μ (n + 1) j ω ≤
      (∑ j ∈ Finset.range (n + 1), cellA β μ (n + 1) j) * (ε / (Kc β μ + 1)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hcell
  rw [sum_cellA] at hsum
  have hQ0 := Qn_nonneg β hβ μ n ω
  have hfin : Kc β μ * (ε / (Kc β μ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hK1]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hQ0]
  unfold Qn
  linarith

private theorem pathwise_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ)
    (ω : Paper.BrownianSample) :
    ‖scalarReferenceWeightedLeftSum β hβ μ n ω - scalarReferenceControlShift β μ ω‖ ≤
      Kc β μ * scalarReferencePartialErrorMax β hβ μ n ω + Qn β hβ μ n ω := by
  have hN : 0 < n + 1 := Nat.succ_pos n
  rw [weighted_abel, control_eq_sum β hβ μ (n + 1) hN ω, ← Finset.sum_sub_distrib]
  unfold Qn
  have h1 := norm_sum_le (Finset.range (n + 1))
    (fun j => (scalarReferencePrimitive β μ (pT (n + 1) j) -
          scalarReferencePrimitive β μ (pT (n + 1) (j + 1))) * lSum β hβ (n + 1) (j + 1) ω -
      ∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
        (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) * wMz β hβ z ω)
  have h2 := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range (n + 1)) =>
    cell_term_bound β hβ μ n j (Finset.mem_range.mp hj) ω)
  have h3 : ∑ j ∈ Finset.range (n + 1),
      (|∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)| *
        scalarReferencePartialErrorMax β hβ μ n ω + cellI β hβ μ (n + 1) j ω) =
      (∑ j ∈ Finset.range (n + 1),
        |∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)|) *
        scalarReferencePartialErrorMax β hβ μ n ω +
      ∑ j ∈ Finset.range (n + 1), cellI β hβ μ (n + 1) j ω := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  have h4 : (∑ j ∈ Finset.range (n + 1),
        |∫ z in pT (n + 1) j..pT (n + 1) (j + 1),
          (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)|) *
        scalarReferencePartialErrorMax β hβ μ n ω ≤
      Kc β μ * scalarReferencePartialErrorMax β hβ μ n ω :=
    mul_le_mul_of_nonneg_right (sum_abs_cell_le β μ n) (errMax_nonneg β hβ μ n ω)
  linarith

private theorem first_conjunct (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    TendstoInMeasure Paper.canonicalBrownianMeasure (scalarReferenceWeightedLeftSum β hβ μ)
      atTop (scalarReferenceControlShift β μ) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hQint : Tendsto (fun n => ∫ ω, Qn β hβ μ n ω ∂Paper.canonicalBrownianMeasure) atTop
      (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => Kc β μ * 2)
      (F := fun n ω => Qn β hβ μ n ω) (f := fun _ => (0 : ℝ))
      (fun n => (Qn_meas β hβ μ n).aestronglyMeasurable)
      (integrable_const (μ := Paper.canonicalBrownianMeasure) (Kc β μ * 2))
      (fun n => Eventually.of_forall (fun ω => by
        rw [Real.norm_of_nonneg (Qn_nonneg β hβ μ n ω)]
        exact Qn_le β hβ μ n ω))
      (Eventually.of_forall (fun ω => Qn_tendsto β hβ μ ω))
    simpa using h
  have hK0 := Kc_nonneg β μ
  have hε' : 0 < ε / (2 * (Kc β μ + 1)) := by positivity
  have hE : Tendsto (fun n => Paper.canonicalBrownianMeasure.real
      {ω | ε / (2 * (Kc β μ + 1)) ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω - 0‖})
      atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp
      (scalarReferencePartialErrorMax_tendstoInMeasure β hβ μ)) _ hε'
  have hbound : ∀ n, Paper.canonicalBrownianMeasure.real
      {ω | ε ≤ ‖scalarReferenceWeightedLeftSum β hβ μ n ω - scalarReferenceControlShift β μ ω‖} ≤
      Paper.canonicalBrownianMeasure.real
        {ω | ε / (2 * (Kc β μ + 1)) ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω - 0‖} +
      (∫ ω, Qn β hβ μ n ω ∂Paper.canonicalBrownianMeasure) / (ε / 2) := by
    intro n
    have hsub : {ω | ε ≤ ‖scalarReferenceWeightedLeftSum β hβ μ n ω -
          scalarReferenceControlShift β μ ω‖} ⊆
        {ω | ε / (2 * (Kc β μ + 1)) ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω - 0‖} ∪
          {ω | ε / 2 ≤ Qn β hβ μ n ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have hE0 := errMax_nonneg β hβ μ n ω
      have hEk : Kc β μ * scalarReferencePartialErrorMax β hβ μ n ω ≤
          Kc β μ * (ε / (2 * (Kc β μ + 1))) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [sub_zero, Real.norm_of_nonneg hE0] at h1
        exact h1.le
      have hKε : Kc β μ * (ε / (2 * (Kc β μ + 1))) < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hpw := pathwise_bound β hβ μ n ω
      linarith
    have hmark : Paper.canonicalBrownianMeasure.real
        {ω | ε / 2 ≤ Qn β hβ μ n ω} ≤ (∫ ω, Qn β hβ μ n ω ∂Paper.canonicalBrownianMeasure) / (ε / 2) := by
      have hint : Integrable (fun ω => Qn β hβ μ n ω) Paper.canonicalBrownianMeasure :=
        (integrable_const (μ := Paper.canonicalBrownianMeasure) (Kc β μ * 2)).mono'
          (Qn_meas β hβ μ n).aestronglyMeasurable
          (Eventually.of_forall (fun ω => by
            rw [Real.norm_of_nonneg (Qn_nonneg β hβ μ n ω)]
            exact Qn_le β hβ μ n ω))
      have hm := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall (fun ω => Qn_nonneg β hβ μ n ω)) hint (ε / 2)
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_comm (ε / 2) (Paper.canonicalBrownianMeasure.real
        {ω | ε / 2 ≤ Qn β hβ μ n ω})]
    calc Paper.canonicalBrownianMeasure.real
          {ω | ε ≤ ‖scalarReferenceWeightedLeftSum β hβ μ n ω -
            scalarReferenceControlShift β μ ω‖}
        ≤ Paper.canonicalBrownianMeasure.real
            ({ω | ε / (2 * (Kc β μ + 1)) ≤ ‖scalarReferencePartialErrorMax β hβ μ n ω - 0‖} ∪
              {ω | ε / 2 ≤ Qn β hβ μ n ω}) := measureReal_mono hsub
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add le_rfl hmark)
  refine squeeze_zero (fun n => measureReal_nonneg) hbound ?_
  have hsum := hE.add (hQint.div_const (ε / 2))
  simpa using hsum

end SKUpper

public theorem SKUpper.W.K_I_3_2c_8133e3dcb42a.main :
    SKUpper.ScalarReferenceWeightedLeftSumLimitStatement := by
  unfold SKUpper.ScalarReferenceWeightedLeftSumLimitStatement
  intro β _hβ1 hβ μ
  exact ⟨SKUpper.first_conjunct β hβ μ, SKUpper.scalarReferenceWeightedClock_tendsto β μ⟩
