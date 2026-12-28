module
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import QuantitativeFollowup.VectorConcentratingStieltjes

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped Topology BigOperators NNReal

namespace SKUpper.Marked.FiveScore

private theorem sourceScheduleSubset {k : ℕ} (G : OriginalTree k) :
    range G.level ⊆ range (fun i : Fin (G.depth + 1) => G.level i.val) := by
  rintro _ ⟨n, rfl⟩
  by_cases h : n ≤ G.depth
  · exact ⟨⟨n, by omega⟩, rfl⟩
  · refine ⟨⟨G.depth, by omega⟩, ?_⟩
    apply le_antisymm _ (G.schedule.1 (by omega))
    rw [G.schedule.2.2]
    exact (G.level n).property.1

private theorem sourceMesh_tree_eq {k : ℕ} (G : OriginalTree k) (j : ℕ) :
    (sourceMesh G).tree G j = G :=
  retained_tree G (sourceMesh G) (sourceScheduleSubset G) j

public theorem retained_profile_moment_values {D : Trial} {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) (x : ℝ)
    (hr : AdmissibleRow (twoProbeRow D (sourceAxis ζ color x))) :
    Tendsto (fun j => profileMoment D H ζ color P j x) atTop
      (𝓝 (rootNormalizer (twoProbeRow D (sourceAxis ζ color x)) *
        rowTestValue D (twoProbeRow D (sourceAxis ζ color x)) H.original P)) := by
  let R := twoProbeRow D (sourceAxis ζ color x)
  have h := rounded_numerator_value D H.original P R hr (sourceMesh H.original)
  simpa only [profileMoment, R, sourceMesh_tree_eq H.original] using h

public theorem retained_five_scores_zero_variance (D : Trial) (h : incidentVariance D = 0)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    profileSlopeLimit (profileMoment D H ζ color P)
      (fun x => withinPhysicalSlope D A color P (sourceAxis ζ color x)) := by
  have hrow (η : SourceParameters) : twoProbeRow D η = twoProbeRow D ζ := by
    simp [twoProbeRow, h]
  have hf (j : ℕ) : profileMoment D H ζ color P j = fun _ => profileMoment D H ζ color P j 0 := by
    funext x
    unfold profileMoment
    rw [hrow (sourceAxis ζ color x), hrow (sourceAxis ζ color 0)]
  simp only [withinPhysicalSlope, h, zero_div, zero_mul, mul_zero]
  refine ⟨fun x _ => ?_, continuousOn_const⟩
  have hzero (j : ℕ) : profileSlope (profileMoment D H ζ color P) j x = 0 := by
    unfold profileSlope
    rw [hf j]
    exact congrFun (derivWithin_const _ _) x
  simpa only [hzero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

private theorem continuous_twoProbeClock (D : Trial) (i : Fin ((D.N - 1) + 2))
    (q : Level) : Continuous (fun ζ => (twoProbeRow D ζ).clock i q) := by
  dsimp only [twoProbeRow]
  split_ifs <;> fun_prop

private theorem continuous_twoProbeBondVar (D : Trial) (e : Edge ((D.N - 1) + 2)) :
    Continuous (fun ζ => (twoProbeRow D ζ).bondVar e) := by
  dsimp only [twoProbeRow]
  split_ifs <;> fun_prop

private theorem continuous_twoProbeEnergy (D : Trial) (g : Couplings ((D.N - 1) + 2))
    (σ : SourceSpin D) :
    Continuous (fun z : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) =>
      rowEnergy (twoProbeRow D z.1) g z.2 σ) := by
  unfold rowEnergy
  refine (continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_snd).mul
    continuous_const)).add (continuous_finsetSum _ fun e _ => ?_)
  exact (((Real.continuous_sqrt.comp ((continuous_twoProbeBondVar D e).comp continuous_fst)).mul continuous_const).add
    continuous_const).mul continuous_const |>.mul continuous_const

private theorem continuous_twoProbePotential (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    (g : Couplings ((D.N - 1) + 2)) (a : Level) :
    Continuous (fun z : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) =>
      rowPotential (twoProbeRow D z.1) g a z.2) := by
  let m := (D.N - 1) + 2
  let S := FiniteStateField (Configuration m)
  have hmass (n j : ℕ) : 0 ≤ gridMass (twoProbeRow D (fun _ => 0)) a n j :=
    gridMass_nonneg _ _ _ _
  have hrec (n j : ℕ) :
      Continuous (fun z : SourceParameters × S =>
        rowCascade (twoProbeRow D z.1) g a n (gridMass (twoProbeRow D (fun _ => 0)) a n)
          j z.2) := by
    induction j with
    | zero =>
      let V (ζ : SourceParameters) : S :=
        WithLp.toLp 2 (fun σ => rowEnergy (twoProbeRow D ζ) g 0 σ)
      have hV : Continuous V :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun σ =>
          (continuous_twoProbeEnergy D g σ).comp (continuous_id.prodMk continuous_const)))
      have he (ζ : SourceParameters) (b : S) :
          SpinGlass.AT.gtStateLogPartition (rowEnergy (twoProbeRow D ζ) g 0) b =
            SpinGlass.AT.gtStateLogPartition (fun _ => 0) (b + V ζ) := by
        simp [SpinGlass.AT.gtStateLogPartition, SpinGlass.AT.gtStatePartition, V, add_comm]
        rfl
      change Continuous (fun z : SourceParameters × S =>
        SpinGlass.AT.gtStateLogPartition (rowEnergy (twoProbeRow D z.1) g 0) z.2)
      simp_rw [he]
      exact (SpinGlass.AT.contDiff_gtStateLogPartition _).continuous.comp
        (continuous_snd.add (hV.comp continuous_fst))
    | succ j ih =>
      let v (ζ : SourceParameters) :=
        rowVariance (twoProbeRow D ζ) (dyadicLevel a n (j+1)) (dyadicLevel a n j)
      have hv : Continuous v := continuous_pi (fun i => continuous_real_toNNReal.comp
        ((continuous_twoProbeClock D i _).sub (continuous_twoProbeClock D i _)))
      have hN : Continuous (fun z : SourceParameters × S =>
          (rowFieldEnergy m).comp (rowNoise (v z.1))) :=
        continuous_const.clm_comp (continuous_rowNoise.comp (hv.comp continuous_fst))
      exact continuous_finiteStateGaussianStep_family _
        (fun z : SourceParameters × S =>
          rowCascade (twoProbeRow D z.1) g a n (gridMass (twoProbeRow D (fun _ => 0)) a n) j)
        (ih.comp (continuous_fst.fst.prodMk continuous_snd)) 1
        (fun z => rowCascade_lipschitz _ _ _ _ _ (hmass n) j) _ hN _ continuous_snd
  let u := fun (j : ℕ) (z : SourceParameters × (Fin m → ℝ)) =>
    gridPotential (twoProbeRow D z.1) g a (2^j) (2^j) z.2
  have hmass_eq (ζ : SourceParameters) (n : ℕ) :
      gridMass (twoProbeRow D ζ) a n = gridMass (twoProbeRow D (fun _ => 0)) a n := rfl
  have hu (j : ℕ) : Continuous (u j) := by
    simpa only [u, gridPotential_eq_rowCascade, hmass_eq, Function.comp_def] using
      (hrec (2^j) (2^j)).comp (continuous_fst.prodMk ((rowFieldEnergy m).continuous.comp continuous_snd))
  have hunif : TendstoUniformly u (fun z => rowPotential (twoProbeRow D z.1) g a z.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun j : ℕ => 2 * rowClockBound L * (1/2 : ℝ)^j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (by norm_num : |(1/2 : ℝ)| < 1)).const_mul (2 * rowClockBound L)
    filter_upwards [hlim.eventually_lt_const hε] with j hj z
    rw [Real.dist_eq, abs_sub_comm]
    exact (gridPotential_limit_bound _ (hr z.1) L (hL z.1) g a z.2 j).trans_lt hj
  exact hunif.continuous (Frequently.of_forall hu)

private theorem rowSpinTest_integrable (D : Trial) {k : ℕ} (G : OriginalTree k)
    (R : CascadeRow ((D.N - 1) + 2)) (hr : AdmissibleRow R) (P : SourceTest D k) :
    Integrable (fun y => P (fun i => spinAt (E := VectorBrownianSample ((D.N - 1) + 2))
      (G.labels i) y.2)) (rawLaw R G.level G.tree) := by
  have : IsProbabilityMeasure (rawLaw R G.level G.tree) :=
    (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.2.2.2
      _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hm := (measurable_recordObservation R hr G (Fin.elim0 : Fin 0 → Fin k)
    (Fin.elim0 : Fin 0 → Level))
  have hp : Measurable P := Measurable.of_discrete
  obtain ⟨B, hB⟩ := (Set.finite_range (fun σ => |P σ|)).bddAbove
  exact (integrable_const B).mono'
    (hp.comp ((measurable_fst.comp measurable_snd).comp hm)).aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB ⟨_, rfl⟩)

private theorem rowTest_sub_mul_right (D : Trial) {k : ℕ} (G : OriginalTree k)
    (R : CascadeRow ((D.N - 1) + 2)) (hr : AdmissibleRow R) (F Q : SourceTest D k) (a : ℝ) :
    rowTestValue D R G (fun σ => F σ - Q σ * a) =
      rowTestValue D R G F - rowTestValue D R G Q * a := by
  unfold rowTestValue
  rw [integral_sub (rowSpinTest_integrable D G R hr F)
    ((rowSpinTest_integrable D G R hr Q).mul_const a), integral_mul_const]

public def roundedGraftMoment (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : ℝ :=
  let S := M.row (twoProbeRow D ζ) j
  let G := M.tree B.after.original j
  rootNormalizer S * rowTestValue D S G
    (fun σ => P (σ ∘ B.keep.spin) * sourcePairTest D color (sourceDefect D)
      (meetLevel G.level (G.labels B.first) (G.labels B.second)) (σ B.first) (σ B.second))

public theorem tendsto_roundedGraftMoment (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (hc : Continuous (extendedMean D)) :
    Tendsto (roundedGraftMoment D B ζ color P M) atTop
      (𝓝 (rootNormalizer (twoProbeRow D ζ) * graftValue D ζ color (addressedGraft B) P)) := by
  let R := twoProbeRow D ζ
  let G := B.after.original
  let l := meetLevel G.level (G.labels B.first) (G.labels B.second)
  let Q : SourceTest D B.arity := fun σ => P (σ ∘ B.keep.spin) *
    (sourceProbeFeature D color (σ B.first) * sourceProbeFeature D color (σ B.second))
  let F : SourceTest D B.arity := fun σ => Q σ * sourceRestOverlap D (σ B.first) (σ B.second)
  have htest (q : Level) : (fun σ : Fin B.arity → SourceSpin D =>
      P (σ ∘ B.keep.spin) * sourcePairTest D color (sourceDefect D) q (σ B.first) (σ B.second)) =
      fun σ => F σ - Q σ * extendedMean D q := by
    funext σ
    simp only [F, Q, sourcePairTest, sourceDefect]
    ring
  have hG :
      graftValue D ζ color (addressedGraft B) P =
        rowTestValue D R G F - rowTestValue D R G Q * extendedMean D l := by
    have h := rowTest_sub_mul_right D G R hr F Q (extendedMean D l)
    rw [← htest l] at h
    rw [← h]
    unfold graftValue rowTestValue sourcePairTest sourceDefect sourceRestOverlap sourceProbeFeature
    apply integral_congr_ae
    exact .of_forall fun _ => mul_assoc _ _ _
  have hJ (j : ℕ) :
      roundedGraftMoment D B ζ color P M j =
        (rootNormalizer (M.row R j) * rowTestValue D (M.row R j) (M.tree G j) F) -
        (rootNormalizer (M.row R j) * rowTestValue D (M.row R j) (M.tree G j) Q) *
          extendedMean D (M.round j l) := by
    unfold roundedGraftMoment
    change rootNormalizer (M.row R j) * rowTestValue D (M.row R j) (M.tree G j)
      _ = _
    have hm : meetLevel (M.tree G j).level ((M.tree G j).labels B.first)
        ((M.tree G j).labels B.second) = M.round j l := rfl
    rw [hm, htest, rowTest_sub_mul_right _ _ _ (SKUpper.admissible_rounded _ hr _ _)]
    ring
  change Tendsto (fun j => roundedGraftMoment D B ζ color P M j) atTop _
  simp only [hJ, hG, mul_sub, ← mul_assoc]
  exact (rounded_numerator_value D G F R hr M).sub
    ((rounded_numerator_value D G Q R hr M).mul ((hc.tendsto l).comp (tendsto_rounded M l)))

public theorem source_mesh_strict_order {fixed : Set Level} (M : RetainedMesh fixed) (q r : Level) :
    ∀ᶠ j in atTop, M.round j q < M.round j r ↔ q < r :=
  eventually_round_lt_iff M q r

public theorem source_mesh_right_cdf (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (q : Level) :
    Tendsto (fun j => Paper.parisiCDF (D.profile.val.map (M.round j)) (M.round j q))
      atTop (𝓝 (cdf D q)) :=
  (tendsto_rounded_lower_masses M D.profile.val q).2

private theorem continuous_twoProbeBondLinear (D : Trial) :
    Continuous (fun ζ => rowBondLinear (twoProbeRow D ζ)) := by
  let m := (D.N - 1) + 2
  let K (e : Edge m) : Couplings m →L[ℝ] FiniteStateField (Configuration m) :=
    (ContinuousLinearMap.proj e).smulRight (WithLp.toLp 2 (fun σ : Configuration m =>
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)))
  have he (ζ : SourceParameters) : rowBondLinear (twoProbeRow D ζ) =
      ∑ e : Edge m, Real.sqrt ((twoProbeRow D ζ).bondVar e) • K e := by
    ext g σ
    simp only [sum_apply, smul_apply]
    change (∑ e : Edge m, Real.sqrt ((twoProbeRow D ζ).bondVar e) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) * g e) =
      EuclideanSpace.proj σ (∑ e : Edge m, Real.sqrt ((twoProbeRow D ζ).bondVar e) • K e g)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    change _ = Real.sqrt ((twoProbeRow D ζ).bondVar e) *
      (g e * (Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)))
    ring
  simp_rw [he]
  exact continuous_finsetSum _ fun e _ =>
    (Real.continuous_sqrt.comp (continuous_twoProbeBondVar D e)).smul continuous_const

private theorem twoProbeGrowth_bound (D : Trial) (L : Fin ((D.N - 1) + 2) → ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ, rowGrowth (twoProbeRow D ζ) L ≤ C := by
  have hc (ζ : SourceParameters) :
      rowPotentialConst (twoProbeRow D ζ) L = rowPotentialConst (twoProbeRow D (fun _ => 0)) L := by
    have he : rowEnergy (twoProbeRow D ζ) 0 0 = rowEnergy (twoProbeRow D (fun _ => 0)) 0 0 := by
      funext σ
      simp [rowEnergy, twoProbeRow]
    unfold rowPotentialConst
    rw [he]
  have h : Continuous (fun ζ => rowGrowth (twoProbeRow D ζ) L) := by
    unfold rowGrowth
    simp_rw [hc]
    exact (continuous_const.add ((continuous_twoProbeBondLinear D).norm)).add continuous_const
  obtain ⟨C,hC⟩ := (isCompact_range h).bddAbove
  exact ⟨max 0 C, le_max_left _ _, fun ζ => (hC ⟨ζ,rfl⟩).trans (le_max_right _ _)⟩

private theorem continuous_twoProbeEdgeField (D : Trial) (a b : Level)
    (w : VectorBrownianSample ((D.N - 1) + 2)) :
    Continuous (fun p : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) =>
      edgeField (twoProbeRow D p.1) a p.2 w b) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_snd).add
    ((Paper.continuous_canonicalBrownian (w i)).comp (continuous_real_toNNReal.comp
      (((continuous_twoProbeClock D i b).sub (continuous_twoProbeClock D i a)).comp continuous_fst)))

private theorem twoProbeClock_le_zeroParam (D : Trial) (ζ : SourceParameters)
    (i : Fin ((D.N - 1) + 2)) (q : Level) :
    (twoProbeRow D ζ).clock i q ≤ (twoProbeRow D (fun _ => 0)).clock i q := by
  dsimp only [twoProbeRow]
  split_ifs <;> first | exact le_rfl | (
    rw [show ((0 : Level) : ℝ) = 0 from rfl, sub_zero]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (extendedMean_mem_unit D q).1
    apply mul_le_mul_of_nonneg_right _ (Marked.incidentVariance_nonneg D)
    exact sub_le_self 1 (Subtype.property (ζ _)).1)

private theorem twoProbeNoise_bound (D : Trial) (ζ : SourceParameters)
    (w : VectorBrownianSample ((D.N - 1) + 2)) :
    rowNoiseSize (twoProbeRow D ζ) w ≤ rowNoiseSize (twoProbeRow D (fun _ => 0)) w := by
  have hh : rowHorizon (twoProbeRow D ζ) ≤ rowHorizon (twoProbeRow D (fun _ => 0)) := by
    unfold rowHorizon
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      Real.toNNReal_mono (twoProbeClock_le_zeroParam D ζ i 1))
  unfold rowNoiseSize rowPathSize
  apply Finset.sum_le_sum
  intro i _
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro u
  change ‖Paper.canonicalBrownian (rowHorizon (twoProbeRow D ζ) * (u : ℝ).toNNReal) (w i)‖ ≤ _
  have hu : (u : ℝ).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_mono u.property.2
  exact canonicalBrownian_le_pathSize _ (rowHorizon_pos _)
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans (mul_le_of_le_one_right (by positivity) hu)) _

private theorem continuous_twoProbeEdgeWeight (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    (g : Couplings ((D.N - 1) + 2)) (a b : Level) (w : VectorBrownianSample ((D.N - 1) + 2)) :
    Continuous (fun p : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) =>
      edgeLogWeight (twoProbeRow D p.1) g a b p.2 w) := by
  by_cases hab : a = b
  · simpa only [edgeLogWeight, ite_eq_left hab] using continuous_const
  let f := fun (p : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ)) q =>
    rowPotential (twoProbeRow D p.1) g q (edgeField (twoProbeRow D p.1) a p.2 w q)
  have hf q : Continuous (fun p => f p q) :=
    (continuous_twoProbePotential D hr L hL g q).comp
      (continuous_fst.prodMk (continuous_twoProbeEdgeField D a q w))
  have hi : Continuous (fun p => ∫ q in Ioo a b, f p q ∂freeMeasure D) := by
    have : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
    obtain ⟨C,hC,hg⟩ := twoProbeGrowth_bound D L
    rw [continuous_iff_continuousAt]
    intro p
    let B := C * (1 + ‖g‖ + (‖p.2‖ + 1 + rowNoiseSize (twoProbeRow D (fun _ => 0)) w))
    refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B)
      (.of_forall fun q => (hf q).continuousAt)
    · exact .of_forall fun u => (measurable_edgePotential (twoProbeRow D u.1) (hr u.1) a
        measurable_const measurable_const measurable_const measurable_id).aestronglyMeasurable
    · have ht : Continuous (fun u : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) => ‖u.2‖) :=
        continuous_snd.norm
      filter_upwards [(ht.tendsto p).eventually_lt_const (lt_add_one ‖p.2‖)] with u hu
      apply Eventually.of_forall
      intro q
      let R := twoProbeRow D u.1
      let y := edgeField R a u.2 w q
      have hb := rowPotential_abs_bound R (hr u.1) L (hL u.1) g q y
      have hsize := (norm_edgeField_le R (hr u.1) a q u.2 w).trans
        (add_le_add hu.le (twoProbeNoise_bound D u.1 w))
      have h₀ := rowPotentialConst_nonneg R L
      have hc₁ : rowPotentialConst R L ≤ C := by
        have := hg u.1
        dsimp [rowGrowth, R] at this ⊢
        linarith [norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy ((D.N - 1) + 2))]
      have hc₂ : ‖rowBondLinear R‖ ≤ C := by
        have := hg u.1
        dsimp [rowGrowth, R] at this ⊢
        linarith [norm_nonneg (rowFieldEnergy ((D.N - 1) + 2))]
      have hc₃ : ‖rowFieldEnergy ((D.N - 1) + 2)‖ ≤ C := by
        have := hg u.1
        dsimp [rowGrowth, R] at this
        linarith [norm_nonneg (rowBondLinear R)]
      rw [Real.norm_eq_abs]
      refine hb.trans ((add_le_add (add_le_add hc₁ (mul_le_mul_of_nonneg_right hc₂ (norm_nonneg g)))
        (mul_le_mul hc₃ hsize (norm_nonneg y) hC)).trans_eq ?_)
      dsimp [B]
      ring
  unfold edgeLogWeight
  simp only [ite_eq_right hab]
  change Continuous (fun p : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) =>
    (D.profile.val : Measure Level).real (Iio b) * f p b -
      cdf D a * rowPotential (twoProbeRow D p.1) g a p.2 -
      ∫ q in Ioo a b, f p q ∂freeMeasure D)
  exact (((hf b).const_mul ((D.profile.val : Measure Level).real (Iio b))).sub
    ((continuous_twoProbePotential D hr L hL g a).const_mul (cdf D a))).sub hi

private theorem continuous_twoProbeTreeWeight (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    (g : Couplings ((D.N - 1) + 2)) (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (w : TreeRecord ((D.N - 1) + 2) T) :
    Continuous (fun p : SourceParameters × (Fin ((D.N - 1) + 2) → ℝ) =>
      rowTreeWeight (twoProbeRow D p.1) g q T p.2 w) := by
  induction T with
  | leaf =>
    apply Continuous.div (Real.continuous_exp.comp (continuous_twoProbeEnergy D g w))
      (continuous_finsetSum _ (fun σ _ => Real.continuous_exp.comp (continuous_twoProbeEnergy D g σ)))
    intro p
    exact (rowPartition_pos (twoProbeRow D p.1) g p.2).ne'
  | fork S U iS iU => exact (iS w.1).mul (iU w.2)
  | @advance d U ih =>
    exact (Real.continuous_exp.comp (continuous_twoProbeEdgeWeight D hr L hL g (q (d+1)) (q d) w.1)).mul
      ((ih w.2).comp (continuous_fst.prodMk (continuous_twoProbeEdgeField D _ _ w.1)))

private theorem twoProbeTreeNoise_bound (D : Trial) (ζ : SourceParameters)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (w : TreeRecord ((D.N - 1) + 2) T) :
    treeNoiseSize (twoProbeRow D ζ) T w ≤ treeNoiseSize (twoProbeRow D (fun _ => 0)) T w := by
  induction T with
  | leaf => exact le_rfl
  | fork S U iS iU => exact add_le_add (iS w.1) (iU w.2)
  | advance U ih => exact add_le_add (twoProbeNoise_bound D ζ w.1) (ih w.2)

private def numeratorDensity (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (ζ : SourceParameters) (w : Couplings ((D.N - 1) + 2) × TreeRecord ((D.N - 1) + 2) G.tree) : ℝ :=
  let R := twoProbeRow D ζ
  Real.exp (D.s * rowPotential R w.1 0 0) * rowTreeWeight R w.1 G.level G.tree 0 w.2 *
    P (fun i => spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels i) w.2)

private theorem positive_rowNormalizer {m : ℕ} {R : CascadeRow m} (hr : AdmissibleRow R) :
    0 < rootNormalizer R :=
  (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.2.2.1

private theorem numerator_eq_reference_integral (D : Trial) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ)) :
    rootNormalizer (twoProbeRow D ζ) * rowTestValue D (twoProbeRow D ζ) G P =
      ∫ w, numeratorDensity D G P ζ w
        ∂(couplingLaw ((D.N - 1) + 2)).prod (referenceContinuation ((D.N - 1) + 2) G.tree) := by
  let R := twoProbeRow D ζ
  have hH : Measurable (fun w : Couplings ((D.N - 1) + 2) × TreeRecord ((D.N - 1) + 2) G.tree =>
      oldWeight R w.1 * rowTreeWeight R w.1 G.level G.tree 0 w.2) :=
    ((measurable_oldWeight R hr).comp measurable_fst).mul
    (measurable_rowTreeWeight R hr G.level G.tree measurable_fst
      (measurable_const (a := (0 : Fin ((D.N - 1) + 2) → ℝ))) measurable_snd)
  unfold rowTestValue
  rw [rawLaw_eq_density R hr, integral_withDensity_eq_integral_toReal_smul
    hH.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  have hz := mul_nonneg (oldWeight_nonneg R hr z.1) (rowTreeWeight_nonneg R z.1 G.level G.tree 0 z.2)
  dsimp only
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  unfold numeratorDensity oldWeight
  have hpos := positive_rowNormalizer hr
  change rootNormalizer R *
    ((Real.exp (D.s * rowPotential R z.1 0 0) / rootNormalizer R) *
      rowTreeWeight R z.1 G.level G.tree 0 z.2 * _) = _
  field_simp [show rootNormalizer R ≠ 0 from hpos.ne']
  change _ = _ * Real.exp (D.s * rowPotential R z.1 0 0) * rowTreeWeight R z.1 G.level G.tree 0 z.2
  ring

private theorem measurable_numeratorDensity (D : Trial) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ)) :
    Measurable (numeratorDensity D G P ζ) := by
  let R := twoProbeRow D ζ
  have hp : Measurable P := Measurable.of_discrete
  have h := measurable_recordObservation R hr G (Fin.elim0 : Fin 0 → Fin k) (Fin.elim0 : Fin 0 → Level)
  exact (((measurable_rootExp R hr).comp measurable_fst).mul
    (measurable_rowTreeWeight R hr G.level G.tree measurable_fst measurable_const measurable_snd)).mul
    (hp.comp ((measurable_fst.comp measurable_snd).comp h))

public theorem continuous_twoProbeNumerator (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) :
    Continuous (fun ζ => rootNormalizer (twoProbeRow D ζ) * rowTestValue D (twoProbeRow D ζ) G P) := by
  simp_rw [fun ζ => numerator_eq_reference_integral D G P ζ (hr ζ)]
  let m := (D.N - 1) + 2
  let R₀ := twoProbeRow D (fun _ => 0)
  have : IsFiniteMeasure (referenceContinuation m G.tree) := finite_referenceContinuation G.tree
  obtain ⟨C, hC, hG⟩ := twoProbeGrowth_bound D L
  obtain ⟨B, hB⟩ := (Set.finite_range (fun σ => |P σ|)).bddAbove
  let c := (treeAdvanceCount G.tree : ℝ) * (3 * C)
  let bound (w : Couplings m × TreeRecord m G.tree) :=
    (B * Real.exp (C+c)) * (Real.exp ((C+c)*‖w.1‖) *
      Real.exp (c*treeNoiseSize R₀ G.tree w.2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [continuous_iff_continuousAt]
  intro ζ
  apply continuousAt_of_dominated (bound := bound)
  · exact .of_forall fun η => (measurable_numeratorDensity D G P η (hr η)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro η
    apply Eventually.of_forall
    intro w
    let R := twoProbeRow D η
    have ht : rowTreeWeight R w.1 G.level G.tree 0 w.2 ≤
        Real.exp (c * (1 + ‖w.1‖ + treeNoiseSize R₀ G.tree w.2)) := by
      apply (rowTreeWeight_le R (hr η) L (hL η) w.1 G.level G.tree 0 w.2).trans
      apply Real.exp_le_exp.mpr
      rw [norm_zero, add_zero]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hG η) (by norm_num)) (Nat.cast_nonneg _))
        (add_le_add le_rfl (twoProbeTreeNoise_bound D η G.tree w.2))
        (by positivity [treeNoiseSize_nonneg R G.tree w.2]) hc
    have he : Real.exp (D.s * rowPotential R w.1 0 0) ≤ Real.exp (C + C * ‖w.1‖) := by
      apply (rootExp_le R (hr η) L (hL η) w.1).trans
      apply Real.exp_le_exp.mpr
      have h := hG η
      change rowPotentialConst R L + ‖rowBondLinear R‖ + ‖rowFieldEnergy m‖ ≤ C at h
      have h₀ : rowPotentialConst R L ≤ C := by
        linarith [norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy m)]
      have h₁ : ‖rowBondLinear R‖ ≤ C := by
        linarith [rowPotentialConst_nonneg R L, norm_nonneg (rowFieldEnergy m)]
      exact add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ (norm_nonneg w.1))
    simp only [numeratorDensity, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (rowTreeWeight_nonneg (twoProbeRow D η) w.1 G.level G.tree 0 w.2)]
    refine (mul_le_mul (mul_le_mul he ht (rowTreeWeight_nonneg R w.1 G.level G.tree 0 w.2)
      (Real.exp_pos _).le) (hB ⟨_,rfl⟩) (abs_nonneg _) (by positivity)).trans_eq ?_
    simp only [bound, mul_add, add_mul, mul_one, Real.exp_add]
    ring
  · exact ((integrable_exp_couplingNorm m (add_nonneg hC hc)).mul_prod
      (integrable_exp_treeNoiseSize R₀ G.tree c)).const_mul _
  · apply Eventually.of_forall
    intro w
    have hp := (continuous_twoProbePotential D hr L hL w.1 0).comp
      (continuous_id.prodMk (continuous_const (y := (0 : Fin m → ℝ))))
    have ht := (continuous_twoProbeTreeWeight D hr L hL w.1 G.level G.tree w.2).comp
      (continuous_id.prodMk (continuous_const (y := (0 : Fin m → ℝ))))
    exact (((Real.continuous_exp.comp (hp.const_mul D.s)).mul ht).mul continuous_const).continuousAt

private theorem rootNormalizer_mul_one_test (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ζ : SourceParameters) (hr : AdmissibleRow (twoProbeRow D ζ)) :
    rowTestValue D (twoProbeRow D ζ) G (fun _ => 1) = 1 := by
  have : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) :=
    (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold rowTestValue
  simp

private theorem continuous_twoProbeRoot (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    {k : ℕ} (G : OriginalTree k) :
    Continuous (fun ζ => rootNormalizer (twoProbeRow D ζ)) := by
  simpa only [fun ζ => rootNormalizer_mul_one_test D G ζ (hr ζ), mul_one] using
    continuous_twoProbeNumerator D hr L hL G (fun _ => 1)

private theorem addressedGraft_eq_rowTest (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    graftValue D ζ color (addressedGraft B) P =
      rowTestValue D (twoProbeRow D ζ) B.after.original
        (insertedTest B P (sourcePairTest D color (sourceDefect D))) := by
  unfold graftValue rowTestValue
  apply integral_congr_ae
  exact .of_forall fun _ => mul_assoc _ _ _

private theorem continuous_addressedGraft (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2) (P : SourceTest D k) :
    Continuous (fun ζ => graftValue D ζ color (addressedGraft B) P) := by
  let Q := insertedTest B P (sourcePairTest D color (sourceDefect D))
  have h (ζ : SourceParameters) : graftValue D ζ color (addressedGraft B) P =
      (rootNormalizer (twoProbeRow D ζ) * rowTestValue D (twoProbeRow D ζ) B.after.original Q) /
        rootNormalizer (twoProbeRow D ζ) := by
    rw [addressedGraft_eq_rowTest]
    simp only [mul_div_cancel_left₀ _ (positive_rowNormalizer (hr ζ)).ne', Q]
  simp_rw [h]
  exact (continuous_twoProbeNumerator D hr L hL B.after.original Q).div
    (continuous_twoProbeRoot D hr L hL B.after.original) (fun ζ => (positive_rowNormalizer (hr ζ)).ne')

private theorem abs_addressedGraft_le (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (C : ℝ) (hC : 0 ≤ C) (hP : ∀ σ, |P σ| ≤ C) :
    |graftValue D ζ color (addressedGraft B) P| ≤ C * 2 := by
  let G := B.after.original
  have : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) :=
    (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  rw [addressedGraft_eq_rowTest]
  unfold rowTestValue
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * 2) (.of_forall fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    unfold insertedTest
    dsimp only
    rw [abs_mul]
    exact mul_le_mul (hP _) (abs_sourcePairTest_le _ _ _ _ _) (abs_nonneg _) hC
  · change C * 2 * (rawLaw (twoProbeRow D ζ) G.level G.tree).real univ = C * 2
    rw [probReal_univ, mul_one]

private theorem continuous_sourceAxis (ζ : SourceParameters) (color : Fin 2) :
    Continuous (sourceAxis ζ color) := by
  apply continuous_pi
  intro i
  by_cases h : i = color
  · subst i
    simpa [sourceAxis, sourceParameter] using (continuous_projIcc : Continuous (sourceParameter))
  · simpa [sourceAxis, Function.update_of_ne h] using (continuous_const (y := ζ i) (X := ℝ))

public theorem continuous_withinPhysicalSlope (D : Trial)
    (hr : ∀ ζ, AdmissibleRow (twoProbeRow D ζ))
    (L : Fin ((D.N - 1) + 2) → ℝ≥0) (hL : ∀ ζ i, LipschitzWith (L i) ((twoProbeRow D ζ).clock i))
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (color : Fin 2) (P : SourceTest D k)
    (hInt : ∀ ζ, RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P)) :
    Continuous (fun ζ => withinPhysicalSlope D A color P ζ) := by
  classical
  let F := fun ζ => rankedSourceTests D A ζ color P
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  have : IsFiniteMeasure ω := finite_addressRankMeasure D H.skeleton
  have : IsFiniteMeasure ν := by unfold ν freeRanks; infer_instance
  obtain ⟨C, hC⟩ := (Set.finite_range (fun σ => |P σ|)).bddAbove
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  have hg ζ (Q : AddressedAppend H) : |graftValue D ζ color (addressedGraft Q) P| ≤ B * 2 :=
    abs_addressedGraft_le D Q ζ color P (hr ζ) B hB (fun σ => (hC ⟨σ,rfl⟩).trans (le_max_right _ _))
  have hh (Q : AddressedAppend H) : Continuous (fun ζ => graftValue D ζ color (addressedGraft Q) P) :=
    continuous_addressedGraft D hr L hL Q color P
  have cOld i j : Continuous (fun ζ => if i = j then 0 else (F ζ).oldPair i j) := by
    by_cases h : i = j
    · simpa only [ite_eq_left h] using continuous_const
    · simpa only [F, rankedSourceTests, ite_eq_right h, dite_eq_left h] using hh (A.oldPair i j h)
  have cFresh i : Continuous (fun ζ => ∫ a, (F ζ).oldFresh i a ∂ω) := by
    refine continuous_of_dominated (bound := fun _ => B * 2)
      (fun ζ => ((hInt ζ).1 i).aestronglyMeasurable) (fun ζ => .of_forall fun a => ?_)
      (integrable_const _) (.of_forall fun a => hh (A.oldFresh i a))
    rw [Real.norm_eq_abs]
    exact hg ζ _
  have hSep ζ : (∫ a, (∫ b, (F ζ).separate a b ∂ω) ∂ω) =
      ∫ p, (F ζ).separate p.1 p.2 ∂ω.prod ω :=
    (integral_prod _ (hInt ζ).2.1).symm
  have cSeparate : Continuous (fun ζ => ∫ p, (F ζ).separate p.1 p.2 ∂ω.prod ω) := by
    refine continuous_of_dominated (bound := fun _ => B * 2)
      (fun ζ => (hInt ζ).2.1.aestronglyMeasurable) (fun ζ => .of_forall fun p => ?_)
      (integrable_const _) (.of_forall fun p => hh (A.separate p.1 p.2))
    rw [Real.norm_eq_abs]
    exact hg ζ _
  let aTime := fun a => (choiceAddress D H.skeleton a).2
  have cSame : Continuous (fun ζ => ∫ a, cdf D (aTime a) * (F ζ).same a ∂ω) := by
    refine continuous_of_dominated (bound := fun _ => B * 2)
      (fun ζ => (hInt ζ).2.2.1.aestronglyMeasurable) (fun ζ => .of_forall fun a => ?_)
      (integrable_const _) (.of_forall fun a => (hh (A.same a)).const_mul _)
    have hn : 0 ≤ cdf D (aTime a) := Paper.parisiCDF_nonneg _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, ← one_mul (B * 2)]
    exact mul_le_mul (Paper.parisiCDF_le_one _ _) (hg ζ _) (abs_nonneg _) zero_le_one
  let Q (ζ : SourceParameters) (p : AddressChoice H.vertices × ℝ) :=
    if aTime p.1 < freeQuantile D p.2 then (F ζ).branch p.1 p.2 else 0
  have hBranch ζ : (∫ a, (∫ w in {w | aTime a < freeQuantile D w}, (F ζ).branch a w ∂ν) ∂ω) =
      ∫ p, Q ζ p ∂ω.prod ν := by
    rw [integral_prod _ (hInt ζ).2.2.2.1]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    have hs : MeasurableSet {w | aTime a < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
    simpa only [Set.indicator, Set.mem_ofPred_eq] using
      (integral_indicator (μ := ν) (f := fun w => (F ζ).branch a w) hs).symm
  have cBranch : Continuous (fun ζ => ∫ p, Q ζ p ∂ω.prod ν) := by
    refine continuous_of_dominated (bound := fun _ => B * 2)
      (fun ζ => (hInt ζ).2.2.2.1.aestronglyMeasurable) (fun ζ => .of_forall fun p => ?_)
      (integrable_const _) (.of_forall fun p => ?_)
    · rw [Real.norm_eq_abs]
      unfold Q
      split_ifs
      · exact hg ζ _
      · simp [abs_zero, mul_nonneg hB (by norm_num : (0 : ℝ) ≤ 2)]
    · unfold Q
      split_ifs
      · exact hh (A.branch p.1 p.2)
      · exact continuous_const
  have hE : Continuous (fun ζ =>
      rankedSourceEvaluation D H.skeleton { F ζ with independent := fun _ => 0 }) := by
    simp only [rankedSourceEvaluation, integral_zero, mul_zero, add_zero]
    change Continuous (fun ζ => (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else (F ζ).oldPair i j) -
      2 * (∑ i : Fin k, ∫ a, (F ζ).oldFresh i a ∂ω) +
      (∫ a, (∫ b, (F ζ).separate a b ∂ω) ∂ω) +
      (∫ a, cdf D (aTime a) * (F ζ).same a ∂ω) +
      (∫ a, (∫ w in {w | aTime a < freeQuantile D w}, (F ζ).branch a w ∂ν) ∂ω))
    simp only [hSep, hBranch]
    exact (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => cOld i j).sub
      ((continuous_finsetSum _ fun i _ => cFresh i).const_mul 2)).add cSeparate |>.add cSame).add cBranch
  exact (continuous_twoProbeRoot D hr L hL H.original).mul (hE.const_mul _)

private def interpolateGaps (A : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ A then f x else
    f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) /
      (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))

private theorem monotoneOn_interpolateGaps {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (interpolateGaps A f) (Icc (0 : ℝ) 1) := by
  classical
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      f (l x) ≤ interpolateGaps A f x ∧ interpolateGaps A f x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [interpolateGaps, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      change _ ≤ (if x ∈ A then f x else _) ∧ (if x ∈ A then f x else _) ≤ _
      simp only [ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  intro x hx y hy hxy
  by_cases h : ∃ a ∈ A, a ∈ Icc x y
  · obtain ⟨a, ha, haxy⟩ := h
    have hxle : r x ≤ a := (hr x hx).2 ⟨ha, haxy.1⟩
    have hyle : a ≤ l y := (hl y hy).2 ⟨ha, haxy.2⟩
    exact (hspan x hx).2.trans ((hf (hr x hx).1.1 (hl y hy).1.1 (hxle.trans hyle)).trans
      (hspan y hy).1)
  · have hxA : x ∉ A := fun h' => h ⟨x, h', le_rfl, hxy⟩
    have hyA : y ∉ A := fun h' => h ⟨y, h', hxy, le_rfl⟩
    have hL : A ∩ Iic x = A ∩ Iic y := by
      refine le_antisymm (fun a ha => ⟨ha.1, ha.2.trans hxy⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, h', ha.2⟩)⟩
    have hR : A ∩ Ici y = A ∩ Ici x := by
      refine le_antisymm (fun a ha => ⟨ha.1, hxy.trans ha.2⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, ha.2, h'⟩)⟩
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [interpolateGaps, ite_eq_right hxA, ite_eq_right hyA, ← hL, hR]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem interpolateGaps_sub_affine {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (c : ℝ) (x : Level) :
    interpolateGaps A (fun y => c * y - f y) x =
      c * (x : ℝ) - interpolateGaps A f x := by
  classical
  unfold interpolateGaps
  by_cases hx : (x : ℝ) ∈ A
  · simp only [ite_eq_left hx]
  · simp only [ite_eq_right hx]
    let l := sSup (A ∩ Iic (x : ℝ))
    let r := sInf (A ∩ Ici (x : ℝ))
    have hl := ((hA.inter_right isClosed_Iic).isGreatest_sSup
      (show (A ∩ Iic (x : ℝ)).Nonempty from ⟨0, h₀, x.property.1⟩)).1
    have hr := ((hA.inter_right isClosed_Ici).isLeast_sInf
      (show (A ∩ Ici (x : ℝ)).Nonempty from ⟨1, h₁, x.property.2⟩)).1
    have hne : r - l ≠ 0 := by
      intro hz
      have he : l = (x : ℝ) := by
        change l ∈ A ∩ Iic (x : ℝ) at hl
        change r ∈ A ∩ Ici (x : ℝ) at hr
        have hleft : l ≤ (x : ℝ) := hl.2
        have hright : (x : ℝ) ≤ r := hr.2
        linarith
      exact hx (he ▸ hl.1)
    change c * l - f l + ((x : ℝ) - l) / (r - l) * (c * r - f r - (c * l - f l)) =
      c * (x : ℝ) - (f l + ((x : ℝ) - l) / (r - l) * (f r - f l))
    field_simp
    ring

private theorem freeSupport_terminal_gap {D : Trial} {C : ℝ → ℝ} (hD : Penalized D C) :
    ∀ q ∈ freeSupport D, 1 - expectedSelfOverlap D q ≤ 2 * (1 - (q : ℝ)) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith [hD.1]
  have h₁ := penalized_quantile D C hD ht
  let Good : Set Level := {q | 1 - expectedSelfOverlap D q ≤ 2 * (1 - (q : ℝ))}
  have hclosed : IsClosed Good := isClosed_le
    (continuous_const.sub (QuantitativeFollowup.continuous_vectorMeanOverlap
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)))
    ((continuous_const.sub continuous_subtype_val).const_mul 2)
  have h₂ : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ∈ Good := by
    filter_upwards [h₁, ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) (1-D.s)) measurableSet_Ioo]
      with w hw hmem
    have hC := (hD.2.1.2.2 w hmem).2
    change 2 * (freeQuantile D w : ℝ) = expectedSelfOverlap D (freeQuantile D w) + C w at hw
    change 1 - expectedSelfOverlap D (freeQuantile D w) ≤ 2 * (1 - (freeQuantile D w : ℝ))
    linarith
  have hm : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have h₃ := (ae_map_iff hm.aemeasurable hclosed.measurableSet).2 h₂
  rw [SKUpper.freeQuantile_map D] at h₃
  exact Measure.support_subset_of_isClosed hclosed h₃

private theorem penalized_extendedMean_regularity {D : Trial} {C : ℝ → ℝ} (hD : Penalized D C) :
    Monotone (extendedMean D) ∧ ∃ L : ℝ≥0, LipschitzWith L (extendedMean D) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith [hD.1]
  let A := clockAnchors D
  have hAclosed : IsClosed A :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hAsub : A ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | h)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl <;> norm_num
  have hA := isCompact_Icc.of_isClosed_subset hAclosed hAsub
  have h₀ : (0 : ℝ) ∈ A := by simp [A, clockAnchors]
  have h₁ : (1 : ℝ) ∈ A := by simp [A, clockAnchors]
  have hzero : expectedSelfOverlap D 0 = 0 :=
    QuantitativeFollowup.vectorMeanOverlap_zero _ _ _ _ _
  have hm : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht
  obtain ⟨L, hL⟩ := QuantitativeFollowup.exists_lipschitz_vectorMeanOverlapReal (n := D.N)
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht
  let M : ℝ≥0 := max 2 L
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast (le_max_left (2 : ℝ≥0) L)
  have hML : (L : ℝ) ≤ M := by exact_mod_cast le_max_right (2 : ℝ≥0) L
  have hnorm (p q : Level) (hpq : p ≤ q) :
      expectedSelfOverlap D q - expectedSelfOverlap D p ≤ (L : ℝ) * ((q : ℝ) - (p : ℝ)) := by
    have h := hL.dist_le_mul (q : ℝ) (p : ℝ)
    simp only [Real.dist_eq, QuantitativeFollowup.vectorMeanOverlapReal, projIcc_val] at h
    change |expectedSelfOverlap D q - expectedSelfOverlap D p| ≤ _ at h
    rwa [abs_of_nonneg (sub_nonneg.mpr (hm hpq)),
      abs_of_nonneg (sub_nonneg.mpr (show (p : ℝ) ≤ q from hpq))] at h
  have hanchor (q : Level) (hq : q ≠ 1) : anchorMean D q = expectedSelfOverlap D q := by
    have hq₁ : (q : ℝ) ≠ 1 := fun h => hq (Subtype.ext h)
    by_cases hq₀ : (q : ℝ) = 0
    · have he : q = 0 := Subtype.ext hq₀
      simp [anchorMean, he, hzero]
    · simp [anchorMean, hq₁, hq₀, projIcc_val]
  have hpair (p q : Level) (hp : (p : ℝ) ∈ A) (hpq : p ≤ q) :
      0 ≤ anchorMean D q - anchorMean D p ∧
        anchorMean D q - anchorMean D p ≤ (M : ℝ) * ((q : ℝ) - (p : ℝ)) := by
    by_cases hq : q = 1
    · subst q
      by_cases hp₁ : p = 1
      · subst p
        simp
      · rw [hanchor p hp₁]
        have hunit := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
          D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
        rw [show ((1 : Level) : ℝ) = 1 from rfl, show anchorMean D 1 = 1 by simp [anchorMean]]
        refine ⟨sub_nonneg.mpr hunit.2, ?_⟩
        have hh : 1 - expectedSelfOverlap D p ≤ 2 * (1 - (p : ℝ)) := by
          rcases hp with hp | hp
          · obtain ⟨r, hr, he⟩ := hp
            exact (Subtype.ext he : r = p) ▸ freeSupport_terminal_gap hD r hr
          · simp only [mem_insert_iff, mem_singleton_iff] at hp
            rcases hp with hp | hp
            · have he : p = 0 := Subtype.ext hp
              simp [he, hzero]
            · exact (hp₁ (Subtype.ext hp)).elim
        exact hh.trans (mul_le_mul_of_nonneg_right hM₂ (sub_nonneg.mpr p.property.2))
    · have hp₁ : p ≠ 1 := by
        intro he
        apply hq
        exact le_antisymm q.property.2 (he ▸ hpq)
      rw [hanchor p hp₁, hanchor q hq]
      exact ⟨sub_nonneg.mpr (hm hpq),
        (hnorm p q hpq).trans (mul_le_mul_of_nonneg_right hML (sub_nonneg.mpr hpq))⟩
  have ha : MonotoneOn (anchorMean D) A := by
    intro p hp q hq hpq
    exact sub_nonneg.mp (hpair ⟨p,hAsub hp⟩ ⟨q,hAsub hq⟩ hp hpq).1
  have hb : MonotoneOn (fun q => (M : ℝ) * q - anchorMean D q) A := by
    intro p hp q hq hpq
    have hh := (hpair ⟨p,hAsub hp⟩ ⟨q,hAsub hq⟩ hp hpq).2
    change anchorMean D q - anchorMean D p ≤ (M : ℝ) * (q-p) at hh
    dsimp only
    linarith
  have hmo : Monotone (extendedMean D) := fun p q hpq =>
    monotoneOn_interpolateGaps hA h₀ h₁ ha p.property q.property hpq
  have hd (p q : Level) (hpq : p ≤ q) :
      extendedMean D q - extendedMean D p ≤ (M : ℝ) * ((q : ℝ) - (p : ℝ)) := by
    have h := monotoneOn_interpolateGaps hA h₀ h₁ hb p.property q.property hpq
    rw [interpolateGaps_sub_affine hA h₀ h₁ _ p, interpolateGaps_sub_affine hA h₀ h₁ _ q] at h
    change (M : ℝ) * (p : ℝ) - extendedMean D p ≤ (M : ℝ) * (q : ℝ) - extendedMean D q at h
    linarith
  refine ⟨hmo, M, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  rcases le_total q p with hpq | hpq
  · simpa only [Real.dist_eq, Subtype.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (q : ℝ) ≤ p from hpq)),
      abs_of_nonneg (sub_nonneg.mpr (hmo hpq))] using hd q p hpq
  · rw [dist_comm (extendedMean D p), dist_comm p q]
    simpa only [Real.dist_eq, Subtype.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (p : ℝ) ≤ q from hpq)),
      abs_of_nonneg (sub_nonneg.mpr (hmo hpq))] using hd p q hpq

private theorem extendedMean_regularity {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) :
    Monotone (extendedMean D) ∧ ∃ L : ℝ≥0, LipschitzWith L (extendedMean D) := by
  have h := domain.2.2.2.2
  cases tag with
  | ordinary =>
    have e : extendedMean D = fun q : Level => (q : ℝ) :=
      funext (RootCovariance.extendedMean_eq_level_of_ordinary h.1 h.2.1)
    rw [e]
    exact ⟨fun _ _ h => h, 1, LipschitzWith.subtype_val _⟩
  | hard =>
    obtain ⟨μ, _, _, hc⟩ := h.2.2
    exact penalized_extendedMean_regularity hc
  | middle =>
    obtain ⟨_, μ, _, hc⟩ := h.2.2
    exact penalized_extendedMean_regularity hc

private theorem twoProbeClock_uniformLipschitz (D : Trial) {L : ℝ≥0}
    (hL : LipschitzWith L (extendedMean D)) :
    ∃ M : Fin ((D.N - 1) + 2) → ℝ≥0, ∀ ζ i,
      LipschitzWith (M i) ((twoProbeRow D ζ).clock i) := by
  refine ⟨fun _ => ‖fieldSpeed D.β D.ρ‖₊ * 1 + ‖incidentVariance D‖₊ * L, ?_⟩
  intro ζ i
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have hf : LipschitzWith (‖fieldSpeed D.β D.ρ‖₊ * 1)
      (fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ)) := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp hlin
  have hg (z : Level) : LipschitzWith (‖incidentVariance D‖₊ * L)
      (fun q => (1 - (z : ℝ)) * incidentVariance D * extendedMean D q) := by
    have hn : ‖(1 - (z : ℝ)) * incidentVariance D‖₊ ≤ ‖incidentVariance D‖₊ := by
      apply NNReal.coe_le_coe.mp
      simp only [coe_nnnorm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr z.property.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ z.property.1)
    exact ((lipschitzWith_smul (β := ℝ) ((1-(z : ℝ)) * incidentVariance D)).comp hL).weaken
      (mul_le_mul_of_nonneg_right hn bot_le)
  dsimp only [twoProbeRow]
  split_ifs
  · simpa only [add_zero] using hf.weaken (le_add_of_nonneg_right (by positivity :
      0 ≤ ‖incidentVariance D‖₊ * L))
  · exact hf.add (hg (ζ 0))
  · exact hf.add (hg (ζ 1))

public theorem continuous_retained_five_score (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    ContinuousOn (fun x => withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color x))
      (Icc (0 : ℝ) 1) := by
  obtain ⟨hm, L, hL⟩ := extendedMean_regularity domain
  obtain ⟨M, hM⟩ := twoProbeClock_uniformLipschitz D hL
  exact ((continuous_withinPhysicalSlope D (fun η => twoProbeRow_admissible D η hm hL)
    M hM (choices k H) color P (fun η => (realized k H hk).2 η color P)).comp
      (continuous_sourceAxis ζ color)).continuousOn

private def roundedGraftTestValue (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : ℝ :=
  let S := M.row (twoProbeRow D ζ) j
  let G := M.tree B.after.original j
  rowTestValue D S G
    (fun σ => P (σ ∘ B.keep.spin) * sourcePairTest D color (sourceDefect D)
      (meetLevel G.level (G.labels B.first) (G.labels B.second)) (σ B.first) (σ B.second))

private theorem tendsto_roundedGraftTestValue (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (hc : Continuous (extendedMean D)) :
    Tendsto (roundedGraftTestValue D B ζ color P M) atTop
      (𝓝 (graftValue D ζ color (addressedGraft B) P)) := by
  have hp := positive_rowNormalizer hr
  have hz := rounded_root_value _ hr M
  have hd := (tendsto_roundedGraftMoment D B ζ color P M hr hc).div hz hp.ne'
  have he (j : ℕ) : roundedGraftMoment D B ζ color P M j /
      rootNormalizer (M.row (twoProbeRow D ζ) j) = roundedGraftTestValue D B ζ color P M j := by
    have hp' := positive_rowNormalizer (SKUpper.admissible_rounded _ hr M j)
    unfold roundedGraftMoment roundedGraftTestValue
    exact mul_div_cancel_left₀ _ hp'.ne'
  have hfun : (roundedGraftMoment D B ζ color P M /
      fun j => rootNormalizer (M.row (twoProbeRow D ζ) j)) = roundedGraftTestValue D B ζ color P M :=
    funext he
  simpa only [hfun, mul_div_cancel_left₀ _ hp.ne'] using hd

private theorem abs_roundedGraftTestValue_le (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (hr : AdmissibleRow (twoProbeRow D ζ))
    (C : ℝ) (hC : 0 ≤ C) (hP : ∀ σ, |P σ| ≤ C) :
    |roundedGraftTestValue D B ζ color P M j| ≤ C * 2 := by
  let G := M.tree B.after.original j
  let R := M.row (twoProbeRow D ζ) j
  have : IsProbabilityMeasure (rawLaw R G.level G.tree) :=
    (normalizedRowLawsV3.1 _ _ (SKUpper.admissible_rounded _ hr M j)).2.2.2.2.2.2.2
      _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold roundedGraftTestValue rowTestValue
  dsimp only
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C * 2) (.of_forall fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hP _) (abs_sourcePairTest_le _ _ _ _ _) (abs_nonneg _) hC
  · change C * 2 * (rawLaw R G.level G.tree).real univ = C * 2
    rw [probReal_univ, mul_one]

public def roundedWithinTerms (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : RankedSourceTests H.vertices k :=
  let f := fun B => roundedGraftTestValue D B ζ color P M j
  let q := fun b => M.round j (choiceAddress D H.skeleton b).2
  { oldPair := fun i l => if h : i ≠ l then f (A.oldPair i l h) else 0
    oldFresh := fun i b => f (A.oldFresh i b)
    separate := fun b c => f (A.separate b c)
    same := fun b => Paper.parisiCDF (D.profile.val.map (M.round j)) (q b) * f (A.same b)
    branch := fun b w => if q b < M.round j (freeQuantile D w) then f (A.branch b w) else 0
    independent := fun _ => 0 }

public def roundedWithinEvaluation (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) : ℝ :=
  let F := roundedWithinTerms D A ζ color P M j
  let ω := addressRankMeasure D H.skeleton
  (∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else F.oldPair i l) -
    2 * (∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω) +
    (∫ p, F.separate p.1 p.2 ∂ω.prod ω) +
    (∫ a, F.same a ∂ω) +
    (∫ p, F.branch p.1 p.2 ∂ω.prod (freeRanks D.s))

public def RoundedWithinSections (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) : Prop :=
  ∀ j, let F := roundedWithinTerms D A ζ color P M j
    let ω := addressRankMeasure D H.skeleton
    (∀ i, AEStronglyMeasurable (F.oldFresh i) ω) ∧
      AEStronglyMeasurable (Function.uncurry F.separate) (ω.prod ω) ∧
      AEStronglyMeasurable F.same ω ∧
      AEStronglyMeasurable (Function.uncurry F.branch) (ω.prod (freeRanks D.s))

set_option maxHeartbeats 1400000 in

public theorem tendsto_roundedWithinEvaluation (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (hr : AdmissibleRow (twoProbeRow D ζ))
    (hc : Continuous (extendedMean D))
    (hInt : RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P))
    (hSections : RoundedWithinSections D A ζ color P M) :
    Tendsto (roundedWithinEvaluation D A ζ color P M) atTop
      (𝓝 (rankedSourceEvaluation D H.skeleton
        { rankedSourceTests D A ζ color P with independent := fun _ => 0 })) := by
  classical
  let R := roundedWithinTerms D A ζ color P M
  let F := rankedSourceTests D A ζ color P
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  have : IsFiniteMeasure ω := finite_addressRankMeasure D H.skeleton
  have : IsFiniteMeasure ν := by unfold ν freeRanks; infer_instance
  obtain ⟨C, hC⟩ := (Set.finite_range (fun σ => |P σ|)).bddAbove
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  have hbound (Q : AddressedAppend H) j : |roundedGraftTestValue D Q ζ color P M j| ≤ B * 2 :=
    abs_roundedGraftTestValue_le D Q ζ color P M j hr B hB
      (fun σ => (hC ⟨σ,rfl⟩).trans (le_max_right _ _))
  have hlim (Q : AddressedAppend H) := tendsto_roundedGraftTestValue D Q ζ color P M hr hc
  have hIntegral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (S : ℕ → Ω → ℝ) (s : Ω → ℝ) (hm : ∀ j, AEStronglyMeasurable (S j) μ)
      (hb : ∀ j a, |S j a| ≤ B * 2)
      (ht : ∀ a, Tendsto (fun j => S j a) atTop (𝓝 (s a))) :
      Tendsto (fun j => ∫ a, S j a ∂μ) atTop (𝓝 (∫ a, s a ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B * 2)
      (.of_forall hm) (.of_forall fun j => .of_forall fun a => by simpa only [Real.norm_eq_abs] using hb j a)
      (integrable_const _) (.of_forall ht)
  have hOld (i l : Fin k) : Tendsto (fun j => if i = l then 0 else (R j).oldPair i l) atTop
      (𝓝 (if i = l then 0 else F.oldPair i l)) := by
    by_cases h : i = l
    · simpa only [ite_eq_left h] using tendsto_const_nhds
    · simpa only [R, F, rankedSourceTests, roundedWithinTerms, ite_eq_right h, dite_eq_left h] using
        hlim (A.oldPair i l h)
  have hFresh (i : Fin k) :
      Tendsto (fun j => ∫ a, (R j).oldFresh i a ∂ω) atTop (𝓝 (∫ a, F.oldFresh i a ∂ω)) :=
    hIntegral ω (fun j => (R j).oldFresh i) (F.oldFresh i) (fun j => (hSections j).1 i)
      (fun j a => hbound (A.oldFresh i a) j) (fun a => hlim (A.oldFresh i a))
  have hSep :
      Tendsto (fun j => ∫ p, (R j).separate p.1 p.2 ∂ω.prod ω) atTop
        (𝓝 (∫ a, (∫ b, F.separate a b ∂ω) ∂ω)) := by
    have he : (∫ a, (∫ b, F.separate a b ∂ω) ∂ω) =
        ∫ p, F.separate p.1 p.2 ∂ω.prod ω := (integral_prod _ hInt.2.1).symm
    rw [he]
    exact hIntegral (ω.prod ω) (fun j p => (R j).separate p.1 p.2)
      (fun p => F.separate p.1 p.2) (fun j => (hSections j).2.1)
      (fun j p => hbound (A.separate p.1 p.2) j) (fun p => hlim (A.separate p.1 p.2))
  let q := fun a => (choiceAddress D H.skeleton a).2
  have hSame :
      Tendsto (fun j => ∫ a, (R j).same a ∂ω) atTop (𝓝 (∫ a, cdf D (q a) * F.same a ∂ω)) := by
    refine hIntegral ω (fun j => (R j).same) (fun a => cdf D (q a) * F.same a)
      (fun j => (hSections j).2.2.1) ?_ (fun a => (source_mesh_right_cdf D M (q a)).mul (hlim (A.same a)))
    intro j a
    dsimp only [R, roundedWithinTerms]
    rw [abs_mul, abs_of_nonneg (Paper.parisiCDF_nonneg _ _), ← one_mul (B * 2)]
    exact mul_le_mul (Paper.parisiCDF_le_one _ _) (hbound (A.same a) j) (abs_nonneg _) zero_le_one
  let G (p : AddressChoice H.vertices × ℝ) := if q p.1 < freeQuantile D p.2 then
    F.branch p.1 p.2 else 0
  have hBranch :
      Tendsto (fun j => ∫ p, (R j).branch p.1 p.2 ∂ω.prod ν) atTop
        (𝓝 (∫ a, (∫ w in {w | q a < freeQuantile D w}, F.branch a w ∂ν) ∂ω)) := by
    have he : (∫ p, G p ∂ω.prod ν) =
        ∫ a, (∫ w in {w | q a < freeQuantile D w}, F.branch a w ∂ν) ∂ω := by
      rw [integral_prod G hInt.2.2.2.1]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro a
      have hs : MeasurableSet {w | q a < freeQuantile D w} :=
        measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
      simpa only [G, Set.indicator, Set.mem_ofPred_eq] using
        (integral_indicator (μ := ν) (f := fun w => F.branch a w) hs)
    rw [← he]
    refine hIntegral (ω.prod ν) (fun j p => (R j).branch p.1 p.2) G
      (fun j => (hSections j).2.2.2) ?_ ?_
    · intro j p
      dsimp only [R, roundedWithinTerms]
      split_ifs
      · exact hbound (A.branch p.1 p.2) j
      · rw [abs_zero]
        positivity
    · intro p
      have hl := source_mesh_strict_order M (q p.1) (freeQuantile D p.2)
      by_cases hp : q p.1 < freeQuantile D p.2
      · have ht : Tendsto (roundedGraftTestValue D (A.branch p.1 p.2) ζ color P M) atTop
          (𝓝 (G p)) := by
          simpa only [G, F, rankedSourceTests, ite_eq_left hp] using hlim (A.branch p.1 p.2)
        apply ht.congr'
        filter_upwards [hl] with j hj
        change _ = if M.round j (q p.1) < M.round j (freeQuantile D p.2) then _ else 0
        rw [ite_eq_left (hj.mpr hp)]
      · have ht : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (G p)) := by
          simpa only [G, ite_eq_right hp] using tendsto_const_nhds
        apply ht.congr'
        filter_upwards [hl] with j hj
        change _ = if M.round j (q p.1) < M.round j (freeQuantile D p.2) then _ else 0
        rw [ite_eq_right (fun h => hp (hj.mp h))]
  have hOldSum := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun l _ => hOld i l))
  have hFreshSum := tendsto_finsetSum Finset.univ (fun i _ => hFresh i)
  change Tendsto (fun j => roundedWithinEvaluation D A ζ color P M j) atTop _
  simpa only [roundedWithinEvaluation, rankedSourceEvaluation, R, F, ω, ν, q, integral_zero, mul_zero, add_zero] using
    ((((hOldSum.sub (hFreshSum.const_mul 2)).add hSep).add hSame).add hBranch)

public theorem retained_five_scores_of_rounded_formula (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (domain : sourceTestDomain D K tag) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (hSections : ∀ x ∈ Icc (0 : ℝ) 1, RoundedWithinSections D (choices k H)
      (sourceAxis ζ color x) color P (sourceMesh H.original))
    (hFinite : ∀ j x, x ∈ Icc (0 : ℝ) 1 →
      let M := sourceMesh H.original
      let η := sourceAxis ζ color x
      HasDerivWithinAt (profileMoment D H ζ color P j)
        (rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
          roundedWithinEvaluation D (choices k H) η color P M j)) (Icc 0 1) x) :
    profileSlopeLimit (profileMoment D H ζ color P)
      (fun x => withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color x)) := by
  refine ⟨fun x hx => ?_, continuous_retained_five_score D K tag domain choices realized H hk ζ color P⟩
  obtain ⟨hm, L, hL⟩ := extendedMean_regularity domain
  let η := sourceAxis ζ color x
  let M := sourceMesh H.original
  have hr := twoProbeRow_admissible D η hm hL
  have ht := tendsto_roundedWithinEvaluation D (choices k H) η color P M hr hL.continuous
    ((realized k H hk).2 η color P) (hSections x hx)
  have hl := (rounded_root_value _ hr M).mul (ht.const_mul (incidentVariance D / 2))
  apply hl.congr
  intro j
  exact ((hFinite j x hx).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)).symm

public theorem rounded_axis_covariance_heat (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (q : Level) (σ τ : SourceSpin D) {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun y => NumeratorCovariance.rowEnergyCovariance
        (M.row (twoProbeRow D (sourceAxis ζ color y)) j) q σ τ)
      (incidentVariance D * sourcePairTest D color (sourceDefect D) q σ τ)
      (Icc 0 1) x := by
  have h := NumeratorCovariance.axis_covariance_heat D (sourceAxis ζ color x) color q σ τ
  have hparam : (sourceAxis ζ color x color : ℝ) = x := by
    simp [sourceAxis, sourceParameter, projIcc_of_mem _ hx]
  have haxis (y : ℝ) : sourceAxis (sourceAxis ζ color x) color y = sourceAxis ζ color y := by
    simp only [sourceAxis, Function.update_idem]
  change HasDerivWithinAt
    (fun y => NumeratorCovariance.rowEnergyCovariance (twoProbeRow D (sourceAxis ζ color y)) q σ τ)
    _ _ _
  simpa only [haxis, hparam] using h

private theorem sourceMesh_fixes_vertex {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices + 1)) (j : ℕ) :
    (sourceMesh H.original).round j (H.skeleton.level i) = H.skeleton.level i := by
  obtain ⟨p,d,hd,hp⟩ := H.contraction.onto i
  have hq := (H.contraction.location p d hd).2
  rw [hp] at hq
  exact (sourceMesh H.original).retain j _ ((sourceScheduleSubset H.original) ⟨d,hq.symm⟩)

private theorem sourceMesh_round_le_retained {k : ℕ} (G : OriginalTree k) (j : ℕ)
    {a : Level} (ha : (sourceMesh G).round j a = a) (q : Level) :
    (sourceMesh G).round j q ≤ a ↔ q ≤ a := by
  let M := sourceMesh G
  have hUp : q ≤ M.round j q := by
    change q ≤ (SKUpper.Marked.upperMesh _ (Set.finite_range _)).round j q
    exact ((upperRound_spec _ j).2.1 q).1
  exact ⟨hUp.trans, fun h => ha ▸ M.monotone j h⟩

public theorem sourceMesh_legalAddress_iff {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices + 1)) (q : Level) (j : ℕ) :
    legalAddress H.skeleton (i, (sourceMesh H.original).round j q) ↔
      legalAddress H.skeleton (i, q) := by
  let M := sourceMesh H.original
  let T := H.skeleton
  have hp := sourceMesh_round_le_retained H.original j (sourceMesh_fixes_vertex H (T.parent i) j) q
  have ht := sourceMesh_round_le_retained H.original j (sourceMesh_fixes_vertex H i j) q
  by_cases hi : i = 0
  · subst i
    change (M.round j q = T.level 0 ∨ M.round j q ∈ Ioo (T.level (T.parent 0)) (T.level 0)) ↔
      (q = T.level 0 ∨ q ∈ Ioo (T.level (T.parent 0)) (T.level 0))
    simp only [T.rootParent, Ioo_self, notMem_empty, or_false, T.rootLevel]
    rw [H.skeleton.rootLevel] at ht
    exact ⟨fun h => le_antisymm (ht.mp h.le) q.property.1, fun h => h ▸ M.zero j⟩
  · have hl := (T.parentEarlier i hi).2
    have he (r : Level) : legalAddress T (i,r) ↔ T.level (T.parent i) < r ∧ r ≤ T.level i := by
      change (r = T.level i ∨ r ∈ Ioo (T.level (T.parent i)) (T.level i)) ↔ _
      constructor
      · rintro (rfl | h)
        · exact ⟨hl, le_rfl⟩
        · exact ⟨h.1,h.2.le⟩
      · rintro ⟨h, hl⟩
        rcases hl.eq_or_lt with e | hlt
        · exact Or.inl e
        · exact Or.inr ⟨h,hlt⟩
    rw [he, he, ht, ← not_le, hp, not_le]

public theorem sourceMesh_cdf_eq_at_vertex (D : Trial) {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices + 1)) (j : ℕ) :
    Paper.parisiCDF (D.profile.val.map ((sourceMesh H.original).round j)) (H.skeleton.level i) =
      cdf D (H.skeleton.level i) := by
  let q := H.skeleton.level i
  have hs (r : Level) := sourceMesh_round_le_retained H.original j (sourceMesh_fixes_vertex H i j) r
  obtain ⟨ha,hb⟩ := parisiCDF_map_order (sourceMesh H.original) j D.profile.val q q q
    (fun r h => (hs r).mpr h) (fun r h => (hs r).mp h)
  exact le_antisymm hb ha

@[expose] public def RoundedRankSectionsV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (η : SourceParameters) (color : Fin 2) (P : SourceTest D k),
    RoundedWithinSections D (choices k H) η color P (sourceMesh H.original)

@[expose] public def FiniteFiveRemainderV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k),
  ∀ x ∈ Icc (0:ℝ) 1,
    let M := sourceMesh H.original
    let η := sourceAxis ζ color x
    Tendsto (fun j => profileSlope (profileMoment D H ζ color P) j x -
      rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
        roundedWithinEvaluation D (choices k H) η color P M j)) atTop (𝓝 0)

public theorem numeratorRetainedFiveScores_of_finiteRemainderV4
    (sections : RoundedRankSectionsV4) (finite : FiniteFiveRemainderV4) : NumeratorRetainedFiveScoresV3 := by
  intro D K tag domain choices realized k H hk ζ color P
  refine ⟨?_, continuous_retained_five_score D K tag domain choices realized H hk ζ color P⟩
  intro x hx
  let η := sourceAxis ζ color x
  let M := sourceMesh H.original
  obtain ⟨_,L,hL⟩ := extendedMean_regularity domain
  have hr := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η
  have ht := tendsto_roundedWithinEvaluation D (choices k H) η color P M hr hL.continuous
    ((realized k H hk).2 η color P) (sections D K tag domain choices realized k H hk η color P)
  have h := (finite D K tag domain choices realized k H hk ζ color P x hx).add
    ((rounded_root_value _ hr M).mul (ht.const_mul (incidentVariance D / 2)))
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, withinPhysicalSlope, η, M] using h

end SKUpper.Marked.FiveScore
