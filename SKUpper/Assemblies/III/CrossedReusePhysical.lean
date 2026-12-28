module
public import SKUpper.Definitions.Local.II.TailData
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.ClassifySignedTermsParts
public import SKUpper.Marked.GenealogyObservations
public import SKUpper.Marked.Clocks
public import SKUpper.Statements.II.VarianceMapTransport
import QuantitativeFollowup.FollowupCavityThirdRestMomentThermalEndpoint

@[expose] public section
noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper ProbabilityTheory
open scoped BigOperators ENNReal

namespace SKUpper

private theorem signedMesh_nonneg (D : Trial) : 0 ≤ signedMesh D := by
  unfold signedMesh endpointWidth
  positivity

private theorem abs_clip_le_abs {b x : ℝ} (hb : 0 ≤ b) : |clip b x| ≤ |x| := by
  rw [abs_le, clip]
  refine ⟨?_, max_le ?_ ?_⟩
  · exact (le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hb) (neg_abs_le x)).trans (le_max_right _ _)
  · exact (neg_nonpos.mpr hb).trans (abs_nonneg _)
  · exact (min_le_right _ _).trans (le_abs_self _)

private theorem abs_sub_cube_le (x y : ℝ) : |x-y|^3 ≤ 4 * (|x|^3 + |y|^3) := by
  calc
    _ ≤ (|x| + |y|)^3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _
    _ ≤ _ := by
      have he : 4*(|x|^3 + |y|^3) - (|x| + |y|)^3 =
          3 * (|x| + |y|) * (|x| - |y|)^2 := by ring
      apply sub_nonneg.mp
      rw [he]
      positivity

private theorem integrable_finite_readout {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] [Fintype Γ] [MeasurableSingletonClass Γ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → Γ} (hf : Measurable f) (F : Γ → ℝ) :
    Integrable (F ∘ f) μ :=
  Integrable.of_bound ((measurable_of_finite F).comp hf).aestronglyMeasurable (∑ i, ‖F i‖)
    (ae_of_all _ fun z => Finset.single_le_sum (fun i _ => norm_nonneg (F i)) (Finset.mem_univ (f z)))

private theorem clipMean_eq_replica_integral (D : Trial) (q : Level) :
    clipMean D q = ∫ z, clip (endpointWidth D.N)
      (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) ∂replicaLaw D q := by
  let U := fun a : Configuration D.N × Configuration D.N =>
    clip (endpointWidth D.N) (overlap D.N a.1 a.2 - expectedSelfOverlap D q)
  let _ := vectorMeasureSpinPathLaw_probability (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel (terminalKernel D q) := by unfold terminalKernel; infer_instance
  let _ : IsProbabilityMeasure (replicaLaw D q) := by unfold replicaLaw; infer_instance
  have hi : Integrable (fun z : ForkSample D => U z.2) (replicaLaw D q) :=
    integrable_finite_readout _ measurable_snd U
  change (∫ z, pairClip D q z ∂physicalLaw D) = ∫ z : ForkSample D, U z.2 ∂replicaLaw D q
  have hInt := Measure.integral_compProd (μ := physicalLaw D)
    (κ := terminalKernel D q ×ₖ terminalKernel D q) (f := fun z : ForkSample D => U z.2) hi
  rw [show replicaLaw D q = (physicalLaw D).compProd (terminalKernel D q ×ₖ terminalKernel D q) from rfl, hInt]
  have he := QuantitativeFollowup.vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  apply integral_congr_ae
  filter_upwards [he] with z hz
  change pairClip D q z = (∫ a, U a ∂(terminalKernel D q ×ₖ terminalKernel D q) z)
  rw [Kernel.prod_apply, integral_fintype (Integrable.of_finite (f := U)), Fintype.sum_prod_type]
  have heq : ∀ σ, jointSpinWeight D q z σ = (terminalKernel D q z).real {σ} := by
    intro σ
    exact (congrArg (fun m : Measure (Configuration D.N) => m.real {σ}) hz).symm
  unfold pairClip
  simp only [U, heq, smul_eq_mul, ← singleton_prod_singleton, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul]

private theorem clipMean_cube_le (D : Trial) (q : Level) :
    |clipMean D q|^3 ≤ momentPower D q .overlap 3 := by
  let P := replicaLaw D q
  let F (a : Configuration D.N × Configuration D.N) := overlap D.N a.1 a.2 - expectedSelfOverlap D q
  let U := fun z : ForkSample D => clip (endpointWidth D.N) (F z.2)
  let _ : IsProbabilityMeasure P := by unfold P replicaLaw; infer_instance
  have hU : Integrable U P :=
    integrable_finite_readout P measurable_snd (fun a => clip (endpointWidth D.N) (F a))
  have hU3 : Integrable (fun z => |U z|^3) P :=
    integrable_finite_readout P measurable_snd (fun a => |clip (endpointWidth D.N) (F a)|^3)
  have hF3 : Integrable (fun z : ForkSample D => |F z.2|^3) P :=
    integrable_finite_readout P measurable_snd (fun a => |F a|^3)
  have hJ : (∫ z, |U z| ∂P)^3 ≤ ∫ z, |U z|^3 ∂P :=
    (convexOn_pow 3).map_integral_le (continuous_pow 3).continuousOn isClosed_Ici
      (ae_of_all _ fun _ => abs_nonneg _) hU.abs hU3
  rw [clipMean_eq_replica_integral]
  change |∫ z, U z ∂P|^3 ≤ ∫ z : ForkSample D, |F z.2|^3 ∂P
  calc
    _ ≤ (∫ z, |U z| ∂P)^3 := pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) U) 3
    _ ≤ ∫ z, |U z|^3 ∂P := hJ
    _ ≤ _ := integral_mono hU3 hF3 fun z =>
      pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_abs (signedMesh_nonneg D)) 3

theorem observedPhysical_pair_marginal (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k l : ℕ} (hk : 0 < k) (G : OriginalTree k) (path : Fin l → Fin k) (mark : Fin l → Level)
    (a b : Fin k) (hab : a ≠ b) :
    (observedTreeLaw (physicalRow D) G path mark).map
      (fun z => (z.2.1 a, z.2.1 b)) = (replicaLaw D (pairMeet G (a,b))).map Prod.snd := by
  let spins := fun z : Couplings D.N ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample D.N) (Configuration D.N) G.tree =>
    fun i => spinAt (E := VectorBrownianSample D.N) (S := Configuration D.N) (G.labels i) z.2
  let fields := fun z : Couplings D.N ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample D.N) (Configuration D.N) G.tree =>
    fun j => fieldAlong (physicalRow D) G.level G.tree (G.labels (path j)) 0 z.2 (mark j)
  let read := fun z => (z.1, spins z, fields z)
  let pick := fun σ : Fin k → Configuration D.N => (σ a, σ b)
  have hspins : Measurable spins := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hfields : Measurable fields := Measurable.of_eval fun i =>
    (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels (path i)) (mark i)).comp
      (measurable_const.prodMk measurable_snd)
  have hread : Measurable read := measurable_fst.prodMk (hspins.prodMk hfields)
  have hpick : Measurable pick := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  obtain ⟨_, hspinLaw, hpair⟩ := endpoint D K tag domain k G hk 0
  change ((rawLaw (physicalRow D) G.level G.tree).map read).map (pick ∘ Prod.fst ∘ Prod.snd) = _
  rw [Measure.map_map (hpick.comp (measurable_fst.comp measurable_snd)) hread]
  change (rawLaw (physicalRow D) G.level G.tree).map (pick ∘ spins) = _
  rw [← Measure.map_map hpick hspins, show (rawLaw (physicalRow D) G.level G.tree).map spins =
      physicalSpinsLaw D G from rfl, ← hspinLaw]
  exact hpair a b hab

private theorem cube_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z) (hh₀ : ∀ z, 0 ≤ h z)
    (hf₃ : Integrable (fun z => f z ^ 3) μ) (hg₃ : Integrable (fun z => g z ^ 3) μ)
    (hh₃ : Integrable (fun z => h z ^ 3) μ) :
    (∫ z, f z * (g z * h z) ∂μ) ≤
      (∫ z, f z ^ 3 ∂μ) ^ (1 / 3 : ℝ) *
      ((∫ z, g z ^ 3 ∂μ) ^ (1 / 3 : ℝ) * (∫ z, h z ^ 3 ∂μ) ^ (1 / 3 : ℝ)) := by
  have conjugate : (3 : ℝ).HolderConjugate (3 / 2) := by norm_num [Real.holderConjugate_iff]
  have two : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have lp {u : Ω → ℝ} (hu : Measurable u) (hn : ∀ z, 0 ≤ u z)
      (hi : Integrable (fun z => u z ^ 3) μ) : MemLp u (ENNReal.ofReal 3) μ := by
    refine (integrable_norm_rpow_iff hu.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).mp ?_
    have ht : (ENNReal.ofReal 3).toReal = ((3 : ℕ) : ℝ) := by norm_num
    simpa only [ht, Real.norm_of_nonneg (hn _), Real.rpow_natCast] using hi
  have hfg : MemLp (fun z => g z * h z) (ENNReal.ofReal (3 / 2)) μ := by
    let := (show Real.HolderTriple 3 3 (3 / 2) by norm_num [Real.holderTriple_iff]).ennrealOfReal
    exact (lp hg hg₀ hg₃).mul (lp hh hh₀ hh₃)
  have hfirst := integral_mul_le_Lp_mul_Lq_of_nonneg conjugate
    (ae_of_all _ hf₀) (ae_of_all _ fun z => mul_nonneg (hg₀ z) (hh₀ z)) (lp hf hf₀ hf₃) hfg
  have lpTwo {u : Ω → ℝ} (hu : Measurable u) (hn : ∀ z, 0 ≤ u z)
      (hi : Integrable (fun z => u z ^ 3) μ) : MemLp (fun z => u z ^ (3 / 2 : ℝ)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hu.pow_const _).aestronglyMeasurable).2
    convert hi using 1
    funext z
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hn z)]
    norm_num
  have hsecond := integral_mul_le_Lp_mul_Lq_of_nonneg two
    (ae_of_all _ fun z => Real.rpow_nonneg (hg₀ z) _)
    (ae_of_all _ fun z => Real.rpow_nonneg (hh₀ z) _)
    (by simpa using lpTwo hg hg₀ hg₃) (by simpa using lpTwo hh hh₀ hh₃)
  simp only [← Real.mul_rpow (hg₀ _) (hh₀ _)] at hsecond
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (3 : ℕ) := by
    rw [← Real.rpow_mul hx, show (3 : ℝ) / 2 * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [hpow _ (hg₀ _), hpow _ (hh₀ _)] at hsecond
  have hgint : 0 ≤ ∫ z, g z ^ 3 ∂μ := integral_nonneg fun z => pow_nonneg (hg₀ z) _
  have hhint : 0 ≤ ∫ z, h z ^ 3 ∂μ := integral_nonneg fun z => pow_nonneg (hh₀ z) _
  have hrs : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
  rw [hrs] at hfirst
  have hrealCube (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by exact Real.rpow_natCast x 3
  simp only [hrealCube] at hfirst
  have hthird : (1 : ℝ) / 2 * (2 / 3) = 1 / 3 := by norm_num
  refine hfirst.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
    (integral_nonneg (μ := μ) (f := fun z => f z ^ (3 : ℕ)) fun z => pow_nonneg (hf₀ z) _) _))
  calc
    (∫ z, (g z * h z) ^ (3 / 2 : ℝ) ∂μ) ^ (2 / 3 : ℝ) ≤
          ((∫ z, g z ^ 3 ∂μ) ^ (1 / 2 : ℝ) * (∫ z, h z ^ 3 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg (μ := μ) fun z =>
          Real.rpow_nonneg (mul_nonneg (hg₀ z) (hh₀ z)) _) hsecond (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hgint _) (Real.rpow_nonneg hhint _),
        ← Real.rpow_mul hgint, ← Real.rpow_mul hhint, hthird]

theorem rawReuseMoment_abs_le_cubeRoots (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (q : Level) (A : ConnectedAppends D 4) (u : A.FirstChoice) (v : A.SecondChoice u)
    (hq : pairMeet (A.summand u v).history.original
      ((A.summand u v).original 2, (A.summand u v).original 3) = q) :
    let X := A.summand u v
    |rawReuseMoment D q A u v| ≤
      (8 * momentPower D q .overlap 3) ^ (1 / 3 : ℝ) *
      ((momentPower D (pairMeet X.history.original X.first) .overlap 3) ^ (1 / 3 : ℝ) *
       (momentPower D (pairMeet X.history.original X.second) .overlap 3) ^ (1 / 3 : ℝ)) := by
  intro X
  let G := X.history.original
  let μ := physicalSummandLaw D X 2 3
  let Y := ObservedTreeSample D.N X.arity 3
  let pair (ab : Fin X.arity × Fin X.arity) (z : Y) := (z.2.1 ab.1, z.2.1 ab.2)
  let cost (r : Level) (s : Configuration D.N × Configuration D.N) :=
    overlap D.N s.1 s.2 - expectedSelfOverlap D r
  let protectedPair : Fin X.arity × Fin X.arity := (X.original 2, X.original 3)
  let f (z : Y) := |clip (endpointWidth D.N) (cost q (pair protectedPair z)) - clipMean D q|
  let g (z : Y) := |cost (pairMeet G X.first) (pair X.first z)|
  let h (z : Y) := |cost (pairMeet G X.second) (pair X.second z)|
  have hp (ab : Fin X.arity × Fin X.arity) : Measurable (pair ab) :=
    ((measurable_pi_apply _).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd.fst)
  have harity : 0 < X.arity := Fin.pos (X.original 0)
  have hprotected : protectedPair.1 ≠ protectedPair.2 := by
    intro he
    have hi := (v.apply (A.second u)).keep.spin_injective he
    have hj := (u.apply A.first).keep.spin_injective hi
    exact (by decide : (2 : Fin 4) ≠ 3) hj
  have hfirst : X.first.1 ≠ X.first.2 := fun he =>
    (u.apply A.first).distinct ((v.apply (A.second u)).keep.spin_injective he)
  have hsecond : X.second.1 ≠ X.second.2 := (v.apply (A.second u)).distinct
  have hpair (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2) :
      μ.map (pair ab) = (replicaLaw D (pairMeet G ab)).map Prod.snd :=
    observedPhysical_pair_marginal endpoint domain harity G _ _ ab.1 ab.2 hne
  let _ : IsProbabilityMeasure (replicaLaw D q) := by unfold replicaLaw; infer_instance
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hp protectedPair).aemeasurable).mp <| by
    rw [hpair protectedPair hprotected, show pairMeet G protectedPair = q from hq]
    infer_instance
  have cube (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2) :
      (∫ z, |cost (pairMeet G ab) (pair ab z)| ^ 3 ∂μ) =
        momentPower D (pairMeet G ab) .overlap 3 := by
    have hm : Measurable (fun a => |cost (pairMeet G ab) a| ^ 3) := measurable_of_finite _
    rw [← integral_map (hp ab).aemeasurable hm.aestronglyMeasurable, hpair ab hne,
      integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
    rfl
  have fq : (∫ z, |cost q (pair protectedPair z)| ^ 3 ∂μ) = momentPower D q .overlap 3 := by
    simpa only [show pairMeet G protectedPair = q from hq] using cube protectedPair hprotected
  have hfc : (∫ z, f z ^ 3 ∂μ) ≤ 8 * momentPower D q .overlap 3 := by
    have hmajor (z : Y) : f z ^ 3 ≤ 4 * (|cost q (pair protectedPair z)| ^ 3 + |clipMean D q| ^ 3) :=
      (abs_sub_cube_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_abs (signedMesh_nonneg D)) 3) le_rfl) (by norm_num))
    have hi : Integrable (fun z => |cost q (pair protectedPair z)| ^ 3) μ :=
      integrable_finite_readout μ (hp protectedPair) (fun a => |cost q a| ^ 3)
    calc
      _ ≤ ∫ z, 4 * (|cost q (pair protectedPair z)| ^ 3 + |clipMean D q| ^ 3) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _)
          ((hi.add (integrable_const _)).const_mul 4) (ae_of_all _ hmajor)
      _ = 4 * (momentPower D q .overlap 3 + |clipMean D q| ^ 3) := by
        rw [integral_const_mul, integral_add hi (integrable_const _), fq, integral_const, probReal_univ, one_smul]
      _ ≤ _ := by linarith only [clipMean_cube_le D q]
  have hphysical : |rawReuseMoment D q A u v| ≤ ∫ z, f z * (g z * h z) ∂μ := by
    change |∫ z : Y, _ ∂μ| ≤ _
    simpa only [f, g, h, pair, protectedPair, protectedValue, cost, centeredPairClip, physicalRawPair,
      Real.norm_eq_abs, abs_mul, mul_assoc] using
      (norm_integral_le_integral_norm (μ := μ) (fun z : Y =>
        protectedValue q X z.2.1 * physicalRawPair D G X.first z.2.1 *
          physicalRawPair D G X.second z.2.1))
  refine hphysical.trans ((cube_holder (f := f) (g := g) (h := h)
    ((measurable_of_finite (fun a => |clip (endpointWidth D.N) (cost q a) - clipMean D q|)).comp
      (hp protectedPair))
    ((measurable_of_finite (fun a => |cost (pairMeet G X.first) a|)).comp (hp X.first))
    ((measurable_of_finite (fun a => |cost (pairMeet G X.second) a|)).comp (hp X.second))
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (integrable_finite_readout μ (hp protectedPair) (fun a =>
      |clip (endpointWidth D.N) (cost q a) - clipMean D q| ^ 3))
    (integrable_finite_readout μ (hp X.first) (fun a => |cost (pairMeet G X.first) a| ^ 3))
    (integrable_finite_readout μ (hp X.second) (fun a => |cost (pairMeet G X.second) a| ^ 3))).trans ?_)
  rw [show (∫ z, g z ^ 3 ∂μ) = _ from cube X.first hfirst,
    show (∫ z, h z ^ 3 ∂μ) = _ from cube X.second hsecond]
  have moment_nonneg (r : Level) : 0 ≤ momentPower D r .overlap 3 :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.rpow_nonneg (moment_nonneg _) _)
    (Real.rpow_nonneg (moment_nonneg _) _))
  exact Real.rpow_le_rpow (integral_nonneg (μ := μ) (f := fun z => f z ^ (3 : ℕ))
    (fun _ => pow_nonneg (abs_nonneg _) _)) hfc (by norm_num)

private theorem responseScalarRow_admissible (D : Trial) (hm : VarianceClockMassTransport D) :
    AdmissibleRow (responseScalarRow D) := by
  have hs : 0 ≤ scalarSpeed D :=
    add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (Marked.incidentVariance_nonneg D)
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, hm.2.1, fun _ => le_rfl, ?_⟩
  intro i
  change scalarSpeed D * ((0 : Level) : ℝ) = 0 ∧
    Monotone (fun q : Level => scalarSpeed D * (q : ℝ)) ∧ _
  refine ⟨by simp, fun _ _ h => mul_le_mul_of_nonneg_left h hs, ?_⟩
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hlin⟩

theorem scalarSourceCumulant_abs_le (rows : RowKernelStatement) {D : Trial}
    (hmono : Monotone (varianceMap D)) (hzero : varianceMap D 0 = 0)
    (hone : varianceMap D 1 = 1) (hmass : VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (left right : Fin k) :
    |scalarSourceCumulant D X left right| ≤ 6 := by
  let G := X.history.original
  let R := responseScalarRow D
  have hR : AdmissibleRow R := responseScalarRow_admissible D hmass
  let _ : IsProbabilityMeasure (rawLaw R (varianceMap D ∘ G.level) G.tree) :=
    (rows 1 R hR).2.2.2.2.2.2.2 _ _ _
      (by simp only [Function.comp_apply, G.schedule.2.1, hone])
      (hmono.comp_antitone G.schedule.1)
      (by simp only [Function.comp_apply, G.schedule.2.2, hzero])
  have h (P : Finset (Fin 3)) : |scalarPairMoment D X left right P| ≤ 1 := by
    unfold scalarPairMoment
    have hh : ∀ᵐ z ∂rawLaw R (varianceMap D ∘ G.level) G.tree,
        ‖∏ b ∈ P, let ab := X.pair left right b
          let ε := fun i => spinAt (T := G.tree) (E := VectorBrownianSample 1)
            (S := Configuration 1) (G.labels i) z.2
          Paper.spinSign (ε ab.1 0) * Paper.spinSign (ε ab.2 0)‖ ≤ (1 : ℝ) := by
      exact ae_of_all _ fun z => by simp [Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hh
  let m := scalarPairMoment D X left right
  have ha (P : Finset (Fin 3)) : 0 ≤ |m P| := abs_nonneg _
  have hprod (P Q : Finset (Fin 3)) : |m P * m Q| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (h P) (h Q) (ha Q) zero_le_one).trans_eq (one_mul _)
  have htriple : |2 * m {0} * m {1} * m {2}| ≤ 2 := by
    rw [show 2*m {0}*m {1}*m {2} = 2*(m {0}*(m {1}*m {2})) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)
    rw [abs_mul]
    exact (mul_le_mul (h {0}) (hprod {1} {2}) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let a := m {0,1,2}
  let b := m {0} * m {1,2}
  let c := m {1} * m {0,2}
  let d := m {2} * m {0,1}
  let e := 2 * m {0} * m {1} * m {2}
  change |a-b-c-d+e| ≤ 6
  linarith only [h ({0,1,2} : Finset (Fin 3)), hprod {0} {1,2}, hprod {1} {0,2},
    hprod {2} {0,1}, htriple, abs_sub a b, abs_sub (a-b) c, abs_sub (a-b-c) d,
    abs_add_le (a-b-c-d) e]

theorem sourcePrefactor_abs_le_beta_four (D : Trial) : |sourcePrefactor D true| ≤ D.β ^ 4 := by
  have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hN₁ : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have htime : 0 ≤ oldTime D ∧ oldTime D ≤ 1 := by
    unfold oldTime
    constructor <;> linarith [D.timeRange.1, D.timeRange.2]
  have hn : 0 ≤ ((D.N : ℝ)-1)/(D.N : ℝ) ∧ ((D.N : ℝ)-1)/(D.N : ℝ) ≤ 1 :=
    ⟨div_nonneg (by linarith) hN.le, (div_le_one hN).mpr (by linarith)⟩
  have hi : incidentVariance D ≤ D.β^2 := by
    unfold incidentVariance
    calc
      _ = D.β^2 * oldTime D * (((D.N : ℝ)-1)/(D.N : ℝ)) := by ring
      _ ≤ D.β^2 * oldTime D := mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) htime.1) hn.2
      _ ≤ D.β^2 := mul_le_of_le_one_right (sq_nonneg _) htime.2
  unfold sourcePrefactor
  simp only [ite_true]
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hn.1)]
  calc
    _ ≤ incidentVariance D ^ 2 / 8 := mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (by norm_num)) hn.2
    _ ≤ incidentVariance D ^ 2 := div_le_self (sq_nonneg _) (by norm_num)
    _ ≤ (D.β^2)^2 := pow_le_pow_left₀ (Marked.incidentVariance_nonneg D) hi _
    _ = _ := by ring

end SKUpper
