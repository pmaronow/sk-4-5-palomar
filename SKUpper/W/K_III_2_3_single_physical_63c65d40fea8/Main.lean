module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.I.OrdinaryContact
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Assemblies.III.ActiveRowSiteTransfer
import QuantitativePaper.VectorConditionalReplicaMoments
import QuantitativePaper.VectorMeasureSitePermutationMoments
import SKUpper.Marked.ContinuationDensityEnvelope
import SKUpper.Marked.Potential
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.FiniteStateCascadeOrder
import QuantitativePaper.VectorInterpolationNoise

noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal Classical
namespace SKUpper.W.K_III_2_3_single_physical_63c65d40fea8

private def singleFork (p : Level) : OriginalTree 2 where
  depth := 2
  tree := singleForkTree
  level := singleForkSchedule p
  schedule := ⟨by
    intro i j hij
    obtain rfl | rfl | i := i
    · exact le_top
    · obtain _ | rfl | j := j
      · omega
      · rfl
      · exact bot_le
    · obtain _ | _ | j := j
      · omega
      · omega
      · rfl, rfl, rfl⟩
  labels := singleForkLabels

private theorem singleFork_meet (p : Level) :
    meetLevel (singleFork p).level ((singleFork p).labels 0) ((singleFork p).labels 1) = p := rfl

private theorem singleFork_value (D : Trial) (p : Level) (x y : ℝ) :
    activeRowValue D .oneOriginal p p x y =
      originalTestValue D (sourceFace x y) (singleFork p) (activeProbeProduct D 0 1) := by
  have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
      singleForkSchedule p := by
    funext j
    obtain rfl | rfl | j := j <;> rfl
  unfold activeRowValue probeTest
  rw [hs]
  rfl

private theorem face_pure :
    sourceFace 1 0 = sourceAxis (fun _ => 0) 0 1 := by
  have hz : sourceParameter 0 = (0 : Level) := projIcc_of_mem _ (by norm_num)
  funext i
  fin_cases i <;> simp [sourceFace, sourceAxis, hz, Fin.isValue]

private theorem face_mixed :
    sourceFace 0 1 = sourceAxis (fun _ => 0) 1 1 := by
  have hz : sourceParameter 0 = (0 : Level) := projIcc_of_mem _ (by norm_num)
  funext i
  fin_cases i <;> simp [sourceFace, sourceAxis, hz, Fin.isValue]

private theorem sourceAxis_face_zero (a b x : ℝ) :
    sourceAxis (sourceFace a b) 0 x = sourceFace x b := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem sourceJet_deriv_face_zero {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hjet : CompensatedSourceRepeatedSourceJetStatement) (hdomain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity) :
    HasDerivWithinAt (fun x => sourceJet A (sourceFace x 1) [] factors)
      (sourceJet A (sourceFace 0 1) [0] factors) (Icc 0 1) 0 := by
  have hd := (hjet D K trial hdomain A hA factors hpos [] (sourceFace 0 1) 0 (by decide)).2.2
  have hpoint : ((sourceFace 0 1 0 : Level) : ℝ) = 0 := by
    change (sourceParameter 0 : ℝ) = 0
    exact congrArg Subtype.val (Set.projIcc_of_mem _ (by norm_num))
  simpa only [sourceAxis_face_zero, hpoint, List.nil_append] using hd

private theorem extendedMean_eq_expectedSelfOverlap_of_freeSupport
    (D : Trial) {q : Level} (hq : q ∈ freeSupport D) (hq1 : q ≠ 1) :
    extendedMean D q = expectedSelfOverlap D q := by
  have ha : (q : ℝ) ∈ clockAnchors D := Or.inl ⟨q, hq, rfl⟩
  have hne : (q : ℝ) ≠ 1 := fun h => hq1 (Subtype.ext h)
  simp only [extendedMean, ha, ite_true, anchorMean, hne, ite_false]
  by_cases hzero : (q : ℝ) = 0
  · rw [ite_eq_left hzero, show q = 0 from Subtype.ext hzero]
    exact (QuantitativeFollowup.vectorMeanOverlap_zero D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).symm
  · rw [ite_eq_right hzero, Set.projIcc_of_mem _ q.property]

private theorem domain_time {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hD : sourceTestDomain D K trial) : 0 < D.ρ := by
  have h := hD.2.2.2.2
  cases trial with
  | ordinary => exact h.2.1
  | hard =>
    obtain ⟨_, _, μ, _, _, hm⟩ := h
    exact hm.1
  | middle =>
    obtain ⟨_, _, _, μ, _, hm⟩ := h
    exact hm.1

private def siteProduct {m : ℕ} (a : Fin m) (z : Configuration m × Configuration m) : ℝ :=
  Paper.spinSign (z.1 a) * Paper.spinSign (z.2 a)

private theorem replica_site_mean (D : Trial) (hρ : 0 < D.ρ) (q : Level) (a : Fin D.N) :
    (∫ z, siteProduct a z.2 ∂replicaLaw D q) = expectedSelfOverlap D q := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let J := physicalLaw D
  let K := terminalKernel D q
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure J := ‹IsProbabilityMeasure (physicalLaw D)›
  have : IsProbabilityMeasure (vectorMeasureSpinPathLaw (n := D.N) D.profile.val
      D.β (oldTime D) D.s (oldTimeBound D)) := ‹IsProbabilityMeasure (physicalLaw D)›
  have : IsMarkovKernel K := by unfold K terminalKernel; infer_instance
  have : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hint : Integrable (fun z : ForkSample D => siteProduct a z.2) (replicaLaw D q) :=
    Integrable.of_bound ((measurable_of_finite (siteProduct a)).comp measurable_snd).aestronglyMeasurable
      1 (.of_forall fun z => by simp [siteProduct, Real.norm_eq_abs, Paper.abs_spinSign])
  change (∫ z, siteProduct a z.2 ∂(J ⊗ₘ (K ×ₖ K))) = _
  rw [Measure.integral_compProd (μ := J) (κ := K ×ₖ K) (by exact hint)]
  simp only [Kernel.prod_apply]
  calc
    _ = ∫ z : Sample D, (spinMean D q z.1 a)^2 ∂J := by
      apply integral_congr_ae
      filter_upwards [vectorConditionalTerminalSpinKernel_first_moment (n := D.N) D.profile.val
        D.β (oldTime D) D.s D.positiveBeta.ne' ht q a] with z hz
      change (∫ w, Paper.spinSign (w.1 a) * Paper.spinSign (w.2 a) ∂((K z).prod (K z))) = _
      rw [integral_prod_mul (μ := K z) (ν := K z)
        (fun σ : Configuration D.N => Paper.spinSign (σ a))
        (fun σ : Configuration D.N => Paper.spinSign (σ a))]
      change (∫ σ, Paper.spinSign (σ a) ∂K z) = spinMean D q z.1 a at hz
      rw [hz, pow_two]
    _ = ∫ z, vectorMeasureSiteSquare D.profile.val D.β (oldTime D) (oldTimeBound D) q a z
        ∂vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s :=
      integral_vectorMeasureSpinPathLaw_sample _ _ _ _ _
        _ (measurable_vectorMeasureSiteSquare _ _ _ _ _ _)
    _ = expectedSelfOverlap D q := by
      unfold expectedSelfOverlap QuantitativeFollowup.vectorMeanOverlap
      have h := integral_vectorMeasureSiteSquare_eq_self D.positiveSize D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q a
      rw [h]
      simp only [vectorMeasureSelfSquare_eq_average, vectorMeasureSiteSquare]
      rw [integral_div, integral_finsetSum]
      intro b _
      simpa only [pow_two] using QuantitativeFollowup.integrable_vectorMeanOverlap_mul
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q q b

private abbrev SourceRecord (D : Trial) {k : ℕ} (G : OriginalTree k) :=
  Couplings ((D.N - 1) + 2) × FiniteTerminalGenealogy.Records
    (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree

private def draws (D : Trial) {k : ℕ} (G : OriginalTree k) (z : SourceRecord D G) :
    Fin k → SourceSpin D :=
  fun i => spinAt (G.labels i) z.2

private theorem measurable_draws (D : Trial) {k : ℕ} (G : OriginalTree k) :
    Measurable (draws D G) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd

private theorem endpoint_pair_integral (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial)
    {k : ℕ} (hk : 0 < k) (G : OriginalTree k) {i j : Fin k} (hij : i ≠ j)
    (color : Fin 2) (F : Configuration D.N × Configuration D.N → ℝ) :
    originalTestValue D (sourceAxis (fun _ => 0) color 1) G
        (fun s => F (sourcePhysicalSpin D color (s i), sourcePhysicalSpin D color (s j))) =
      ∫ z, F z.2 ∂replicaLaw D (meetLevel G.level (G.labels i) (G.labels j)) := by
  let read : SourceRecord D G → Fin k → Configuration D.N :=
    fun z a => sourcePhysicalSpin D color (draws D G z a)
  let pair : (Fin k → Configuration D.N) → Configuration D.N × Configuration D.N :=
    fun s => (s i, s j)
  have hread : Measurable read :=
    Measurable.of_eval fun a => (measurable_of_finite (sourcePhysicalSpin D color)).comp
      ((measurable_pi_apply a).comp (measurable_draws D G))
  have hpair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hF := measurable_of_finite F
  have hmap : (sourcePhysicalSpinsLaw D G color).map pair =
      (replicaLaw D (meetLevel G.level (G.labels i) (G.labels j))).map Prod.snd :=
    (endpoint D K trial hD k G hk color).2.2 i j hij
  calc
    _ = ∫ z, F (pair z) ∂sourcePhysicalSpinsLaw D G color :=
      (integral_map hread.aemeasurable (hF.comp hpair).aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(sourcePhysicalSpinsLaw D G color).map pair :=
      (integral_map hpair.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by rw [hmap, integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]

private theorem pure_endpoint (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial)
    (p : Level) :
    activePureRow D .oneOriginal p p 1 = expectedSelfOverlap D p := by
  let a : Fin D.N := ⟨D.N-1, Nat.sub_lt D.positiveSize (by decide)⟩
  change activeRowValue D .oneOriginal p p 1 0 = _
  rw [singleFork_value, face_pure]
  have h := endpoint_pair_integral endpoint hD (by decide : 0 < 2) (singleFork p)
    (i := 0) (j := 1) (by decide) 0 (siteProduct a)
  rw [singleFork_meet] at h
  have heq (σ : SourceSpin D) :
      sourcePhysicalSpin D 0 σ a = σ (probeSite D 0) := by
    simp [sourcePhysicalSpin, a]
  simp only [siteProduct, heq] at h
  exact h.trans (replica_site_mean D (domain_time hD) p a)

private theorem mixed_as_jet
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (hjet : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial)
    (p : Level) :
    ∃ (A : SourceChoices D) (H : HistoryTree 2), RealizedSourceChoices D A ∧
      H.original = singleFork p ∧
      activeMixedRow D .oneOriginal p p 1 =
        sourceJet A (sourceFace 0 1) [0] [⟨2, H, activeProbeProduct D 0 1⟩] := by
  obtain ⟨A, hA⟩ := appends.2 D K trial hD
  obtain ⟨H, hH, _⟩ := appends.1 2 0 (singleFork p) Fin.elim0 (by decide) (fun i => i.elim0)
  let X : RawTreeTest D := ⟨2, H, activeProbeProduct D 0 1⟩
  refine ⟨A, H, hA, hH, ?_⟩
  have hpos : ∀ Y ∈ [X], 0 < Y.arity := fun Y hY =>
    List.mem_singleton.mp hY ▸ Nat.zero_lt_succ 1
  have heq : (fun x => activeRowValue D .oneOriginal p p x 1) =
      fun x => sourceJet A (sourceFace x 1) [] [X] := by
    funext x
    rw [singleFork_value]
    simp [sourceJet, X, RawTreeTest.value, hH]
  unfold activeMixedRow
  rw [heq]
  exact (sourceJet_deriv_face_zero hjet hD hA [X] hpos).derivWithin
    (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))

private theorem endpoint_rest_defect_zero (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial)
    {k : ℕ} (hk : 0 < k) (G : OriginalTree k) {i j : Fin k} (hij : i ≠ j)
    (hcenter : extendedMean D (meetLevel G.level (G.labels i) (G.labels j)) =
      expectedSelfOverlap D (meetLevel G.level (G.labels i) (G.labels j))) :
    originalTestValue D (sourceFace 0 1) G
      (fun s => sourceDefect D (meetLevel G.level (G.labels i) (G.labels j)) (s i) (s j)) = 0 := by
  let q := meetLevel G.level (G.labels i) (G.labels j)
  change extendedMean D q = expectedSelfOverlap D q at hcenter
  let a (i : Fin (D.N - 1)) : Fin D.N := ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
  have hsize := hD.2.1
  have hN : ((D.N-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show D.N-1 ≠ 0 by omega)
  let F (z : Configuration D.N × Configuration D.N) :=
    (1 / ((D.N - 1 : ℕ) : ℝ)) * ∑ u, siteProduct (a u) z
  have hread (σ τ : SourceSpin D) :
      F (sourcePhysicalSpin D 1 σ, sourcePhysicalSpin D 1 τ) = sourceRestOverlap D σ τ := by
    unfold F sourceRestOverlap overlap
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    simp [siteProduct, sourcePhysicalSpin, a, u.isLt]
  have h := endpoint_pair_integral endpoint hD hk G hij 1 (fun z => F z - extendedMean D q)
  simp only [hread, ← face_mixed] at h
  change originalTestValue D (sourceFace 0 1) G (fun s => sourceDefect D q (s i) (s j)) = 0
  unfold sourceDefect
  rw [h]
  have : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have integrableSite (u : Fin (D.N - 1)) :
      Integrable (fun z : ForkSample D => siteProduct (a u) z.2) (replicaLaw D q) :=
    Integrable.of_bound ((measurable_of_finite (siteProduct (a u))).comp
      measurable_snd).aestronglyMeasurable 1 (.of_forall fun z => by
        simp [siteProduct, Real.norm_eq_abs, Paper.abs_spinSign])
  have integrableRest : Integrable (fun z : ForkSample D => F z.2) (replicaLaw D q) :=
    (integrable_finsetSum _ (fun u _ => integrableSite u)).const_mul _
  rw [integral_sub integrableRest (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul, F, integral_const_mul]
  rw [integral_finsetSum _ (fun u _ => integrableSite u)]
  simp_rw [replica_site_mean D (domain_time hD) q, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hcenter]
  field_simp
  ring

private theorem fieldNodeDepth_le {j d : ℕ} (T : FiniteTerminalGenealogy j)
    (p : List FieldStep) (hp : fieldNodeDepth T p = some d) : d ≤ j := by
  induction T generalizing p with
  | leaf =>
    cases p
    · simpa [fieldNodeDepth] using hp.symm
    · simp [fieldNodeDepth] at hp
  | @advance n T ih =>
    cases p with
    | nil =>
      have h : n+1 = d := Option.some.inj hp
      omega
    | cons s rest =>
      cases s
      · exact (ih rest hp).trans (Nat.le_succ n)
      · simp [fieldNodeDepth] at hp
      · simp [fieldNodeDepth] at hp
  | @fork n T U ihT ihU =>
    cases p with
    | nil =>
      have h : n = d := Option.some.inj hp
      omega
    | cons s rest =>
      cases s
      · simp [fieldNodeDepth] at hp
      · exact ihT rest hp
      · exact ihU rest hp

private theorem fieldNodeDepth_prefix {j d : ℕ} (T : FiniteTerminalGenealogy j)
    (p b : List FieldStep) (hp : fieldNodeDepth T (p++b) = some d) :
    ∃ e, fieldNodeDepth T p = some e ∧ d ≤ e := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨0,rfl,fieldNodeDepth_le _ _ hp⟩
    | cons s rest => simp [fieldNodeDepth] at hp
  | @advance n T ih =>
    cases p with
    | nil => exact ⟨n+1,rfl,fieldNodeDepth_le _ _ hp⟩
    | cons s rest =>
      cases s
      · exact ih rest hp
      · simp [fieldNodeDepth] at hp
      · simp [fieldNodeDepth] at hp
  | @fork n T U ihT ihU =>
    cases p with
    | nil => exact ⟨n,rfl,fieldNodeDepth_le _ _ hp⟩
    | cons s rest =>
      cases s
      · simp [fieldNodeDepth] at hp
      · exact ihT rest hp
      · exact ihU rest hp

private theorem prefix_sameLevel_samePoint {v k : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p b : List FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j) (hd : fieldNodeDepth G.tree (p++b) = some d)
    (hlevel : G.level j = G.level d) :
    C.point (p++b) = C.point p := by
  induction b using List.reverseRecOn generalizing d with
  | nil => simp
  | append_singleton bs s ih =>
    rw [← List.append_assoc] at hd ⊢
    obtain ⟨e, he, hde⟩ := fieldNodeDepth_prefix G.tree (p++bs) [s] hd
    obtain ⟨j', hj', hej'⟩ := fieldNodeDepth_prefix G.tree p bs he
    have hej : e ≤ j := by
      have h := Option.some.inj (hj'.symm.trans hp)
      simpa only [h] using hej'
    have hje : G.level j = G.level e := by
      refine le_antisymm (G.schedule.1 hej) ?_
      exact (G.schedule.1 hde).trans_eq hlevel.symm
    have hed : G.level e = G.level d := hje.symm.trans hlevel
    have h := C.edge (p++bs) s e d he hd
    rw [ite_eq_left hed] at h
    exact h.trans (ih he hje)

private theorem fieldNodeDepth_terminalNode {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) : fieldNodeDepth T (terminalNode T a) = some 0 := by
  induction T with
  | leaf => rfl
  | advance _ ih => exact ih a
  | fork _ _ ih₁ ih₂ =>
    cases a with
    | inl b => exact ih₁ b
    | inr b => exact ih₂ b

private theorem prependCommonPrefix (s : FieldStep) {p xs ys : List FieldStep}
    (hx : p <+: xs) (hy : p <+: ys)
    (hmax : ∀ q, q <+: xs → q <+: ys → q <+: p) :
    s :: p <+: s :: xs ∧ s :: p <+: s :: ys ∧
    ∀ q, q <+: s :: xs → q <+: s :: ys → q <+: s :: p := by
  refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hx⟩,
    List.cons_prefix_cons.mpr ⟨rfl, hy⟩, ?_⟩
  intro q hqx hqy
  cases q with
  | nil => exact List.nil_prefix
  | cons head rest =>
    obtain ⟨rfl, hrest⟩ := List.cons_prefix_cons.mp hqx
    exact List.cons_prefix_cons.mpr ⟨rfl, hmax rest hrest (List.cons_prefix_cons.mp hqy).2⟩

private theorem commonNativePath {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) :
    ∃ p : List FieldStep,
      fieldNodeDepth T p = some (observationCommonLevel T a b) ∧
      p <+: terminalNode T a ∧ p <+: terminalNode T b ∧
      ∀ q, q <+: terminalNode T a → q <+: terminalNode T b → q <+: p := by
  induction T with
  | leaf =>
    exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ h _ => h⟩
  | advance U ih =>
    obtain ⟨p, hp, hpa, hpb, hmax⟩ := ih a b
    exact ⟨.advance :: p, hp, prependCommonPrefix .advance hpa hpb hmax⟩
  | fork U V ihU ihV =>
    have different {s t : FieldStep} (hst : s ≠ t) {xs ys q : List FieldStep}
        (hx : q <+: s :: xs) (hy : q <+: t :: ys) : q <+: [] := by
      cases q with
      | nil => exact List.nil_prefix
      | cons head rest =>
        exact (hst ((List.cons_prefix_cons.mp hx).1.symm.trans (List.cons_prefix_cons.mp hy).1)).elim
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨p, hp, ha, hb, hmax⟩ := ihU a b
      exact ⟨.left :: p, hp, prependCommonPrefix .left ha hb hmax⟩
    · exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · exact ⟨[], rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · obtain ⟨p, hp, ha, hb, hmax⟩ := ihV a b
      exact ⟨.right :: p, hp, prependCommonPrefix .right ha hb hmax⟩

private theorem prefix_level_le {k : ℕ} (G : OriginalTree k) {p q : List FieldStep}
    {d d' : ℕ} (hpre : p <+: q) (hp : fieldNodeDepth G.tree p = some d)
    (hq : fieldNodeDepth G.tree q = some d') : G.level d ≤ G.level d' := by
  obtain ⟨s,hs⟩ := hpre
  rw [← hs] at hq
  obtain ⟨e,he,hle⟩ := fieldNodeDepth_prefix G.tree p s hq
  have hed := Option.some.inj (he.symm.trans hp)
  exact G.schedule.1 (hed ▸ hle)

private theorem legalAddress_le_top {v k : ℕ} {T : MarkedSkeleton v k}
    {a : TreeAddress v} (h : legalAddress T a) : a.2 ≤ T.level a.1 :=
  h.elim Eq.le (fun e => e.2.le)

private theorem differentPoint_edge {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j) (hd : fieldNodeDepth G.tree (p++[s]) = some d)
    (hne : C.point (p++[s]) ≠ C.point p) :
    samePositiveSegment T (C.point p) (C.point (p++[s])) := by
  have ed := C.edge p s j d hp hd
  split_ifs at ed
  · exact False.elim (hne ed)
  · exact ed

private theorem differentIndex_edge {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j) (hd : fieldNodeDepth G.tree (p++[s]) = some d)
    (hne : (C.point (p++[s])).1 ≠ (C.point p).1) :
    (C.point p).2 = T.level (C.point p).1 ∧
      (C.point (p++[s])).1 ≠ 0 ∧ T.parent (C.point (p++[s])).1 = (C.point p).1 :=
  (differentPoint_edge C p s hp hd (fun h => hne (congrArg Prod.fst h))).2.resolve_left
    (fun h => hne h.symm)

private theorem reaches_point_top_aux {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (b p : List FieldStep) {d : ℕ}
    (hd : fieldNodeDepth G.tree (p++b) = some d)
    (htop : (C.point (p++b)).2 = T.level (C.point (p++b)).1) :
    ∃ q j, p <+: q ∧ q <+: (p++b) ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = ((C.point p).1,T.level (C.point p).1) := by
  induction b generalizing p with
  | nil =>
    have hp : fieldNodeDepth G.tree p = some d := by simpa only [List.append_nil] using hd
    have hpc : C.point p = ((C.point p).1,T.level (C.point p).1) :=
      Prod.ext rfl (by simpa only [List.append_nil] using htop)
    exact ⟨p,d,List.prefix_refl _,by simp,hp,hpc⟩
  | cons s b ih =>
    let p' := p++[s]
    have hep : p'++b = p++s::b := by simp [p',List.append_assoc]
    have hd' : fieldNodeDepth G.tree (p'++b) = some d := hep.symm ▸ hd
    obtain ⟨j,hp',_⟩ := fieldNodeDepth_prefix G.tree p' b hd'
    by_cases hsame : (C.point p').1 = (C.point p).1
    · obtain ⟨q,j,hpre,hsub,hq,hqC⟩ := ih p' hd' (hep.symm ▸ htop)
      exact ⟨q,j,(List.prefix_append p [s]).trans hpre,hep ▸ hsub,hq,
        hqC.trans (by rw [hsame])⟩
    · obtain ⟨j',hp,_⟩ := fieldNodeDepth_prefix G.tree p [s] hp'
      have ht := (differentIndex_edge C p s hp hp' hsame).1
      exact ⟨p,j',List.prefix_refl _,List.prefix_append _ _,hp,Prod.ext rfl ht⟩

private theorem meet_vertex {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    ∃ v, meetLevel H.original.level (H.original.labels i) (H.original.labels j) = H.skeleton.level v := by
  let G := H.original
  let T := H.skeleton
  let C := H.contraction
  let d := observationCommonLevel G.tree (G.labels i) (G.labels j)
  obtain ⟨p, hp, hi, hj, hmax⟩ := commonNativePath G.tree (G.labels i) (G.labels j)
  change fieldNodeDepth G.tree p = some d at hp
  have htop (a : Fin k) (ha : p <+: terminalNode G.tree (G.labels a)) :
      ∃ w e, w <+: terminalNode G.tree (G.labels a) ∧ fieldNodeDepth G.tree w = some e ∧
        C.point w = ((C.point p).1, T.level (C.point p).1) := by
    obtain ⟨b, hb⟩ := ha
    have hterm := fieldNodeDepth_terminalNode G.tree (G.labels a)
    rw [← hb] at hterm
    have htop : (C.point (p ++ b)).2 = T.level (C.point (p ++ b)).1 := by
      rw [hb, C.terminals, T.ends]
    obtain ⟨w, e, _, hpre, hw, hwC⟩ := reaches_point_top_aux C b p hterm htop
    exact ⟨w, e, hb ▸ hpre, hw, hwC⟩
  obtain ⟨u, du, hui, hu, huC⟩ := htop i hi
  obtain ⟨w, dw, hwj, hw, hwC⟩ := htop j hj
  obtain ⟨r, s, t, e, hru, hrw, hr, he, _⟩ := C.zeroOnly u w du dw hu hw (huC.trans hwC.symm)
  have hlevel : G.level e = T.level (C.point p).1 :=
    he.trans ((C.location u du hu).2.symm.trans (congrArg Prod.snd huC))
  refine ⟨(C.point p).1, le_antisymm ?_ ?_⟩
  · change G.level d ≤ T.level (C.point p).1
    rw [← (C.location p d hp).2]
    exact legalAddress_le_top (C.location p d hp).1
  · change T.level (C.point p).1 ≤ G.level d
    rw [← hlevel]
    exact prefix_level_le G (hmax r ((show r <+: u from ⟨s, hru.symm⟩).trans hui)
      ((show r <+: w from ⟨t, hrw.symm⟩).trans hwj)) hr hp

private theorem meet_ne_terminal {k : ℕ} (H : HistoryTree k) {i j : Fin k}
    (hij : H.skeleton.terminal i ≠ H.skeleton.terminal j) :
    meetLevel H.original.level (H.original.labels i) (H.original.labels j) ≠ 1 := by
  let G := H.original
  let C := H.contraction
  obtain ⟨p, hp, hi, hj, _⟩ := commonNativePath G.tree (G.labels i) (G.labels j)
  intro htop
  have eq (a : Fin k) (ha : p <+: terminalNode G.tree (G.labels a)) :
      C.point p = (H.skeleton.terminal a, 1) := by
    obtain ⟨s, hs⟩ := ha
    have hterm := fieldNodeDepth_terminalNode G.tree (G.labels a)
    rw [← hs] at hterm
    have he := prefix_sameLevel_samePoint C p s hp hterm (htop.trans G.schedule.2.1.symm)
    rw [hs, C.terminals] at he
    exact he.symm
  exact hij (congrArg Prod.fst ((eq i hi).symm.trans (eq j hj)))

private theorem base_vertex {p : Level} {H : HistoryTree 2} (hH : H.original = singleFork p)
    (v : Fin (H.vertices + 1)) :
    H.skeleton.level v = 0 ∨ H.skeleton.level v = p ∨ H.skeleton.level v = 1 := by
  obtain ⟨path, d, hd, hv⟩ := H.contraction.onto v
  have h := (H.contraction.location path d hd).2
  rw [hv] at h
  change H.skeleton.level v = H.original.level d at h
  rw [hH] at h
  obtain _ | _ | d := d
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

private theorem kept_level {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (E : KeepsHistory H J) (v : Fin (H.vertices+1)) :
    J.skeleton.level (E.vertex v) = H.skeleton.level v := by
  have h := E.same_time (v, H.skeleton.level v) (Or.inl rfl)
  rwa [E.keep_vertex] at h

private theorem located_level {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {b : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (hb : legalAddress H.skeleton b) (hv : Located B b v) :
    B.after.skeleton.level v = b.2 := by
  have h := B.keep.same_time b hb
  rwa [hv] at h

private theorem fresh_distinct_old {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {v : Fin (B.after.vertices+1)} {l : Fin B.arity}
    (h : FreshExit B v l) (hv : B.after.skeleton.level v ≠ 1) (i : Fin k) :
    B.after.skeleton.terminal (B.keep.spin i) ≠ B.after.skeleton.terminal l := by
  have hf := h.2
  dsimp only at hf
  rw [ite_eq_right hv] at hf
  intro he
  apply hf.2.2 (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) (Or.inl rfl)
  unfold Located
  rw [B.keep.keep_vertex, B.keep.terminals, he]

private theorem support_or_root_center (D : Trial) {q : Level}
    (hq : q = 0 ∨ q ∈ freeSupport D) (hq1 : q ≠ 1) :
    extendedMean D q = expectedSelfOverlap D q := by
  rcases hq with h | h
  · subst q
    simp [extendedMean, clockAnchors, anchorMean, QuantitativeFollowup.vectorMeanOverlap_zero,
      expectedSelfOverlap]
  · exact extendedMean_eq_expectedSelfOverlap_of_freeSupport D h hq1

private theorem append_center {D : Trial} {p : Level} (hp : p ∈ freeSupport D)
    {H : HistoryTree 2} (hH : H.original = singleFork p) (B : AddressedAppend H)
    (attach : List (TreeAddress H.vertices)) (added : List (Fin (B.after.vertices+1)))
    (honly : OnlyAppendVertices B attach added)
    (hattach : ∀ b ∈ attach, legalAddress H.skeleton b ∧ (b.2 = 0 ∨ b.2 ∈ freeSupport D ∨ b.2 = 1))
    (hadded : ∀ v ∈ added, B.after.skeleton.level v ∈ freeSupport D ∨ B.after.skeleton.level v = 1)
    (ht : B.after.skeleton.terminal B.first ≠ B.after.skeleton.terminal B.second) :
    let G := B.after.original
    let q := meetLevel G.level (G.labels B.first) (G.labels B.second)
    extendedMean D q = expectedSelfOverlap D q := by
  intro G q
  have hn := meet_ne_terminal B.after ht
  obtain ⟨v, hv⟩ := meet_vertex B.after B.first B.second
  have hv1 : B.after.skeleton.level v ≠ 1 := fun h => hn (hv.trans h)
  apply support_or_root_center D _ hn
  rw [hv]
  rcases honly v with ⟨j, rfl⟩ | ⟨b, hb, hloc⟩ | hv'
  · rw [kept_level]
    rcases base_vertex hH j with h | h | h
    · exact Or.inl h
    · exact Or.inr (h.symm ▸ hp)
    · exact (hv1 ((kept_level B.keep j).trans h)).elim
  · rw [located_level (hattach b hb).1 hloc]
    rcases (hattach b hb).2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hv1 ((located_level (hattach b hb).1 hloc).trans h)).elim
  · exact Or.inr ((hadded v hv').resolve_right hv1)

private theorem meet_of_same_terminal {k : ℕ} (H : HistoryTree k) {i j : Fin k}
    (he : H.skeleton.terminal i = H.skeleton.terminal j) :
    meetLevel H.original.level (H.original.labels i) (H.original.labels j) = 1 := by
  let G := H.original
  let C := H.contraction
  let a := terminalNode G.tree (G.labels i)
  let b := terminalNode G.tree (G.labels j)
  have ha := fieldNodeDepth_terminalNode G.tree (G.labels i)
  have hb := fieldNodeDepth_terminalNode G.tree (G.labels j)
  have hab : C.point a = C.point b := by
    dsimp only [a, b]
    rw [C.terminals, C.terminals, he]
  obtain ⟨p, hp, hi, hj, hmax⟩ := commonNativePath G.tree (G.labels i) (G.labels j)
  obtain ⟨r, u, v, d, hu, hv, hr, htop, _⟩ := C.zeroOnly a b 0 0 ha hb hab
  have hpre := hmax r ⟨u, hu.symm⟩ ⟨v, hv.symm⟩
  have h := prefix_level_le G hpre hr hp
  rw [htop, G.schedule.2.1] at h
  exact le_antisymm le_top h

private theorem singleFork_terminal_injective {p : Level} (hp1 : p ≠ 1)
    {H : HistoryTree 2} (hH : H.original = singleFork p) :
    Function.Injective H.skeleton.terminal := by
  have h01 : H.skeleton.terminal 0 ≠ H.skeleton.terminal 1 := by
    intro h
    have hmeet := meet_of_same_terminal H h
    rw [hH, singleFork_meet] at hmeet
    exact hp1 hmeet
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h01 h).elim
  · exact (h01 h.symm).elim
  · rfl

private theorem terminal_degree_one {k v : ℕ} (T : MarkedSkeleton v k)
    (hinj : Function.Injective T.terminal) {i : Fin (v+1)} (hi : T.level i = 1) :
    outgoingCount T i = 1 := by
  classical
  obtain ⟨a, ha⟩ := T.occupied i hi
  have hempty : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have hx := (T.parentEarlier j h.1).2
    rw [h.2, hi] at hx
    exact (not_lt_of_ge le_top) hx
  have hone : Finset.univ.filter (fun b => T.terminal b = i) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← ha, hinj.eq_iff]
  simp [outgoingCount, hempty, hone]

private theorem freeRank_support (D : Trial) :
    ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D := by
  have hm : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have h := (ae_map_iff hm.aemeasurable (freeMeasure D).isClosed_support.measurableSet).1
    (show ∀ᵐ q ∂(freeRanks D.s).map (freeQuantile D), q ∈ freeSupport D by
      rw [show (freeRanks D.s).map (freeQuantile D) = freeMeasure D from
        QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s]
      exact ae_iff.mpr Measure.measure_compl_support)
  exact (ae_restrict_mem measurableSet_Ioo).and h

private def usableAddress (D : Trial) {k v : ℕ} (T : MarkedSkeleton v k)
    (b : AddressChoice v) : Prop :=
  legalChoice D T b ∧ (choiceAddress D T b).2 ≠ 1 ∧
    ((choiceAddress D T b).2 = 0 ∨ (choiceAddress D T b).2 ∈ freeSupport D)

private theorem usableAddress_legal {D : Trial} {k v : ℕ} {T : MarkedSkeleton v k}
    {b : AddressChoice v} (h : usableAddress D T b) : legalAddress T (choiceAddress D T b) := by
  cases b with
  | inl i => exact Or.inl rfl
  | inr p => exact h.1.2

private theorem fork_address_support {D : Trial} {p : Level} (hp : prescribedOriginal D p)
    (hTop : (1 : Level) ∉ freeSupport D) {H : HistoryTree 2} (hH : H.original = singleFork p) :
    ∀ᵐ b ∂addressRankMeasure D H.skeleton, usableAddress D H.skeleton b := by
  classical
  let T := H.skeleton
  have hQuantile : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hm (i : Fin (H.vertices+1)) : MeasurableSet {w | legalAddress T (i, freeQuantile D w)} := by
    change MeasurableSet (freeQuantile D ⁻¹'
      ({T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i)))
    exact hQuantile ((measurableSet_singleton _).union measurableSet_Ioo)
  have hGood : MeasurableSet {b | usableAddress D T b} := by
    rw [measurableSet_sum_iff]
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    have hq : Measurable (fun z : Fin (H.vertices+1) × ℝ => freeQuantile D z.2) :=
      hQuantile.comp measurable_snd
    have hl : Measurable (fun z : Fin (H.vertices+1) × ℝ => T.level z.1) :=
      (measurable_of_countable T.level).comp measurable_fst
    have hl' : Measurable (fun z : Fin (H.vertices+1) × ℝ => T.level (T.parent z.1)) :=
      (measurable_of_countable (T.level ∘ T.parent)).comp measurable_fst
    change MeasurableSet {z : Fin (H.vertices+1) × ℝ |
      (z.2 ∈ Ioo 0 (1-D.s) ∧ (freeQuantile D z.2 = T.level z.1 ∨
        T.level (T.parent z.1) < freeQuantile D z.2 ∧ freeQuantile D z.2 < T.level z.1)) ∧
      freeQuantile D z.2 ≠ 1 ∧ (freeQuantile D z.2 = 0 ∨ freeQuantile D z.2 ∈ freeSupport D)}
    exact ((measurable_snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun hq hl).union ((measurableSet_lt hl' hq).inter (measurableSet_lt hq hl)))).inter
      ((hq (measurableSet_singleton _).compl).inter
        (hq ((measurableSet_singleton _).union (freeMeasure D).isClosed_support.measurableSet)))
  have hp1 : p ≠ 1 := fun h => hTop (h ▸ hp.2)
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · by_cases ht : T.level i = 1
    · have hd := terminal_degree_one T (singleFork_terminal_injective hp1 hH) ht
      simp [T] at hd
      simp [hd]
    · apply Measure.ae_smul_measure
      rw [ae_dirac_iff hGood]
      refine ⟨trivial, ht, ?_⟩
      change T.level i = 0 ∨ T.level i ∈ freeSupport D
      rcases base_vertex hH i with h | h | h
      · exact Or.inl h
      · exact Or.inr (h.symm ▸ hp.2)
      · exact (ht h).elim
  · have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice H.vertices)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hi.aemeasurable hGood]
    filter_upwards [ae_restrict_of_ae (s := {w | legalAddress T (i, freeQuantile D w)})
      (freeRank_support D), ae_restrict_mem (μ := freeRanks D.s) (hm i)] with w hw hl
    exact ⟨⟨hw.1, hl⟩, fun h => hTop (h ▸ hw.2), Or.inr hw.2⟩

private theorem terminal_excluded (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial) :
    (1 : Level) ∉ freeSupport D := by
  have ht := hD.2.2.2.2
  cases trial with
  | ordinary => exact (contact D hD.2.1 hD.1 ht.2.1 ht.1).2
  | hard =>
    obtain ⟨_, _, μ, _, _, hp⟩ := ht
    exact (slope.2.1 D _ hp).2.2.2
  | middle =>
    obtain ⟨_, _, _, μ, _, hp⟩ := ht
    exact (slope.2.1 D _ hp).2.2.2

private def CenteredAtMixedFace (D : Trial) : Prop :=
  ∀ {k : ℕ} (G : OriginalTree k) {i j : Fin k}, i ≠ j →
  let q := meetLevel G.level (G.labels i) (G.labels j)
  extendedMean D q = expectedSelfOverlap D q →
  ∀ W : (Fin k → Bool) → ℝ,
    originalTestValue D (sourceFace 0 1) G
      (fun σ => W (fun a => σ a (probeSite D 0)) * sourceDefect D q (σ i) (σ j)) = 0

private theorem centered_jet {D : Trial} {p : Level} (hp : prescribedOriginal D p)
    (htop : (1 : Level) ∉ freeSupport D) {H : HistoryTree 2} (hH : H.original = singleFork p)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A) (hcentered : CenteredAtMixedFace D) :
    sourceJet A (sourceFace 0 1) [0] [⟨2, H, activeProbeProduct D 0 1⟩] = 0 := by
  classical
  let X : RawTreeTest D := ⟨2, H, activeProbeProduct D 0 1⟩
  let S := A 2 H
  let F := sourcePairTest D 0 (sourceDefect D)
  let val (B : AddressedAppend H) := (X.insert B F).value (sourceFace 0 1)
  let T := H.skeleton
  let ω := addressRankMeasure D T
  have hω := fork_address_support hp htop hH
  have hgeom : CanonicalAppendGeometry S := (hA 2 H (by decide)).1
  have hbase := singleFork_terminal_injective (fun h => htop (h ▸ hp.2)) hH
  have zero_val (B : AddressedAppend H)
      (attach : List (TreeAddress H.vertices)) (added : List (Fin (B.after.vertices+1)))
      (honly : OnlyAppendVertices B attach added)
      (hattach : ∀ b ∈ attach, legalAddress T b ∧ (b.2 = 0 ∨ b.2 ∈ freeSupport D ∨ b.2 = 1))
      (hadded : ∀ v ∈ added, B.after.skeleton.level v ∈ freeSupport D ∨ B.after.skeleton.level v = 1)
      (ht : B.after.skeleton.terminal B.first ≠ B.after.skeleton.terminal B.second) :
      val B = 0 := by
    let W (e : Fin B.arity → Bool) :=
      (Paper.spinSign (e (B.keep.spin 0)) * Paper.spinSign (e (B.keep.spin 1))) *
        (Paper.spinSign (e B.first) * Paper.spinSign (e B.second))
    have hz := hcentered B.after.original B.distinct
      (append_center hp.2 hH B attach added honly hattach hadded ht) W
    change originalTestValue D (sourceFace 0 1) B.after.original (X.insert B F).test = 0
    have heq : (X.insert B F).test = fun σ =>
        W (fun a => σ a (probeSite D 0)) *
          sourceDefect D (meetLevel B.after.original.level
            (B.after.original.labels B.first) (B.after.original.labels B.second))
            (σ B.first) (σ B.second) := by
      funext σ
      simp only [RawTreeTest.insert, insertedTest, W, X, F, activeProbeProduct,
        sourcePairTest, sourceProbeFeature, Function.comp_apply]
      ring
    rw [heq]
    exact hz
  have attach_ok (b : AddressChoice H.vertices) (hb : usableAddress D T b) :
      legalAddress T (choiceAddress D T b) ∧
        ((choiceAddress D T b).2 = 0 ∨ (choiceAddress D T b).2 ∈ freeSupport D ∨
          (choiceAddress D T b).2 = 1) :=
    ⟨usableAddress_legal hb, hb.2.2.imp_right Or.inl⟩
  have zero_old (i j : Fin 2) (hij : i ≠ j) : val (S.oldPair i j hij) = 0 := by
    obtain ⟨h1, h2, hOnly, _⟩ := hgeom.1 i j hij
    apply zero_val (S.oldPair i j hij) [] [] hOnly (by simp) (by simp)
    rw [h1, h2, ← (S.oldPair i j hij).keep.terminals, ← (S.oldPair i j hij).keep.terminals]
    intro h
    have hc : (S.oldPair i j hij).keep.point (T.terminal i, T.level (T.terminal i)) =
        (S.oldPair i j hij).keep.point (T.terminal j, T.level (T.terminal j)) := by
      rw [(S.oldPair i j hij).keep.keep_vertex, (S.oldPair i j hij).keep.keep_vertex, h]
    exact hij (hbase (congrArg Prod.fst
      ((S.oldPair i j hij).keep.point_injective _ _ (Or.inl rfl) (Or.inl rfl) hc)))
  have zero_oldFresh (i : Fin 2) (b : AddressChoice H.vertices) (hb : usableAddress D T b) :
      val (S.oldFresh i b) = 0 := by
    let B := S.oldFresh i b
    obtain ⟨v, hv, h1, h2, hOnly, _⟩ := hgeom.2.1 i b hb.1
    have hnv : B.after.skeleton.level v ≠ 1 :=
      (located_level (usableAddress_legal hb) hv).trans_ne hb.2.1
    apply zero_val B [choiceAddress D T b] [B.after.skeleton.terminal B.second] hOnly
    · simpa using attach_ok b hb
    · simp [B.after.skeleton.ends]
    · rw [h1]
      exact fresh_distinct_old h2 hnv i
  have zero_separate (b c : AddressChoice H.vertices) (hb : usableAddress D T b)
      (hc : usableAddress D T c) : val (S.separate b c) = 0 := by
    let B := S.separate b c
    obtain ⟨v, u, hv, hu, _, _, hd, hOnly, _⟩ := hgeom.2.2.1 b c hb.1 hc.1
    apply zero_val B [choiceAddress D T b, choiceAddress D T c]
      [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] hOnly
    · simpa using And.intro (attach_ok b hb) (attach_ok c hc)
    · simp [B.after.skeleton.ends]
    · exact fun h => hb.2.1 ((located_level (usableAddress_legal hb) hv).symm.trans (hd h).2)
  have zero_same (b : AddressChoice H.vertices) (hb : usableAddress D T b) :
      val (S.same b) = 0 := by
    let B := S.same b
    obtain ⟨v, hv, _, _, hd, hOnly, _⟩ := hgeom.2.2.2.1 b hb.1
    apply zero_val B [choiceAddress D T b]
      [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] hOnly
    · simpa using attach_ok b hb
    · simp [B.after.skeleton.ends]
    · exact fun h => hb.2.1 ((located_level (usableAddress_legal hb) hv).symm.trans (hd h).2)
  have zero_branch (b : AddressChoice H.vertices) (w : ℝ) (hb : usableAddress D T b)
      (hw : w ∈ Ioo 0 (1-D.s)) (hs : freeQuantile D w ∈ freeSupport D)
      (hlt : (choiceAddress D T b).2 < freeQuantile D w) : val (S.branch b w) = 0 := by
    let B := S.branch b w
    obtain ⟨v, z, _, _, hz, _, _, _, _, hd, hOnly, _⟩ := hgeom.2.2.2.2.1 b w hb.1 hw hlt
    apply zero_val B [choiceAddress D T b]
      [z, B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] hOnly
    · simpa using attach_ok b hb
    · rintro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact Or.inl (hz.symm ▸ hs)
      · exact Or.inr (B.after.skeleton.ends _)
      · exact Or.inr (B.after.skeleton.ends _)
    · exact fun h => htop (hz.symm.trans (hd h).2 ▸ hs)
  have zero_independent (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s))
      (hs : freeQuantile D w ∈ freeSupport D) :
      (rawIndependentTest D (S.independent w) F).value (sourceFace 0 1) = 0 := by
    let J := S.independent w
    obtain ⟨z, hz, hm, hAll, _, _⟩ := hgeom.2.2.2.2.2 w hw
    have ht : J.skeleton.terminal 0 ≠ J.skeleton.terminal 1 := by
      intro h
      change addressMeet J.skeleton (J.skeleton.terminal 0, 1)
        (J.skeleton.terminal 1, 1) = freeQuantile D w at hm
      simp only [addressMeet, h, ite_true, min_self] at hm
      exact htop (hm.symm ▸ hs)
    have hne := meet_ne_terminal J ht
    obtain ⟨v, hv⟩ := meet_vertex J 0 1
    have hc : extendedMean D (meetLevel J.original.level (J.original.labels 0) (J.original.labels 1)) =
        expectedSelfOverlap D (meetLevel J.original.level (J.original.labels 0) (J.original.labels 1)) := by
      apply support_or_root_center D _ hne
      have hnv : J.skeleton.level v ≠ 1 := fun h => hne (hv.trans h)
      rw [hv]
      rcases hAll v with rfl | rfl | rfl | rfl
      · exact Or.inl J.skeleton.rootLevel
      · exact Or.inr (hz.symm ▸ hs)
      · exact (hnv (J.skeleton.ends _)).elim
      · exact (hnv (J.skeleton.ends _)).elim
    exact hcentered J.original (by decide : (0 : Fin 2) ≠ 1) hc
      (fun e => Paper.spinSign (e 0) * Paper.spinSign (e 1))
  have hEval : sourceEvaluationFor X S F
      (fun Ys => ((Ys.map fun Y => Y.value (sourceFace 0 1))).prod) = 0 := by
    unfold sourceEvaluationFor rankedSourceEvaluation
    change (∑ i : Fin 2, ∑ j : Fin 2, if i = j then 0 else
          (if h : i ≠ j then val (S.oldPair i j h) * 1 else 0)) -
        2 * (∑ i : Fin 2, ∫ a, val (S.oldFresh i a) * 1 ∂ω) +
        (∫ a, (∫ b, val (S.separate a b) * 1 ∂ω) ∂ω) +
        (∫ a, cdf D (choiceAddress D T a).2 * (val (S.same a) * 1) ∂ω) +
        (∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
          val (S.branch a w) * 1 ∂freeRanks D.s) ∂ω) +
        D.s * ∫ w, X.value (sourceFace 0 1) *
          ((rawIndependentTest D (S.independent w) F).value (sourceFace 0 1) * 1) ∂freeRanks D.s = 0
    simp only [mul_one]
    have h1 (i j : Fin 2) : (if i = j then 0 else
        (if h : i ≠ j then val (S.oldPair i j h) else 0)) = 0 := by
      by_cases h : i = j
      · simp [h]
      · simp [h, zero_old i j h]
    have h2 (i : Fin 2) : (∫ a, val (S.oldFresh i a) ∂ω) = 0 := by
      rw [← integral_zero]
      exact integral_congr_ae (hω.mono fun a ha => zero_oldFresh i a ha)
    have h3 : (∫ a, (∫ b, val (S.separate a b) ∂ω) ∂ω) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hω] with a ha
      rw [← integral_zero]
      exact integral_congr_ae (hω.mono fun b hb => zero_separate a b ha hb)
    have h4 : (∫ a, cdf D (choiceAddress D T a).2 * val (S.same a) ∂ω) = 0 := by
      rw [← integral_zero]
      exact integral_congr_ae (hω.mono fun a ha => by
        change _ * val (S.same a) = 0
        rw [zero_same a ha, mul_zero])
    have h5 : (∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w},
        val (S.branch a w) ∂freeRanks D.s) ∂ω) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hω] with a ha
      rw [← integral_zero]
      apply integral_congr_ae
      have hq : Measurable (freeQuantile D) :=
        QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
      filter_upwards [ae_restrict_of_ae (s := {w | (choiceAddress D T a).2 < freeQuantile D w})
        (freeRank_support D), ae_restrict_mem (μ := freeRanks D.s) (measurableSet_lt measurable_const hq)]
        with w hw hw'
      exact zero_branch a w ha hw.1 hw.2 hw'
    have h6 : (∫ w, X.value (sourceFace 0 1) *
        (rawIndependentTest D (S.independent w) F).value (sourceFace 0 1) ∂freeRanks D.s) = 0 := by
      calc
        _ = ∫ _w : ℝ, (0 : ℝ) ∂freeRanks D.s := by
          exact integral_congr_ae ((freeRank_support D).mono fun w hw => by
            change _ * (rawIndependentTest D (S.independent w) F).value (sourceFace 0 1) = 0
            rw [zero_independent w hw.1 hw.2, mul_zero])
        _ = _ := integral_zero _ _
    simp only [h1, h2, h3, h4, h5, h6, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]
  change sourceJet A (sourceFace 0 1) [0] [X] = 0
  simp only [sourceJet, differentiateSourceProduct, List.append_nil, add_zero]
  change incidentVariance D / 2 * sourceEvaluationFor X S F _ = 0
  rw [hEval, mul_zero]

open SpinGlass.AT

private def rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) : Field m →L[ℝ] Field m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => Real.sqrt (v i : ℝ) * z i)
      map_add' := by
        intro z w
        ext i
        simp [mul_add]
      map_smul' := by
        intro c z
        ext i
        simp [mul_left_comm] }

@[simp] private theorem rowGaussianDiagonal_apply {m : ℕ} (v : Fin m → ℝ≥0)
    (z : Field m) (i : Fin m) :
    rowGaussianDiagonal v z i = Real.sqrt (v i : ℝ) * z i := rfl

private def rowGaussianEnergy (m : ℕ) : Field m →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun σ => ∑ i, x i * Paper.spinSign (σ i))
      map_add' := by
        intro x y
        ext σ
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext σ
        simp [Finset.mul_sum, mul_assoc] }

@[simp] private theorem rowGaussianEnergy_apply {m : ℕ} (x : Field m) (σ : Configuration m) :
    rowGaussianEnergy m x σ = ∑ i, x i * Paper.spinSign (σ i) := rfl

private theorem map_rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) :
    (stdGaussian (Field m)).map (fun z => WithLp.ofLp (rowGaussianDiagonal v z)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hscale (i : Fin m) :
      (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v i : ℝ) * z) = gaussianReal 0 (v i) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt (v i).coe_nonneg]
  let D : (Fin m → ℝ) → (Fin m → ℝ) := fun z i => Real.sqrt (v i : ℝ) * z i
  have hD : Measurable D := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  change (stdGaussian (Field m)).map (D ∘ WithLp.ofLp) = _
  rw [← Measure.map_map hD (WithLp.measurable_ofLp 2 _), stdGaussian_map_ofLp]
  simpa only [hscale, D] using
    (Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (f := fun i (z : ℝ) => Real.sqrt (v i : ℝ) * z) (fun _ => by fun_prop))

private theorem map_rowWienerIncrement {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map
      (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable)]
  simp_rw [(Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _).map_eq]

private theorem rowWienerLogAverage_eq_gaussian {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (mass : ℝ) (F : (Fin m → ℝ) → ℝ) (hF : Measurable F) :
    OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
        (fun w => F (edgeField R a x w b)) =
      OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass
        (fun z => F (x + WithLp.ofLp
          (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal) z))) := by
  let v : Fin m → ℝ≥0 := fun i => (R.clock i b - R.clock i a).toNNReal
  let W : VectorBrownianSample m → (Fin m → ℝ) :=
    fun w i => Paper.canonicalBrownian (v i) (w i)
  let G : Field m → (Fin m → ℝ) := fun z => WithLp.ofLp (rowGaussianDiagonal v z)
  have hW : Measurable W :=
    Measurable.of_eval fun i => (Paper.measurable_canonicalBrownian (v i)).comp
      (measurable_pi_apply i)
  have hG : Measurable G :=
    (WithLp.measurable_ofLp 2 _).comp (rowGaussianDiagonal v).continuous.measurable
  have h : Measurable (fun z : Fin m → ℝ => F (x + z)) :=
    hF.comp (measurable_const.add measurable_id)
  change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass (fun w => F (x + W w)) =
    OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass (fun z => F (x + G z))
  rw [← OverlapPaper.sourceLogAverage_map _ W hW mass _ h, map_rowWienerIncrement,
    ← map_rowGaussianDiagonal, OverlapPaper.sourceLogAverage_map _ G hG mass _ h]

private def rowGaussianInput {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Field m →L[ℝ] FiniteStateField (Configuration m) :=
  (rowGaussianEnergy m).comp (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal))

private theorem markedGridPotential_eq_finiteStateGaussianTerminalCascade {m : ℕ}
    (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x =
      finiteStateGaussianTerminalCascade (rowEnergy R g 0)
        (fun l => Paper.parisiCDF R.μ (q (l + 1)))
        (fun l => rowGaussianInput R (q (l + 1)) (q l)) j
        (rowGaussianEnergy m (WithLp.toLp 2 x)) := by
  induction j generalizing x with
  | zero =>
    simp [markedGridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
      gtStateLogPartition, gtStatePartition, rowEnergy]
  | succ j ih =>
    let mass := Paper.parisiCDF R.μ (q (j + 1))
    let a := q (j + 1)
    let b := q j
    let F := markedGridPotential R g q j
    change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
      (fun w => F (edgeField R a x w b)) = _
    rw [rowWienerLogAverage_eq_gaussian R a b x mass F (measurable_markedGridPotential R g q j)]
    unfold finiteStateGaussianTerminalCascade
    rw [finiteStateGaussianCascade]
    unfold finiteStateGaussianStep
    congr 1
    funext z
    dsimp only [F, a, b]
    rw [ih]
    congr 1
    rw [rowGaussianInput, ContinuousLinearMap.comp_apply, ← map_add]
    rfl

private theorem rowGaussianInput_single {m : ℕ} (R : CascadeRow m) (a b : Level)
    (i : Fin m) (σ : Configuration m) :
    rowGaussianInput R a b (EuclideanSpace.single i 1) σ =
      Real.sqrt ((R.clock i b - R.clock i a).toNNReal : ℝ) * Paper.spinSign (σ i) := by
  rw [rowGaussianInput, ContinuousLinearMap.comp_apply, rowGaussianEnergy_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem rowGaussianInput_covariance {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (rowGaussianInput R a b) σ τ =
      ∑ i, (R.clock i b - R.clock i a) * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro i _
  have hi := sub_nonneg.mpr (hc i hab)
  rw [rowGaussianInput_single, rowGaussianInput_single, Real.coe_toNNReal _ hi]
  calc
    _ = (Real.sqrt (R.clock i b - R.clock i a)) ^ 2 *
          Paper.spinSign (σ i) * Paper.spinSign (τ i) := by ring
    _ = _ := by rw [Real.sq_sqrt hi]

private theorem rowGaussianStep_split {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    (mass : ℝ) (F : FiniteStateField (Configuration m) → ℝ) {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    finiteStateGaussianStep mass (rowGaussianInput R a b)
        (finiteStateGaussianStep mass (rowGaussianInput R b c) F) =
      finiteStateGaussianStep mass (rowGaussianInput R a c) F := by
  funext H
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ F hF H
  intro σ τ
  rw [rowGaussianInput_covariance R hc (hab.trans hbc),
    rowGaussianInput_covariance R hc hab, rowGaussianInput_covariance R hc hbc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem gridPotential_eq_markedGridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x = markedGridPotential R g (SKUpper.rowGridLevel a n) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, markedGridPotential, SKUpper.rowGridLevel, ih]
    rfl

private theorem rowGridLevel_antitone (a : Level) (k : ℕ) :
    Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have h₁ : 0 ≤ 1-(a:ℝ) := sub_nonneg.mpr a.property.2
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h h₁) (Nat.cast_nonneg _)) _

private theorem rowGridLevel_zero (a : Level) (k : ℕ) : rowGridLevel a k 0 = 1 := by
  unfold rowGridLevel
  simp

private theorem rowGridLevel_self (a : Level) {k : ℕ} (hk : k ≠ 0) :
    rowGridLevel a k k = a := by
  unfold rowGridLevel
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_div_cancel_right₀ _ h, sub_sub_cancel]
  exact projIcc_of_mem _ a.property

private theorem gaussianStep_mass_mono {m : ℕ} {L : Field m →L[ℝ] FiniteStateField (Configuration m)}
    {U : FiniteStateField (Configuration m) → ℝ} {C : ℝ≥0} (hU : LipschitzWith C U)
    (x : FiniteStateField (Configuration m)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    finiteStateGaussianStep s L U x ≤ finiteStateGaussianStep t L U x := by
  let μ := stdGaussian (Field m)
  let f := fun z => U (x + L z)
  let B := fun z => Real.exp (t * f z)
  have ht := hs.trans_le hst
  have hi := integrable_exp_finiteStateGaussian_lipschitz U hU L x s
  have hi' := integrable_exp_finiteStateGaussian_lipschitz U hU L x t
  have he (z : Field m) : B z ^ (s / t) = Real.exp (s * f z) := by
    simp only [B, ← Real.exp_mul]
    congr 1
    field_simp
  have hJ := (Real.concaveOn_rpow (div_nonneg hs.le ht.le) ((div_le_one ht).2 hst)).le_map_integral
    (Real.continuous_rpow_const (div_nonneg hs.le ht.le)).continuousOn isClosed_Ici
    (Eventually.of_forall fun z => (Real.exp_pos (t * f z)).le) hi'
    (by
      change Integrable (fun z => B z ^ (s/t)) μ
      simp only [he]
      exact hi)
  change (∫ z, B z ^ (s/t) ∂μ) ≤ (∫ z, B z ∂μ) ^ (s/t) at hJ
  simp only [he] at hJ
  have hf' : 0 < ∫ z, B z ∂μ := integral_exp_pos hi'
  have hlog := Real.log_le_log (integral_exp_pos hi) hJ
  rw [Real.log_rpow hf'] at hlog
  unfold finiteStateGaussianStep OverlapPaper.sourceLogAverage
  rw [ite_eq_right hs.ne', ite_eq_right ht.ne']
  change Real.log (∫ z, Real.exp (s * f z) ∂μ) / s ≤ Real.log (∫ z, B z ∂μ) / t
  calc
    _ ≤ (s / t * Real.log (∫ z, B z ∂μ)) / s := div_le_div_of_nonneg_right hlog hs.le
    _ = _ := by field_simp

private theorem grid_refinement {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hf : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (q r : ℕ → Level) (hr : Antitone r)
    (hqr : ∀ j, r (2*j) = q j) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x ≤ markedGridPotential R g r (2*j) x := by
  simp only [markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  let V := rowEnergy R g 0
  let a (q : ℕ → Level) (i : ℕ) := Paper.parisiCDF R.μ (q (i+1))
  let L (q : ℕ → Level) (i : ℕ) := rowGaussianInput R (q (i+1)) (q i)
  let U (q : ℕ → Level) := finiteStateGaussianTerminalCascade V (a q) (L q)
  have hmass (z : Level) : 0 < Paper.parisiCDF R.μ z :=
    hs.trans_le (scalarFloor_cdf_lower hf z.property.1)
  have hLip (q : ℕ → Level) (i : ℕ) : LipschitzWith 1 (U q i) :=
    finiteStateGaussianTerminalCascade_lipschitz V (a q) (fun i => (hmass _).le) (L q) i
  suffices ∀ j x, U q j x ≤ U r (2*j) x from this j _
  intro j
  induction j with
  | zero => intro z; rfl
  | succ j ih =>
    intro z
    let l := r (2*j+2)
    let u := r (2*j+1)
    let v := r (2*j)
    let b : ℝ := Paper.parisiCDF R.μ l
    let b' : ℝ := Paper.parisiCDF R.μ u
    have hl : l ≤ u := hr (by omega)
    have hu : u ≤ v := hr (by omega)
    have hq0 : q j = v := (hqr j).symm
    have hq1 : q (j+1) = l := by
      rw [← hqr (j+1)]
      congr 1
    have hL : L q j = rowGaussianInput R l v := by simp [L, hq0, hq1]
    have hm : a q j = b := by simp [a, hq1, b]
    have he : 2*(j+1) = (2*j+1)+1 := by omega
    rw [he]
    change finiteStateGaussianStep (a q j) (L q j) (U q j) z ≤
      finiteStateGaussianStep b (rowGaussianInput R l u)
        (finiteStateGaussianStep b' (rowGaussianInput R u v) (U r (2*j))) z
    rw [hL, hm, ← congrFun (rowGaussianStep_split R hc hl hu b (U q j) (hLip q j)) z]
    apply finiteStateGaussianStep_mono _ (hmass l).le _ _ _
      (finiteStateGaussianStep_lipschitz _ (hLip q j) b (hmass l).le _)
      (finiteStateGaussianStep_lipschitz _ (hLip r (2*j)) b' (hmass u).le _)
    intro y
    exact (finiteStateGaussianStep_mono _ (hmass l).le _ _ _ (hLip q j) (hLip r (2*j)) ih y).trans
      (gaussianStep_mass_mono (hLip r (2*j)) y (hmass l) (Paper.parisiCDF_monotone _ hl))

private theorem grid_converges {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (hs : 0 < R.s) (hf : R.μ ∈ scalarFloor R.s) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun j : ℕ => gridPotential R g a (2^j) (2^j) x) atTop (𝓝 (rowPotential R g a x)) := by
  let f (j : ℕ) := gridPotential R g a (2^j) (2^j) x
  have hm : Monotone f := monotone_nat_of_le_succ fun j => by
    have he : 2^(j+1) = 2*(2^j : ℕ) := by rw [pow_succ, mul_comm]
    rw [show f j = _ from gridPotential_eq_markedGridPotential ..,
      show f (j+1) = gridPotential R g a (2^(j+1)) (2^(j+1)) x from rfl,
      he, gridPotential_eq_markedGridPotential]
    refine grid_refinement R hc hs hf g _ _ (rowGridLevel_antitone _ _) (fun i => ?_) _ _
    unfold rowGridLevel
    congr 2
    push_cast
    have h : (2 : ℝ)^j ≠ 0 := by positivity
    field_simp
  have hB : BddAbove (range f) := by
    refine ⟨rowAnnealedTail R g a x, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hh := gridPotential_le_rowAnnealedTail R hc g a (2^j) (2^j) x
    rw [rowGridLevel_self a (by positivity)] at hh
    exact hh
  have hlim := tendsto_atTop_ciSup hm hB
  unfold rowPotential
  rw [show limUnder atTop f = _ from hlim.limUnder_eq]
  exact hlim

private theorem monotoneOn_gapInterpolation {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  let E := fun x => if x ∈ A then f x else f (l x) + (x - l x) / (r x - l x) * (f (r x) - f (l x))
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f (l x) ≤ E x ∧ E x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [E, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      simp only [E, ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  change MonotoneOn E (Icc 0 1)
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
    have hl' : l x = l y := congrArg sSup hL
    have hr' : r y = r x := congrArg sInf hR
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [E, ite_eq_right hxA, ite_eq_right hyA, ← hl', hr']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · rfl
  have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
  have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
  by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
  · simp [anchorMean, h₀, h₁]
  · simp [anchorMean, h₀, h₁, hy₀, (hmem _).1]
  · simp [anchorMean, h₀, h₁, hx₁, (hmem _).2]
  · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
      hmono (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)

private theorem extended_clock_bounds (contact : OrdinaryContactStatement)
    (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial) :
    Monotone (extendedMean D) ∧ LipschitzWith 4 (extendedMean D) := by
  classical
  let A := clockAnchors D
  have hclosed : IsClosed A :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : A ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hc := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hzero : (0 : ℝ) ∈ A := by simp [A, clockAnchors]
  have hone : (1 : ℝ) ∈ A := by simp [A, clockAnchors]
  let f := anchorMean D
  have hf := (anchorMean_monotoneOn D (domain_time hD)).mono hsub
  have hno := terminal_excluded contact slope hD
  have hm : Monotone (extendedMean D) :=
    fun q r h => monotoneOn_gapInterpolation hc hzero hone hf q.property r.property h
  refine ⟨hm, ?_⟩
  have spec : (∀ q ∈ freeSupport D, ∀ z : Level,
      |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ)-(q : ℝ)|) ∧
      (∀ q ∈ freeSupport D, 1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ))) := by
    have ht := hD.2.2.2.2
    have pen (C : ℝ → ℝ) (h : Penalized D C) :
        (∀ q ∈ freeSupport D, ∀ z : Level,
          |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ)-(q : ℝ)|) ∧
        (∀ q ∈ freeSupport D, 1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ))) := by
      refine ⟨(slope.1 D C h).2, fun q hq => ?_⟩
      linarith [(slope.2.1 D C h).2.1 q hq, q.property.2]
    cases trial with
    | ordinary =>
      obtain ⟨ho, hρ, _, _⟩ := ht
      have hmean := (contact D hD.2.1 hD.1 hρ ho).1
      refine ⟨fun q hq z => ?_, fun q hq => ?_⟩
      · linarith [slope.2.2 D hD.1 hρ ho q hq z, abs_nonneg ((z : ℝ)-(q : ℝ))]
      · rw [hmean q hq]
        linarith [q.property.2]
    | hard =>
      obtain ⟨_, _, μ, _, _, hp⟩ := ht
      exact pen _ hp
    | middle =>
      obtain ⟨_, _, _, μ, _, hp⟩ := ht
      exact pen _ hp
  have heq (q : Level) (hq : q ∈ freeSupport D) : f (q : ℝ) = expectedSelfOverlap D q := by
    have ha : (q : ℝ) ∈ A := Or.inl ⟨q, hq, rfl⟩
    have hh := extendedMean_eq_expectedSelfOverlap_of_freeSupport D hq (fun h => hno (h ▸ hq))
    change (q : ℝ) ∈ clockAnchors D at ha
    simpa only [extendedMean, ha, ite_true, f] using hh
  have get (x : ℝ) (hx : x ∈ A) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
      ∃ q ∈ freeSupport D, (q : ℝ) = x := by
    rcases hx with h | h
    · exact h
    · simp [hx₀, hx₁] at h
  have hlin : MonotoneOn (fun x => 4*x-f x) A := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    have hx₁ : x ≠ 1 := (hxy.trans_le (hsub hy).2).ne
    have hy₀ : y ≠ 0 := ((hsub hx).1.trans_lt hxy).ne'
    change 4*x-f x ≤ 4*y-f y
    by_cases hx₀ : x = 0 <;> by_cases hy₁ : y = 1
    · subst x y
      norm_num [f, anchorMean]
    · obtain ⟨q, hq, rfl⟩ := get y hy hy₀ hy₁
      subst x
      have hz : expectedSelfOverlap D 0 = 0 := QuantitativeFollowup.vectorMeanOverlap_zero
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      have h := (abs_le.mp (spec.1 q hq 0)).1
      change - (4 * |0 - (q : ℝ)|) ≤ expectedSelfOverlap D 0 - expectedSelfOverlap D q at h
      rw [hz, zero_sub, abs_neg, abs_of_nonneg q.property.1] at h
      rw [heq q hq]
      simp only [f, anchorMean, zero_ne_one, ite_false, ite_true, mul_zero, sub_zero]
      linarith
    · obtain ⟨q, hq, rfl⟩ := get x hx hx₀ hx₁
      subst y
      rw [heq q hq]
      have h := spec.2 q hq
      simp only [f, anchorMean, ite_true]
      linarith
    · obtain ⟨p, hp, rfl⟩ := get x hx hx₀ hx₁
      obtain ⟨q, hq, rfl⟩ := get y hy hy₀ hy₁
      rw [heq p hp, heq q hq]
      have h := (abs_le.mp (spec.1 p hp q)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at h
      linarith
  let E (g : ℝ → ℝ) (x : ℝ) :=
    if x ∈ A then g x else
      g (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) /
        (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (g (sInf (A ∩ Ici x)) - g (sSup (A ∩ Iic x)))
  have hE (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : E (fun t => 4*t-f t) x = 4*x - E f x := by
    unfold E
    split_ifs with h
    · rfl
    · let l := sSup (A ∩ Iic x)
      let r := sInf (A ∩ Ici x)
      have hl := (hc.inter_right isClosed_Iic).isGreatest_sSup ⟨0, hzero, hx.1⟩
      have hr := (hc.inter_right isClosed_Ici).isLeast_sInf ⟨1, hone, hx.2⟩
      have hl' : l < x := lt_of_le_of_ne hl.1.2 (fun he => h (he ▸ hl.1.1))
      have hr' : x ≤ r := hr.1.2
      have hnr : r-l ≠ 0 := (sub_pos.mpr (hl'.trans_le hr')).ne'
      change (4*l-f l) + (x-l)/(r-l)*((4*r-f r)-(4*l-f l)) =
        4*x - (f l + (x-l)/(r-l)*(f r-f l))
      field_simp
      ring
  have one_order (p q : Level) (hpq : p ≤ q) :
      extendedMean D q - extendedMean D p ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
    have h := monotoneOn_gapInterpolation hc hzero hone hlin p.property q.property hpq
    change E (fun x => 4*x-f x) p ≤ E (fun x => 4*x-f x) q at h
    rw [hE p p.property, hE q q.property] at h
    change 4 * (p : ℝ) - extendedMean D p ≤ 4 * (q : ℝ) - extendedMean D q at h
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have bound (p q : Level) (h : p ≤ q) :
      dist (extendedMean D q) (extendedMean D p) ≤ 4 * dist q p := by
    change dist (extendedMean D q) (extendedMean D p) ≤ 4 * dist (q : ℝ) (p : ℝ)
    have h' : (p : ℝ) ≤ (q : ℝ) := h
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm h)),
      abs_of_nonneg (sub_nonneg.mpr h')]
    exact one_order p q h
  rcases le_total p q with h | h
  · rw [dist_comm (extendedMean D p), dist_comm p]
    exact bound p q h
  · exact bound q p h

private theorem endpoint_admissible (contact : OrdinaryContactStatement)
    (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hd : sourceTestDomain D K trial) :
    AdmissibleRow (twoProbeRow D (sourceFace 0 1)) := by
  obtain ⟨hm, hl⟩ := extended_clock_bounds contact slope hd
  let ζ := sourceFace 0 1
  have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hα : 0 ≤ incidentVariance D := by
    unfold incidentVariance oldTime
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
      (sub_nonneg.mpr hN)) (Nat.cast_nonneg _)
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have ez : extendedMean D 0 = 0 := by simp [extendedMean, clockAnchors, anchorMean]
  have lin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have basic (b : ℝ) (hb : 0 ≤ b) :
      let f := fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ) + b * extendedMean D q
      f 0 = 0 ∧ Monotone f ∧ ∃ M : ℝ≥0, LipschitzWith M f := by
    refine ⟨by simp [ez], fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h hs)
      (mul_le_mul_of_nonneg_left (hm h) hb), ?_⟩
    exact ⟨_, ((lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp lin).add
      ((lipschitzWith_smul (β := ℝ) b).comp hl)⟩
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, D.profile.property, ?_, ?_⟩
  · intro e
    change 0 ≤ (twoProbeRow D ζ).bondVar e
    dsimp only [twoProbeRow]
    split_ifs <;> first
      | exact le_rfl
      | exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (Nat.cast_nonneg _)
      | exact div_nonneg (mul_nonneg (ζ 0).property.1 hα) (Nat.cast_nonneg _)
      | exact div_nonneg (mul_nonneg (ζ 1).property.1 hα) (Nat.cast_nonneg _)
  · intro i
    change _ ∧ Monotone ((twoProbeRow D ζ).clock i) ∧ _
    dsimp only [twoProbeRow]
    split_ifs <;> first
      | simpa using basic 0 le_rfl
      | exact basic _ (mul_nonneg (sub_nonneg.mpr (ζ 0).property.2) hα)
      | exact basic _ (mul_nonneg (sub_nonneg.mpr (ζ 1).property.2) hα)

private def splitSite {n : ℕ} (p : Fin (n+1)) (S : Type) [MeasurableSpace S] :
    (Fin (n+1) → S) ≃ᵐ (Fin 1 → S) × (Fin n → S) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => S) p).trans
    ((MeasurableEquiv.piUnique (fun _ : Fin 1 => S)).symm.prodCongr (MeasurableEquiv.refl _))

private theorem split_wiener {n : ℕ} (p : Fin (n+1)) :
    MeasurePreserving (splitSite p Paper.BrownianSample) (vectorBrownianMeasure (n+1))
      ((vectorBrownianMeasure 1).prod (vectorBrownianMeasure n)) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Paper.canonicalBrownianMeasure) p
  have h₂ := measurePreserving_piUnique (fun _ : Fin 1 => Paper.canonicalBrownianMeasure)
  exact (h₂.symm (MeasurableEquiv.piUnique _)).prod (MeasurePreserving.id _ ) |>.comp h₁

private def liftEdge {n : ℕ} (p : Fin (n+1)) (e : Edge n) : Edge (n+1) :=
  ⟨(p.succAbove e.1.1, p.succAbove e.1.2), Fin.strictMono_succAbove p e.2⟩

private def restRow {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) : CascadeRow n :=
  ⟨R.μ, R.s, R.bondVar ∘ liftEdge p, R.bondShift ∘ liftEdge p, R.clock ∘ p.succAbove⟩

private def scalarRow {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) : CascadeRow 1 :=
  ⟨R.μ, R.s, 0, 0, fun _ => R.clock p⟩

private theorem restRow_admissible {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) : AdmissibleRow (restRow p R) :=
  ⟨hR.1, hR.2.1, fun e => hR.2.2.1 (liftEdge p e), fun i => hR.2.2.2 (p.succAbove i)⟩

private theorem scalarRow_admissible {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) : AdmissibleRow (scalarRow p R) :=
  ⟨hR.1, hR.2.1, fun _ => le_rfl, fun _ => hR.2.2.2 p⟩

private theorem split_edgeField {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) (a b : Level)
    (x : Fin (n+1) → ℝ) (w : VectorBrownianSample (n+1)) :
    splitSite p ℝ (edgeField R a x w b) =
      (edgeField (scalarRow p R) a (splitSite p ℝ x).1 (splitSite p _ w).1 b,
        edgeField (restRow p R) a (splitSite p ℝ x).2 (splitSite p _ w).2 b) := rfl

private def Isolated {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) : Prop :=
  ∀ e, (e.1.1 = p ∨ e.1.2 = p) → R.bondVar e = 0 ∧ R.bondShift e = 0

private theorem split_energy {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (h : Isolated p R) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ)
    (σ : Configuration (n+1)) :
    rowEnergy R g x σ =
      rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 (splitSite p _ σ).1 +
      rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 (splitSite p _ σ).2 := by
  classical
  let f (e : Edge (n+1)) := (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
    Paper.spinSign (σ e.1.1) * Paper.spinSign (σ e.1.2)
  have hs : ∑ e : Edge n, f (liftEdge p e) = ∑ e : Edge (n+1), f e := by
    let emb : Edge n ↪ Edge (n+1) := ⟨liftEdge p, fun e d he => by
      apply Subtype.ext
      exact Prod.ext (p.succAbove_right_injective (congrArg (fun b : Edge (n+1) => b.1.1) he))
        (p.succAbove_right_injective (congrArg (fun b : Edge (n+1) => b.1.2) he))⟩
    change (∑ e : Edge n, f (emb e)) = _
    rw [← Finset.sum_map (f := f) (e := emb)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hin : e.1.1 = p ∨ e.1.2 = p := by
      by_contra! hn
      obtain ⟨i, hi⟩ : e.1.1 ∈ Set.range p.succAbove := by simpa using hn.1
      obtain ⟨j, hj⟩ : e.1.2 ∈ Set.range p.succAbove := by simpa using hn.2
      have hij : i < j := (Fin.strictMono_succAbove p).lt_iff_lt.mp (by rw [hi, hj]; exact e.2)
      apply he
      exact Finset.mem_map.mpr ⟨⟨(i,j), hij⟩, Finset.mem_univ _, Subtype.ext (Prod.ext hi hj)⟩
    obtain ⟨hv, hd⟩ := h e hin
    simp [f, hv, hd]
  have he : IsEmpty (Edge 1) := ⟨fun e => by have ht := e.2; omega⟩
  unfold rowEnergy
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (x p * Paper.spinSign (σ p) + _) + (∑ e, f e) =
    x p * Paper.spinSign (σ p) + (_ + ∑ e, f (liftEdge p e))
  rw [hs, add_assoc]
  rfl

private theorem split_partition {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (h : Isolated p R) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (∑ σ : Configuration (n+1), Real.exp (rowEnergy R g x σ)) =
      (∑ σ : Configuration 1, Real.exp (rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 σ)) *
      (∑ σ : Configuration n,
        Real.exp (rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 σ)) := by
  classical
  let e := splitSite p Bool
  let f (u : Configuration 1) := Real.exp (rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 u)
  let F (v : Configuration n) :=
    Real.exp (rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 v)
  calc
    _ = ∑ z : Configuration 1 × Configuration n, Real.exp (rowEnergy R g x (e.symm z)) :=
      (e.toEquiv.symm.sum_comp _).symm
    _ = ∑ z : Configuration 1 × Configuration n, f z.1 * F z.2 := by
      apply Finset.sum_congr rfl
      intro z _
      have hs := split_energy p h g x (e.symm z)
      change _ = rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 (e (e.symm z)).1 +
        rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 (e (e.symm z)).2 at hs
      rw [hs, e.apply_symm_apply, Real.exp_add]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]

private theorem split_grid {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (g : Couplings (n+1))
    (q : ℕ → Level) (hq : Antitone q) (hq0 : q 0 = 1) (j : ℕ) (x : Fin (n+1) → ℝ) :
    markedGridPotential R g q j x =
      markedGridPotential (scalarRow p R) 0 q j (splitSite p ℝ x).1 +
      markedGridPotential (restRow p R) (g ∘ liftEdge p) q j (splitSite p ℝ x).2 := by
  induction j generalizing x with
  | zero =>
    simp only [markedGridPotential]
    rw [split_partition p h,
      Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne']
  | succ j ih =>
    let a := q (j+1)
    let b := q j
    let c := Paper.parisiCDF R.μ a
    let x₁ := (splitSite p ℝ x).1
    let x₂ := (splitSite p ℝ x).2
    let f := fun w => Real.exp (c * markedGridPotential (scalarRow p R) 0 q j
      (edgeField (scalarRow p R) a x₁ w b))
    let F := fun w => Real.exp (c * markedGridPotential (restRow p R) (g ∘ liftEdge p) q j
      (edgeField (restRow p R) a x₂ w b))
    have hc : 0 < c := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 a.property.1)
    have hf : Integrable f (vectorBrownianMeasure 1) := markedGridExponentialIntegrability 1 (scalarRow p R) (scalarRow_admissible p hR)
      0 q hq hq0 j x₁
    have hF : Integrable F (vectorBrownianMeasure n) := markedGridExponentialIntegrability n (restRow p R) (restRow_admissible p hR)
      (g ∘ liftEdge p) q hq hq0 j x₂
    have hh : (∫ w, Real.exp (c * markedGridPotential R g q j (edgeField R a x w b))
        ∂vectorBrownianMeasure (n+1)) =
          (∫ w, f w ∂vectorBrownianMeasure 1) * (∫ w, F w ∂vectorBrownianMeasure n) := by
      simp_rw [ih, split_edgeField, mul_add, Real.exp_add]
      calc
        _ = ∫ z : VectorBrownianSample 1 × VectorBrownianSample n, f z.1 * F z.2
            ∂(vectorBrownianMeasure 1).prod (vectorBrownianMeasure n) :=
          (split_wiener p).integral_comp (splitSite p _).measurableEmbedding _
        _ = _ := integral_prod_mul f F
    simp only [markedGridPotential]
    change (if c = 0 then _ else _) = (if c = 0 then _ else _) + (if c = 0 then _ else _)
    simp only [ite_eq_right hc.ne']
    change Real.log _ / c = Real.log (∫ w, f w ∂vectorBrownianMeasure 1) / c +
      Real.log (∫ w, F w ∂vectorBrownianMeasure n) / c
    rw [hh, Real.log_mul (integral_exp_pos hf).ne' (integral_exp_pos hF).ne', add_div]

private theorem split_potential {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (g : Couplings (n+1)) (a : Level)
    (x : Fin (n+1) → ℝ) :
    rowPotential R g a x =
      rowPotential (scalarRow p R) 0 a (splitSite p ℝ x).1 +
      rowPotential (restRow p R) (g ∘ liftEdge p) a (splitSite p ℝ x).2 := by
  have lim {m : ℕ} (R : CascadeRow m) (h : AdmissibleRow R) (g) (a) (x) :=
    grid_converges R (fun i => (h.2.2.2 i).2.1) h.1.1 h.2.1 g a x
  refine tendsto_nhds_unique (lim R hR g a x) (((lim (scalarRow p R)
    (scalarRow_admissible p hR) 0 a (splitSite p ℝ x).1).add
    (lim (restRow p R) (restRow_admissible p hR) (g ∘ liftEdge p) a (splitSite p ℝ x).2)).congr' ?_)
  apply Eventually.of_forall
  intro k
  simp only [gridPotential_eq_markedGridPotential]
  exact (split_grid p hR h g _ (rowGridLevel_antitone _ _) (rowGridLevel_zero _ _) _ x).symm

private theorem measurable_clock {m : ℕ} {R : CascadeRow m} (h : AdmissibleRow R) (i : Fin m) :
    Measurable (R.clock i) := (h.2.2.2 i).2.1.measurable

private theorem potential_along_edge_integrable {m : ℕ} {R : CascadeRow m}
    (hR : AdmissibleRow R) (g : Couplings m) (a b : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) :
    IntegrableOn (fun q => rowPotential R g q (edgeField R a x w q)) (Ioo a b)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  have hClk := fun i => (hR.2.2.2 i).2.2.choose_spec.continuous
  let y := fun q : Level => edgeField R a x w q
  have hy : Continuous y := by
    apply continuous_pi
    intro i
    exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
      (continuous_real_toNNReal.comp ((hClk i).sub continuous_const)))
  have hEnergy (σ : Configuration m) : Continuous (fun q => rowEnergy R g (y q) σ) := by
    unfold rowEnergy
    exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy).mul continuous_const).add
      continuous_const
  have hC : Continuous (fun q => Real.exp (rowAnnealedTail R g q (y q))) := by
    simp only [exp_rowAnnealedTail]
    refine (continuous_const.add (continuous_finsetSum _ (fun σ _ => Real.continuous_exp.comp (hEnergy σ)))).mul ?_
    exact Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ =>
      continuous_const.sub (hClk i)).div_const _)
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hC.continuousOn
  have hf : Measurable (fun q => rowPotential R g q (y q)) :=
    (Marked.measurable_rowPotential R (measurable_clock hR)).comp
      (measurable_const.prodMk (measurable_id.prodMk hy.measurable))
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have : IsFiniteMeasure ν := QuantitativeFollowup.parisiFreeMeasure_finite R.μ R.s
  apply Integrable.integrableOn
  apply Integrable.of_bound (μ := ν) hf.aestronglyMeasurable (max (rowBondAbsSum R g) M)
  apply Eventually.of_forall
  intro q
  have lim := grid_converges R (fun i => (hR.2.2.2 i).2.1) hR.1.1 hR.2.1 g q (y q)
  have hlo : -rowBondAbsSum R g ≤ rowPotential R g q (y q) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    exact Eventually.of_forall fun j => by
      change -rowBondAbsSum R g ≤ gridPotential R g q (2^j) (2^j) (y q)
      rw [gridPotential_eq_markedGridPotential]
      exact markedGridPotential_lower R hR g _ (rowGridLevel_antitone _ _)
        (rowGridLevel_zero _ _) _ _
  have hhi : rowPotential R g q (y q) ≤ rowAnnealedTail R g q (y q) := by
    apply le_of_tendsto lim
    exact Eventually.of_forall fun j => by
      have h := gridPotential_le_rowAnnealedTail R (fun i => (hR.2.2.2 i).2.1)
        g q (2^j) (2^j) (y q)
      rwa [rowGridLevel_self _ (by positivity)] at h
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hhi.trans
    ((by linarith [Real.add_one_le_exp (rowAnnealedTail R g q (y q))] :
      rowAnnealedTail R g q (y q) ≤ Real.exp (rowAnnealedTail R g q (y q))).trans
      ((hM ⟨q, mem_univ _, rfl⟩).trans (le_max_right _ _)))⟩

private theorem map_split_density {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : β → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  change (∫⁻ a in e ⁻¹' s, f (e a) ∂μ) = _
  rw [← lintegral_map hf e.measurable, ← Measure.restrict_map e.measurable hs, he.map_eq]

private theorem split_fresh {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)} (hR : AdmissibleRow R)
    (h : Isolated p R) (g : Couplings (n+1)) (a b : Level) (x : Fin (n+1) → ℝ) :
    (freshEdge R g a b x).map (splitSite p Paper.BrownianSample) =
      (freshEdge (scalarRow p R) 0 a b (splitSite p ℝ x).1).prod
        (freshEdge (restRow p R) (g ∘ liftEdge p) a b (splitSite p ℝ x).2) := by
  let L := scalarRow p R
  let P := restRow p R
  let v := g ∘ liftEdge p
  let x₁ := (splitSite p ℝ x).1
  let x₂ := (splitSite p ℝ x).2
  let e := splitSite p Paper.BrownianSample
  let f := rowEdgeDensity L (0,a,b,x₁)
  let F := rowEdgeDensity P (v,a,b,x₂)
  have hL := scalarRow_admissible p hR
  have hP := restRow_admissible p hR
  have hf : Measurable f :=
    (measurable_rowEdgeDensity L (measurable_clock hL)
      (Marked.measurable_rowPotential L (measurable_clock hL))).comp
        (measurable_const.prodMk (measurable_id : Measurable (id : VectorBrownianSample 1 → _)))
  have hF : Measurable F :=
    (measurable_rowEdgeDensity P (measurable_clock hP)
      (Marked.measurable_rowPotential P (measurable_clock hP))).comp
        (measurable_const.prodMk (measurable_id : Measurable (id : VectorBrownianSample n → _)))
  let H := fun z : VectorBrownianSample 1 × VectorBrownianSample n => f z.1 * F z.2
  have heq : rowEdgeDensity R (g,a,b,x) = H ∘ e := by
    funext w
    let w₁ := (e w).1
    let w₂ := (e w).2
    let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
    have he : ∀ q, rowPotential R g q (edgeField R a x w q) =
      rowPotential L 0 q (edgeField L a x₁ w₁ q) +
        rowPotential P v q (edgeField P a x₂ w₂ q) := by
      intro q
      rw [split_potential p hR h, split_edgeField]
    change rowEdgeDensity R (g,a,b,x) w = f w₁ * F w₂
    dsimp only [rowEdgeDensity, f, F, Prod.fst, Prod.snd]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    by_cases hab : a = b
    · simp [hab]
    · simp only [ite_eq_right hab, he, split_potential p hR h]
      change _ - (∫ q in Ioo a b, _ + _ ∂ν) = _
      have i₁ : IntegrableOn (fun q => rowPotential L 0 q (edgeField L a x₁ w₁ q)) (Ioo a b) ν :=
        potential_along_edge_integrable hL 0 a b x₁ w₁
      have i₂ : IntegrableOn (fun q => rowPotential P v q (edgeField P a x₂ w₂ q)) (Ioo a b) ν :=
        potential_along_edge_integrable hP v a b x₂ w₂
      rw [integral_add i₁ i₂]
      dsimp only [L, P, scalarRow, restRow, v, x₁, x₂, ν]
      ring
  change ((vectorBrownianMeasure (n+1)).withDensity (rowEdgeDensity R (g,a,b,x))).map e =
    ((vectorBrownianMeasure 1).withDensity f).prod ((vectorBrownianMeasure n).withDensity F)
  rw [heq, map_split_density e (split_wiener p) H ((hf.comp measurable_fst).mul
    (hF.comp measurable_snd))]
  exact (prod_withDensity hf hF).symm

private theorem split_gibbs {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)} (h : Isolated p R)
    (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (rowGibbs R g x).map (splitSite p Bool) =
      (rowGibbs (scalarRow p R) 0 (splitSite p ℝ x).1).prod
        (rowGibbs (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2) := by
  apply Measure.ext_of_singleton
  intro z
  let e := splitSite p Bool
  have hs : e ⁻¹' {z} = {e.symm z} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact e.eq_symm_apply.symm
  rw [Measure.map_apply e.measurable (measurableSet_singleton _), hs,
    show ({z} : Set (Configuration 1 × Configuration n)) = {z.1} ×ˢ {z.2} by
      ext w; simp [Prod.ext_iff], Measure.prod_prod]
  simp only [rowGibbs, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one]
  rw [split_partition p h, split_energy p h]
  change ENNReal.ofReal ((Real.exp (_ + _)) / _) = _
  have he : splitSite p Bool (e.symm z) = z := e.apply_symm_apply z
  rw [he, Real.exp_add, ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm]

open FiniteTerminalGenealogy

private def shuffle {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] : (A × B) × (C × E) ≃ᵐ (A × C) × (B × E) :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl E)).trans
          MeasurableEquiv.prodAssoc)))).trans MeasurableEquiv.prodAssoc.symm

private theorem shuffle_preserves {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure B) (ξ : Measure C) (η : Measure E)
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving (shuffle : (A × B) × (C × E) ≃ᵐ (A × C) × (B × E))
      ((μ.prod ν).prod (ξ.prod η)) ((μ.prod ξ).prod (ν.prod η)) := by
  have swap : MeasurePreserving (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B)
      (ν.prod ξ) (ξ.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact ((measurePreserving_prodAssoc μ ξ (ν.prod η)).symm _).comp
    (((MeasurePreserving.id μ).prod
      ((measurePreserving_prodAssoc ξ ν η).comp
        ((swap.prod (MeasurePreserving.id η)).comp
          ((measurePreserving_prodAssoc ν ξ η).symm _)))).comp
            (measurePreserving_prodAssoc μ ν (ξ.prod η)))

private theorem map_compProd_pair {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (τ : Kernel C E) [IsSFiniteKernel τ] {f : A → C} {g : B → E}
    (hf : Measurable f) (hg : Measurable g) (h : ∀ x, (κ x).map g = τ (f x)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ τ := by
  have : SFinite (μ.map f) := inferInstance
  have hfg := hf.prodMap hg
  ext s hs
  rw [Measure.map_apply hfg hs, Measure.compProd_apply (hfg hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr
  intro a
  rw [← h a, Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

private theorem comp_parallel {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (ν : Measure C) [SFinite ν]
    (κ : Kernel A B) [IsSFiniteKernel κ] (τ : Kernel C E) [IsSFiniteKernel τ] :
    (κ ∥ₖ τ) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (τ ∘ₘ ν) := by
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, Kernel.comp_id]

private theorem kernel_with_input {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A B) [IsSFiniteKernel κ] (a : A) :
    (Kernel.id ×ₖ κ) a = (κ a).map (Prod.mk a) := by
  ext s hs
  rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]

private theorem shuffle_compProd {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (ν : Measure C) [SFinite ν]
    (κ : Kernel A B) [IsSFiniteKernel κ] (τ : Kernel C E) [IsSFiniteKernel τ] :
    ((μ.prod ν) ⊗ₘ (κ ∥ₖ τ)).map shuffle = (μ ⊗ₘ κ).prod (ν ⊗ₘ τ) := by
  simp only [Measure.compProd_eq_comp_prod]
  rw [Measure.map_comp _ _ shuffle.measurable, ← comp_parallel]
  congr 1
  ext1 z
  rw [Kernel.map_apply _ shuffle.measurable, kernel_with_input, Kernel.parallelComp_apply,
    Kernel.parallelComp_apply, kernel_with_input, kernel_with_input,
    Measure.map_map shuffle.measurable measurable_prodMk_left,
    Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left]
  rfl

private abbrev RowTreeRecord (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (VectorBrownianSample m) (Configuration m) T

private def splitRecord {n : ℕ} (p : Fin (n+1)) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) →
      RowTreeRecord (n+1) T ≃ᵐ RowTreeRecord 1 T × RowTreeRecord n T
  | _, .leaf => splitSite p Bool
  | _, .advance U => ((splitSite p Paper.BrownianSample).prodCongr (splitRecord p U)).trans shuffle
  | _, .fork U V => ((splitRecord p U).prodCongr (splitRecord p V)).trans shuffle

private abbrev recordKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) {d : ℕ}
    (T : FiniteTerminalGenealogy d) :=
  rowRecordKernel R q (rowScheduleKernel R q) T

private theorem recordKernel_sfinite {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) {d : ℕ}
    (T : FiniteTerminalGenealogy d) : IsSFiniteKernel (recordKernel R q T) :=
  rowRecordKernel_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance) T

private theorem recordKernel_eq {m : ℕ} {R : CascadeRow m} (h : AdmissibleRow R)
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :
    recordKernel R q T (g,x) = treeContinuation R g q T x :=
  rowRecordKernel_eq_treeContinuation_of_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance)
    (rowScheduleKernel_apply R q (measurable_clock h)
      (Marked.measurable_rowPotential R (measurable_clock h))) T (g,x)

private theorem continuation_advance {m : ℕ} {R : CascadeRow m} (h : AdmissibleRow R)
    (q : ℕ → Level) {d : ℕ} (U : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :
    treeContinuation R g q (.advance U) x =
      (freshEdge R g (q (d+1)) (q d) x) ⊗ₘ
        (recordKernel R q U).comap
          (fun w => (g, edgeField R (q (d+1)) x w (q d)))
          (measurable_const.prodMk ((measurable_edgeField_fixed R _ _).comp
            (measurable_const.prodMk measurable_id))) := by
  have : IsSFiniteKernel (recordKernel R q U) := recordKernel_sfinite R q U
  have : SFinite (freshEdge R g (q (d+1)) (q d) x) := by unfold freshEdge; infer_instance
  rw [treeContinuation, measure_compProd_eq_bind_record]
  congr 1
  funext w
  rw [Kernel.comap_apply, recordKernel_eq h]

private theorem split_continuation {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (treeContinuation R g q T x).map (splitRecord p T) =
      (treeContinuation (scalarRow p R) 0 q T (splitSite p ℝ x).1).prod
        (treeContinuation (restRow p R) (g ∘ liftEdge p) q T (splitSite p ℝ x).2) := by
  let L := scalarRow p R
  let P := restRow p R
  have hL := scalarRow_admissible p hR
  have hP := restRow_admissible p hR
  induction T generalizing x with
  | leaf => exact split_gibbs p h g x
  | fork U V ihU ihV =>
    let u := splitRecord p U
    let v := splitRecord p V
    let x₁ := (splitSite p ℝ x).1
    let x₂ := (splitSite p ℝ x).2
    let g₂ := g ∘ liftEdge p
    have ns {m d' : ℕ} {S : CascadeRow m} (hS : AdmissibleRow S) (g : Couplings m) (x : Fin m → ℝ)
        (T : FiniteTerminalGenealogy d') :
        SFinite (treeContinuation S g q T x) := by
      have : IsSFiniteKernel (recordKernel S q T) := recordKernel_sfinite S q T
      rw [← recordKernel_eq hS]
      infer_instance
    let := ns hR g x U
    let := ns hR g x V
    let := ns (scalarRow_admissible p hR) 0 (splitSite p ℝ x).1 U
    let := ns (scalarRow_admissible p hR) 0 (splitSite p ℝ x).1 V
    let := ns (restRow_admissible p hR) (g ∘ liftEdge p) (splitSite p ℝ x).2 U
    let := ns (restRow_admissible p hR) (g ∘ liftEdge p) (splitSite p ℝ x).2 V
    have : SFinite ((treeContinuation R g q V x).map v) := inferInstance
    simp only [treeContinuation, splitRecord]
    change ((treeContinuation R g q U x).prod (treeContinuation R g q V x)).map
      (shuffle ∘ Prod.map u v) = _
    rw [← Measure.map_map shuffle.measurable (u.measurable.prodMap v.measurable),
      ← Measure.map_prod_map _ _ u.measurable v.measurable, ihU, ihV]
    exact (shuffle_preserves _ _ _ _).map_eq
  | @advance d U ih =>
    let a := q (d+1)
    let b := q d
    let x₁ := (splitSite p ℝ x).1
    let x₂ := (splitSite p ℝ x).2
    let v := g ∘ liftEdge p
    let e := splitSite p Paper.BrownianSample
    let E := splitRecord p U
    let κ {m : ℕ} (S : CascadeRow m) (g : Couplings m) (y : Fin m → ℝ) :=
      (recordKernel S q U).comap (fun w => (g, edgeField S a y w b))
        (measurable_const.prodMk ((measurable_edgeField_fixed S a b).comp
          (measurable_const.prodMk measurable_id)))
    have hk {m : ℕ} (S : CascadeRow m) (g : Couplings m) (y : Fin m → ℝ) :
        IsSFiniteKernel (κ S g y) := by
      have : IsSFiniteKernel (recordKernel S q U) := recordKernel_sfinite S q U
      unfold κ
      infer_instance
    let := hk R g x
    let := hk L 0 x₁
    let := hk P v x₂
    have sf {m : ℕ} (S : CascadeRow m) (g : Couplings m) (y : Fin m → ℝ) :
        SFinite (freshEdge S g a b y) := by unfold freshEdge; infer_instance
    let := sf R g x
    let := sf L 0 x₁
    let := sf P v x₂
    rw [continuation_advance hR, continuation_advance hL, continuation_advance hP]
    change ((freshEdge R g a b x) ⊗ₘ κ R g x).map (shuffle ∘ Prod.map e E) =
      ((freshEdge L 0 a b x₁) ⊗ₘ κ L 0 x₁).prod ((freshEdge P v a b x₂) ⊗ₘ κ P v x₂)
    rw [← Measure.map_map shuffle.measurable (e.measurable.prodMap E.measurable),
      map_compProd_pair _ (κ R g x) (κ L 0 x₁ ∥ₖ κ P v x₂) e.measurable E.measurable,
      split_fresh p hR h]
    · exact shuffle_compProd _ _ _ _
    · intro w
      simp only [κ, Kernel.comap_apply, Kernel.parallelComp_apply]
      rw [recordKernel_eq hR, recordKernel_eq hL, recordKernel_eq hP]
      simpa only [split_edgeField] using ih (edgeField R a x w b)

private theorem constant_prod_comp {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [SFinite μ] (ν : Measure B) [SFinite ν]
    (κ : Kernel A C) [IsSFiniteKernel κ] :
    (Kernel.const A ν ×ₖ κ) ∘ₘ μ = ν.prod (κ ∘ₘ μ) := by
  rw [Measure.prod_comp_right]
  have h : (Kernel.const A ν ×ₖ Kernel.id) ∘ₘ μ = ν.prod μ := by
    rw [← Measure.prod_swap, ← Measure.compProd_const, Measure.compProd_eq_comp_prod,
      Measure.map_comp _ _ measurable_swap]
    have he : Kernel.const A ν ×ₖ Kernel.id = ((Kernel.id ×ₖ Kernel.const A ν).map Prod.swap) := by
      ext1 a
      rw [Kernel.map_apply _ measurable_swap, Kernel.prod_apply, Kernel.prod_apply]
      simp only [Kernel.const_apply, Measure.prod_swap]
    rw [he]
  rw [← h, Measure.comp_assoc, Kernel.parallelComp_comp_prod, Kernel.comp_id, Kernel.id_comp]

private theorem split_raw {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    ∃ μ : Measure (RowTreeRecord 1 T), ∃ ν : Measure (RowTreeRecord n T),
      SFinite μ ∧ SFinite ν ∧ (rawLaw R q T).map (splitRecord p T ∘ Prod.snd) = μ.prod ν := by
  let E := splitRecord p T
  let K := rowRootRecordKernel R q (rowScheduleKernel R q) T
  let Rest := restRow p R
  let F := (recordKernel Rest q T).comap
    (fun g : Couplings (n+1) => ((fun e : Edge n => g (liftEdge p e)), 0))
    ((Measurable.of_eval (fun e : Edge n => measurable_pi_apply (liftEdge p e))).prodMk measurable_const)
  let μ := rowRoot R
  let ν := treeContinuation (scalarRow p R) 0 q T 0
  have : SFinite μ := by unfold μ rowRoot; infer_instance
  have : IsSFiniteKernel K := by
    have : IsSFiniteKernel (recordKernel R q T) := recordKernel_sfinite R q T
    unfold K rowRootRecordKernel
    infer_instance
  have : IsSFiniteKernel F := by
    have : IsSFiniteKernel (recordKernel Rest q T) := recordKernel_sfinite Rest q T
    unfold F
    infer_instance
  have : SFinite ν := by
    have : IsSFiniteKernel (recordKernel (scalarRow p R) q T) := recordKernel_sfinite _ _ _
    unfold ν
    rw [← recordKernel_eq (scalarRow_admissible p hR)]
    infer_instance
  refine ⟨ν, F ∘ₘ μ, inferInstance, inferInstance, ?_⟩
  have hraw : rawLaw R q T = μ ⊗ₘ K := by
    rw [measure_compProd_eq_bind_record, rawLaw]
    congr 1
    funext g
    rw [show K g = treeContinuation R g q T 0 from recordKernel_eq hR q T g 0]
  have hK : K.map E = Kernel.const (Couplings (n+1)) ν ×ₖ F := by
    ext1 g
    rw [Kernel.map_apply _ E.measurable, Kernel.prod_apply, Kernel.const_apply]
    change (recordKernel R q T (g, 0)).map E = ν.prod (F g)
    rw [recordKernel_eq hR, split_continuation p hR h]
    change _ = ν.prod (F g)
    unfold F
    rw [Kernel.comap_apply, recordKernel_eq (restRow_admissible p hR)]
    rfl
  rw [hraw, ← Measure.map_map E.measurable measurable_snd]
  change ((μ ⊗ₘ K).snd).map E = _
  rw [Measure.snd_compProd, Measure.map_comp _ _ E.measurable, hK, constant_prod_comp]

private theorem split_record_spin {n d : ℕ} (p : Fin (n+1)) (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) (z : RowTreeRecord (n+1) T) :
    (spinAt (E := VectorBrownianSample 1) a (splitRecord p T z).1,
      spinAt (E := VectorBrownianSample n) a (splitRecord p T z).2) =
        splitSite p Bool (spinAt (E := VectorBrownianSample (n+1)) a z) := by
  induction T with
  | leaf => rfl
  | advance U ih => exact ih a z.2
  | fork U V ihU ihV =>
    rcases a with a | a
    · exact ihU a z.1
    · exact ihV a z.2

private theorem inactive_isolated (D : Trial) :
    Isolated (probeSite D 0) (twoProbeRow D (sourceFace 0 1)) := by
  have hz : (sourceFace 0 1) 0 = (0 : Level) := by
    change sourceParameter 0 = _
    exact projIcc_of_mem _ (by norm_num)
  intro e h
  have ht : e.1.1.val < e.1.2.val := e.2
  have hp : (probeSite D 0).val = D.N - 1 := Nat.add_zero _
  rcases h with h | h
  · have hl : e.1.1.val = D.N - 1 := (congrArg Fin.val h).trans hp
    have hr : ¬ e.1.2.val < D.N - 1 := by omega
    simp [twoProbeRow, hl, hr]
  · have hr : e.1.2.val = D.N - 1 := (congrArg Fin.val h).trans hp
    have hl : e.1.1.val < D.N - 1 := by omega
    simp [twoProbeRow, hl, hr, hz]

private theorem source_record_probability (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial)
    {k : ℕ} (G : OriginalTree k) {i j : Fin k} (hij : i ≠ j) (color : Fin 2) :
    IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceAxis (fun _ => 0) color 1)) G.level G.tree) := by
  let q := meetLevel G.level (G.labels i) (G.labels j)
  let pair : (Fin k → Configuration D.N) → Configuration D.N × Configuration D.N :=
    fun s => (s i, s j)
  let ro : SourceRecord D G → Fin k → Configuration D.N :=
    fun z a => sourcePhysicalSpin D color (draws D G z a)
  have hro : Measurable ro := Measurable.of_eval fun a =>
    (measurable_of_finite (sourcePhysicalSpin D color)).comp
      ((measurable_pi_apply a).comp (measurable_draws D G))
  have hpair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hrep : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hmaplaw := (endpoint D K trial hD k G (Nat.zero_lt_of_lt i.isLt) color).2.2 i j hij
  have : IsProbabilityMeasure ((sourcePhysicalSpinsLaw D G color).map pair) := by
    rw [show _ = (replicaLaw D q).map Prod.snd from hmaplaw]
    infer_instance
  have hPhysical : IsProbabilityMeasure (sourcePhysicalSpinsLaw D G color) :=
    Measure.isProbabilityMeasure_of_map hpair.aemeasurable
  let raw := rawLaw (twoProbeRow D (sourceAxis (fun _ => 0) color 1)) G.level G.tree
  have : IsProbabilityMeasure (raw.map ro) := hPhysical
  exact Measure.isProbabilityMeasure_of_map hro.aemeasurable

private def treeDraws {m k : ℕ} (G : OriginalTree k) (z : RowTreeRecord m G.tree) :
    Fin k → Configuration m := fun a => spinAt (E := VectorBrownianSample m) (G.labels a) z

private theorem measurable_treeDraws {m k : ℕ} (G : OriginalTree k) :
    Measurable (treeDraws (m := m) G) :=
  Measurable.of_eval fun a => measurable_observationLeafSpin G.tree (G.labels a)

set_option maxHeartbeats 800000 in
private theorem centered_mixed_face (endpoint : PhysicalSourceEndpointStatement)
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial) :
    CenteredAtMixedFace D := by
  intro k G i j hij q hc W
  let R := twoProbeRow D (sourceFace 0 1)
  let p := probeSite D 0
  let n := (D.N-1)+1
  let E := splitRecord p G.tree
  let read : SourceRecord D G → RowTreeRecord 1 G.tree × RowTreeRecord n G.tree := E ∘ Prod.snd
  let μ := rawLaw R G.level G.tree
  obtain ⟨ν, η, hν, hη, hmap⟩ :=
    split_raw p (endpoint_admissible contact slope hD) (inactive_isolated D) G.level G.tree
  let := hν
  let := hη
  have hread : Measurable read := E.measurable.comp measurable_snd
  have hmap' : μ.map read = ν.prod η := hmap
  let F (s : Fin k → Configuration 1) := W (fun a => s a 0)
  let P (s : Fin k → Configuration n) :=
    overlap (D.N-1) (fun a => s i a.castSucc) (fun a => s j a.castSucc) - extendedMean D q
  let f : RowTreeRecord 1 G.tree → ℝ := F ∘ treeDraws G
  let g : RowTreeRecord n G.tree → ℝ := P ∘ treeDraws G
  have hf : Measurable f := (measurable_of_finite F).comp (measurable_treeDraws G)
  have hg : Measurable g := (measurable_of_finite P).comp (measurable_treeDraws G)
  have hr (a : Fin (D.N-1)) :
      p.succAbove a.castSucc = (⟨a.val, by omega⟩ : Fin ((D.N-1)+2)) := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · change a.val < D.N - 1
      exact a.isLt
  have f_eq (z : SourceRecord D G) : f (read z).1 = W (fun a => draws D G z a p) := by
    simp only [f, F, Function.comp_apply]
    congr 1
    funext a
    have h := congrArg (fun t : Configuration 1 × Configuration n => t.1 0)
      (split_record_spin p G.tree (G.labels a) z.2)
    exact h
  have g_eq (z : SourceRecord D G) :
      g (read z).2 = sourceDefect D q (draws D G z i) (draws D G z j) := by
    have h (a : Fin k) (u : Fin (D.N-1)) :
        spinAt (E := VectorBrownianSample n) (G.labels a) (read z).2 u.castSucc =
          draws D G z a ⟨u.val, by omega⟩ := by
      have hu := congrArg (fun t : Configuration 1 × Configuration n => t.2 u.castSucc)
        (split_record_spin p G.tree (G.labels a) z.2)
      change _ = draws D G z a (p.succAbove u.castSucc) at hu
      change spinAt (E := VectorBrownianSample n) (G.labels a) (splitRecord p G.tree z.2).2 u.castSucc =
        draws D G z a ⟨u.val, by omega⟩
      simpa only [hr u] using hu
    simp only [g, P, Function.comp_apply, treeDraws, sourceDefect, sourceRestOverlap, h]
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have : IsProbabilityMeasure μ := by
    unfold μ R
    rw [face_mixed]
    exact source_record_probability endpoint hD G hij 1
  have : IsProbabilityMeasure (ν.prod η) := by
    rw [← hmap']
    infer_instance
  have nh : ν univ * η univ = 1 := by
    rw [← Measure.prod_prod, univ_prod_univ, measure_univ]
  have hν0 : ν univ ≠ 0 := fun h => by simp [h] at nh
  have hη0 : η univ ≠ 0 := fun h => by simp [h] at nh
  have hνtop : ν univ ≠ ∞ := by
    intro he
    rw [he, ENNReal.top_mul hη0] at nh
    exact ENNReal.top_ne_one nh
  have hνreal : ν.real univ ≠ 0 := by
    exact ne_of_gt (ENNReal.toReal_pos hν0 hνtop)
  have integral_read (J : RowTreeRecord 1 G.tree × RowTreeRecord n G.tree → ℝ)
      (hJ : Measurable J) :
      (∫ z, J z ∂ν.prod η) = ∫ z, J (read z) ∂μ := by
    rw [← hmap']
    exact integral_map hread.aemeasurable hJ.aestronglyMeasurable
  have zg : (∫ v, g v ∂η) = 0 := by
    have he : (∫ z : RowTreeRecord 1 G.tree × RowTreeRecord n G.tree, g z.2 ∂ν.prod η) = 0 := by
      rw [integral_read (fun z => g z.2) (hg.comp measurable_snd)]
      simp only [g_eq, μ, R, draws]
      have hz := endpoint_rest_defect_zero endpoint hD hk G hij hc
      unfold originalTestValue at hz
      exact hz
    rw [integral_fun_snd, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hνreal
  calc
    _ = ∫ z : SourceRecord D G, f (read z).1 * g (read z).2 ∂μ := by
      simp only [f_eq, g_eq]
      rfl
    _ = ∫ z : RowTreeRecord 1 G.tree × RowTreeRecord n G.tree, f z.1 * g z.2 ∂ν.prod η := by
      exact (integral_read (fun z => f z.1 * g z.2)
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd))).symm
    _ = 0 := by rw [integral_prod_mul (μ := ν) (ν := η) f g, zg, mul_zero]

public theorem main :
    SKUpper.PhysicalSourceEndpointStatement →
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement →
    SKUpper.CompensatedSourceRepeatedSourceJetStatement →
    SKUpper.OrdinaryContactStatement →
    SKUpper.PenalizedSlopeStatement →
    SKUpper.ActiveSinglePhysicalEndpointStatement := by
  intro endpoint appends jet contact slope D K trial hD p hp
  refine ⟨pure_endpoint endpoint hD p, ?_⟩
  obtain ⟨A, H, hA, hH, heq⟩ := mixed_as_jet appends jet hD p
  rw [heq]
  exact centered_jet hp (terminal_excluded contact slope hD) hH hA
    (centered_mixed_face endpoint contact slope hD)

end SKUpper.W.K_III_2_3_single_physical_63c65d40fea8
