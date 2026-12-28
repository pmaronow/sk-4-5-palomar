module
public import SKUpper.Statements.I.ObservedPastIdentification
public import SKUpper.Native.Interpolation
public import SKUpper.Statements.II.SpinMomentsBrackets
import QuantitativePaper.VectorDirectionalIsometry

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped Topology BigOperators ENNReal NNReal RealInnerProductSpace

namespace SKUpper.W.K_5_2_stochastic_b6c7aee40c99

set_option backward.isDefEq.respectTransparency false

private abbrev nullEvents {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    MeasurableSpace Ω := MeasurableSpace.generateFrom {s : Set Ω | P s = 0}

private theorem exists_ae_eq_raw {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    {m : MeasurableSpace Ω} {s : Set Ω} (hs : MeasurableSet[m ⊔ @nullEvents Ω m₀ P] s) :
    ∃ t, MeasurableSet[m] t ∧ s =ᶠ[ae (F := @Measure Ω m₀) P] t := by
  apply (show m ⊔ @nullEvents Ω m₀ P ≤ eventuallyMeasurableSpace m (ae (F := @Measure Ω m₀) P)
    from ?_) s hs
  refine sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le ?_)
  intro t ht
  exact ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr ht⟩

private theorem completion_preserving {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) m (fun x => x) P.completion P := by
  have hm : @Measurable (NullMeasurableSpace Ω P) Ω
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) m (fun x => x) :=
    fun _ hs => MeasurableSet.nullMeasurableSet (μ := P) hs
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  exact Measure.map_apply hm hs

private def completedFiltration {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    (G : Filtration Level m₀) :
    @Filtration (NullMeasurableSpace Ω P) Level _
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) where
  seq q := G q ⊔ @nullEvents Ω m₀ P
  mono' _ _ h := sup_le_sup_right (G.mono h) _
  le' q := sup_le (fun s hs => MeasurableSet.nullMeasurableSet (μ := P) (G.le q s hs))
    (MeasurableSpace.generateFrom_le fun _ hs => NullMeasurableSet.of_null (μ := P) hs)

private theorem rightCont_le_later {Ω : Type*} {m : MeasurableSpace Ω}
    (G : Filtration Level m) {a b : Level} (hab : a < b) : G.rightCont a ≤ G b := by
  rw [G.rightCont_eq_of_not_isMax (not_isMax_iff.mpr ⟨b, hab⟩)]
  exact iInf₂_le b hab

private theorem usualFiltration_eq (D : Trial)
    (hPast : ∀ q, observedPast D q = brownianPast D q) (q : Level) :
    (completedFiltration (physicalLaw D) (foundationSpinFiltration D.N)).rightCont q =
      augmentedPast (physicalLaw D) (observedPast D) q := by
  have he (r : Level) : completedFiltration (physicalLaw D) (foundationSpinFiltration D.N) r =
      observedPast D r ⊔ nullEvents (physicalLaw D) := by
    rw [hPast]
    rfl
  unfold augmentedPast
  split_ifs with hq
  · have hmax : IsMax q := hq ▸ isMax_top
    rw [Filtration.rightCont_eq_of_isMax _ hmax, he]
  · have htop : q < (1 : Level) := lt_of_le_of_ne q.property.2 hq
    rw [Filtration.rightCont_eq_of_not_isMax _ (not_isMax_iff.mpr ⟨1, htop⟩)]
    exact (iInf_subtype (f := fun r : {r : Level // q < r} =>
      completedFiltration (physicalLaw D) (foundationSpinFiltration D.N) r.val)).symm.trans
        (iInf_congr fun r => he r.val)

private theorem martingale_of_setIntegral_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Filtration Level (inferInstance : MeasurableSpace Ω)}
    {Y : Level → Ω → E} (hY : StronglyAdapted G Y) (hi : ∀ q, Integrable (Y q) P)
    (he : ∀ a b, a ≤ b → ∀ s, MeasurableSet[G a] s →
      (∫ z in s, Y a z ∂P) = ∫ z in s, Y b z ∂P) : Martingale Y G P := by
  refine ⟨hY, fun a b hab => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (G.le a) (hi b)
    (fun _ _ _ => (hi a).integrableOn) (fun s hs _ => he a b hab s hs)
    (hY a).aestronglyMeasurable).symm

private theorem martingale_usual {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Filtration Level (inferInstance : MeasurableSpace Ω)}
    {Y : Level → Ω → E} (hY : Martingale Y G P) (hc : ∀ z, Continuous (fun q => Y q z))
    {C : ℝ} (hC : ∀ q z, ‖Y q z‖ ≤ C) :
    Martingale (fun q (z : NullMeasurableSpace Ω P) => Y q z)
      (completedFiltration P G).rightCont P.completion := by
  let μ := P.completion
  have : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  let V := completedFiltration P G
  have hi (q : Level) : Integrable (fun (z : NullMeasurableSpace Ω P) => Y q z) μ :=
    (completion_preserving P).integrable_comp_of_integrable (hY.integrable q)
  have hset (a b : Level) (hab : a ≤ b) (s : Set Ω) (hs : MeasurableSet[V a] s) :
      (∫ z in s, Y a z ∂μ) = ∫ z in s, Y b z ∂μ := by
    have hs' : MeasurableSet[G a ⊔ nullEvents P] s := hs
    obtain ⟨t, ht, het⟩ := exists_ae_eq_raw P hs'
    rw [Measure.restrict_congr_set (show s =ᵐ[μ] t from het)]
    have hmap (q : Level) : (∫ z in t, Y q z ∂μ) = ∫ z in t, Y q z ∂P := by
      have ht' := G.le a t ht
      have hm := completion_preserving P
      have hsm := (hY.integrable q).aestronglyMeasurable
      rw [← hm.map_eq] at hsm
      change (∫ z in (fun x : NullMeasurableSpace Ω P => (x : Ω)) ⁻¹' t,
        Y q z ∂P.completion) = ∫ z in t, Y q z ∂P
      simpa only [hm.map_eq] using (setIntegral_map ht' hsm hm.measurable.aemeasurable).symm
    rw [hmap a, hmap b]
    exact hY.setIntegral_eq hab ht
  refine martingale_of_setIntegral_eq (G := V.rightCont) (fun q => ?_) hi ?_
  · have hle : G q ≤ V q := le_sup_left
    exact (hY.stronglyAdapted q).mono (hle.trans (V.le_rightCont q))
  intro a b hab s hs
  rcases lt_or_eq_of_le hab with hab | rfl
  · obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictAnti_tendsto' hab

    have hlim : Tendsto (fun n => ∫ z in s, Y (u n) z ∂μ) atTop
        (𝓝 (∫ z in s, Y a z ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (hi (u n)).integrableOn.aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall (hC (u n))) (.of_forall fun z => (hc z).continuousAt.tendsto.comp hulim)
    have he (n : ℕ) : (∫ z in s, Y (u n) z ∂μ) = ∫ z in s, Y b z ∂μ :=
      hset (u n) b (hu n).2.le s (rightCont_le_later V (hu n).1 s hs)
    simp_rw [he] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rfl

private theorem indep_iff_factorizes {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : @Measure Ω m₀} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀) :
    Indep m₁ m₂ P ↔ ∀ s t, MeasurableSet[m₁] s → MeasurableSet[m₂] t →
      P (s ∩ t) = P s * P t := by
  rw [indep_iff_forall_indepSet]
  exact ⟨fun h s t hs ht => (h s t hs ht).measure_inter_eq_mul,
    fun h s t hs ht => (indepSet_iff_measure_inter_eq_mul (h₁ s hs) (h₂ t ht) P).mpr
      (h s t hs ht)⟩

private theorem indep_iff_map_restrict {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → E}
    (hg : Measurable g) {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    Indep (MeasurableSpace.comap g inferInstance) m P ↔
      ∀ s, MeasurableSet[m] s →
        @Measure.map Ω E m₀ mE g (@Measure.restrict Ω m₀ P s) = P s • @Measure.map Ω E m₀ mE g P := by
  rw [indep_iff_factorizes hg.comap_le hm]
  have he (s : Set Ω) (t : Set E) (ht : MeasurableSet t) :
      (@Measure.map Ω E m₀ mE g (@Measure.restrict Ω m₀ P s)) t =
        P s • (@Measure.map Ω E m₀ mE g P) t ↔
        P (g ⁻¹' t ∩ s) = P (g ⁻¹' t) * P s := by
    rw [Measure.map_apply hg ht, Measure.restrict_apply (hg ht), Measure.map_apply hg ht,
      smul_eq_mul, mul_comm (P s)]
  constructor
  · intro h s hs
    ext t ht
    rw [Measure.smul_apply, he s t ht]
    exact h _ _ (MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, rfl⟩) hs
  · intro h s t hs ht
    obtain ⟨u, hu, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact (he t u hu).mp (by rw [h t ht, Measure.smul_apply])

private theorem indep_of_pointwise_limit {Ω E : Type*} [m₀ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] [MetricSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {g : ℕ → Ω → E} {f : Ω → E} (hg : ∀ n, @Measurable Ω E m₀ mE (g n))
    (hf : @Measurable Ω E m₀ mE f)
    (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    (hind : ∀ n, Indep (MeasurableSpace.comap (g n) inferInstance) m P) :
    Indep (MeasurableSpace.comap f inferInstance) m P := by
  apply (@indep_iff_map_restrict Ω E m₀ mE P _ f hf m hm).mpr
  intro s hs
  have : IsFiniteMeasure (P s • @Measure.map Ω E m₀ mE f P) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top P s) (measure_lt_top _ univ)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_smul_measure, integral_map hf.aemeasurable φ.continuous.measurable.aestronglyMeasurable,
    integral_map hf.aemeasurable φ.continuous.measurable.aestronglyMeasurable, smul_eq_mul]
  have he (n : ℕ) : (∫ z in s, φ (g n z) ∂P) = (P s).toReal * ∫ z, φ (g n z) ∂P := by
    have h := congrArg (fun ν : Measure E => ∫ x, φ x ∂ν)
      ((@indep_iff_map_restrict Ω E m₀ mE P _ (g n) (hg n) m hm).mp (hind n) s hs)
    simpa only [integral_smul_measure, smul_eq_mul,
      integral_map (hg n).aemeasurable φ.continuous.measurable.aestronglyMeasurable] using h
  have hconv (ν : @Measure Ω m₀) [IsFiniteMeasure ν] :
      Tendsto (fun n => ∫ z, φ (g n z) ∂ν) atTop (𝓝 (∫ z, φ (f z) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun n => (φ.continuous.measurable.comp (hg n)).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun z => φ.norm_coe_le_norm (g n z))
      (.of_forall fun z => φ.continuous.continuousAt.tendsto.comp (hlim z))
  have hr := hconv (@Measure.restrict Ω m₀ P s)
  simp_rw [he] at hr
  exact tendsto_nhds_unique hr ((hconv P).const_mul (P s).toReal)

private abbrev CompletedSample (D : Trial) := NullMeasurableSpace (Sample D) (physicalLaw D)

private abbrev disorderTilt (D : Trial) : Measure (VectorDisorderBrownianSample D.N) :=
  vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s

private theorem fst_preserving (D : Trial) :
    MeasurePreserving (Prod.fst : Sample D → VectorDisorderBrownianSample D.N)
      (physicalLaw D) (disorderTilt D) :=
  ⟨measurable_fst, vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s (oldTimeBound D)⟩

private theorem completed_fst_preserving (D : Trial) :
    MeasurePreserving (fun z : CompletedSample D => z.1) (physicalLaw D).completion
      (disorderTilt D) :=
  (fst_preserving D).comp (completion_preserving (physicalLaw D))

private theorem physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem completed_probability (D : Trial) :
    IsProbabilityMeasure (physicalLaw D).completion :=
  ⟨(physicalLaw_probability D).measure_univ⟩

private abbrev completedPast (D : Trial) :=
  completedFiltration (physicalLaw D) (foundationSpinFiltration D.N)

private def innovation (D : Trial) (q : Level) (z : CompletedSample D) : Field D.N :=
  disorderVectorBrownian (q : ℝ).toNNReal z.1

private theorem innovation_adapted (D : Trial) : StronglyAdapted (completedPast D) (innovation D) := by
  intro q
  apply StronglyMeasurable.mono _ (show brownianPast D q ≤ completedPast D q from le_sup_left)
  exact ((stronglyAdapted_disorderVectorBrownian D.N (q : ℝ).toNNReal).measurable.comp
    (comap_measurable Prod.fst)).stronglyMeasurable

private theorem innovation_continuous (D : Trial) (z : CompletedSample D) :
    Continuous (fun q => innovation D q z) :=
  (continuous_disorderVectorBrownian z.1).comp (continuous_real_toNNReal.comp continuous_subtype_val)

private theorem innovation_indep_completed (D : Trial) (a b : Level) (hab : a ≤ b) :
    Indep (MeasurableSpace.comap (fun z => innovation D b z - innovation D a z) inferInstance)
      (completedPast D a) (physicalLaw D).completion := by
  let μ := (physicalLaw D).completion
  have := completed_probability D
  let I := disorderVectorBrownianIncrement (n := D.N) (a : ℝ).toNNReal (b : ℝ).toNNReal
  have hI : Measurable I := measurable_disorderVectorBrownianIncrement _ _
  have hfst := completed_fst_preserving D
  apply (indep_iff_factorizes (hI.comp hfst.measurable).comap_le ((completedPast D).le a)).mpr
  intro S T hS hT
  obtain ⟨s, hs, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have hT' : MeasurableSet[brownianPast D a ⊔ nullEvents (physicalLaw D)] T := hT
  obtain ⟨U, hU, he⟩ := exists_ae_eq_raw (physicalLaw D) hT'
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  have hmap (A : Set (VectorDisorderBrownianSample D.N)) (hA : MeasurableSet A) :
      μ (Prod.fst ⁻¹' A) = disorderTilt D A := by
    rw [← hfst.map_eq, Measure.map_apply hfst.measurable hA]
  have htm := (vectorBrownianFiltration D.N).le _ t ht
  have hr : μ ((I ∘ Prod.fst) ⁻¹' s ∩ T) =
      μ (Prod.fst ⁻¹' (I ⁻¹' s ∩ t)) :=
    measure_congr (EventuallyEqSet.inter .rfl (show T =ᵐ[μ] (Prod.fst ⁻¹' t) from he))
  change μ ((I ∘ Prod.fst) ⁻¹' s ∩ T) = μ (Prod.fst ⁻¹' (I ⁻¹' s)) * μ T
  rw [hr, measure_congr (show T =ᵐ[μ] (Prod.fst ⁻¹' t) from he), hmap _ ((hI hs).inter htm),
    hmap _ (hI hs), hmap _ htm]
  exact ((indep_disorderVectorBrownianIncrement_filtration_tilted D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) _ _ (Real.toNNReal_mono hab)).indepSet_of_measurableSet
      (MeasurableSpace.measurableSet_comap.mpr ⟨s, hs, rfl⟩) ht).measure_inter_eq_mul

private theorem innovation_indep_usual (D : Trial) (a b : Level) (hab : a ≤ b) :
    Indep (MeasurableSpace.comap (fun z => innovation D b z - innovation D a z) inferInstance)
      ((completedPast D).rightCont a) (physicalLaw D).completion := by
  have := completed_probability D
  rcases lt_or_eq_of_le hab with hab | rfl
  · obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictAnti_tendsto' hab
    have hm (r : Level) : Measurable (innovation D r) :=
      ((innovation_adapted D r).mono ((completedPast D).le r)).measurable
    apply indep_of_pointwise_limit ((completedPast D).rightCont.le a)
      (g := fun n z => innovation D b z - innovation D (u n) z)
      (fun n => (hm b).sub (hm (u n))) ((hm b).sub (hm a))
    · intro z
      exact tendsto_const_nhds.sub ((innovation_continuous D z).continuousAt.tendsto.comp hulim)
    · intro n
      exact indep_of_indep_of_le_right (innovation_indep_completed D (u n) b (hu n).2.le)
        (rightCont_le_later _ (hu n).1)
  · simp only [sub_self, MeasurableSpace.comap_const]
    exact indep_bot_left _

private theorem compensated_square {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Filtration Level (inferInstance : MeasurableSpace Ω)}
    {Y A : Level → Ω → ℝ} (hY : Martingale Y G P) (hY₂ : ∀ q, MemLp (Y q) 2 P)
    (hA : StronglyAdapted G A) (hAi : ∀ q, Integrable (A q) P)
    (hinc : ∀ a b, a ≤ b → ∀ s, MeasurableSet[G a] s →
      (∫ z in s, (Y b z - Y a z)^2 ∂P) = ∫ z in s, (A b z - A a z) ∂P) :
    Martingale (fun q z => (Y q z)^2 - A q z) G P := by
  have hsq (q : Level) : Integrable (fun z => (Y q z)^2) P := (hY₂ q).integrable_sq
  refine martingale_of_setIntegral_eq
    (fun q => ((hY.stronglyAdapted q).measurable.pow_const 2).stronglyMeasurable.sub (hA q))
    (fun q => (hsq q).sub (hAi q)) ?_
  intro a b hab s hs
  let Z := Y b - Y a
  have hZi : Integrable Z P := (hY.integrable b).sub (hY.integrable a)
  have hZ₂ : MemLp Z 2 P := (hY₂ b).sub (hY₂ a)
  have hmul : Integrable (Y a * Z) P := (hY₂ a).integrable_mul hZ₂
  have hcond : P[Z | G a] =ᵐ[P] 0 := by
    refine (condExp_sub (hY.integrable b) (hY.integrable a) _).trans ?_
    simpa only [sub_self] using (hY.condExp_ae_eq hab).sub (hY.condExp_ae_eq (le_refl a))
  have hcross : ∫ z in s, Y a z * Z z ∂P = 0 := by
    change (∫ z in s, (Y a * Z) z ∂P) = 0
    rw [← setIntegral_condExp (G.le a) hmul hs]
    have hce := condExp_mul_of_stronglyMeasurable_left (hY.stronglyAdapted a) hmul hZi
    have hz : P[Y a * Z | G a] =ᵐ[P] (fun _ => 0) := by
      filter_upwards [hce, hcond] with z hz hc
      simpa only [Pi.mul_apply, hc, Pi.zero_apply, mul_zero] using hz
    rw [integral_congr_ae (ae_restrict_of_ae hz), integral_zero]
  have hexpand : (fun z => (Y b z)^2) = fun z => ((Y a z)^2 + (Z z)^2) + 2 * (Y a z * Z z) := by
    funext z
    simp only [Z, Pi.sub_apply]
    ring
  have hsum : (∫ z in s, (Y b z)^2 ∂P) =
      (∫ z in s, (Y a z)^2 ∂P) + ∫ z in s, (Z z)^2 ∂P := by
    nth_rw 1 [hexpand]
    have hsumInt : Integrable (fun z => (Y a z)^2 + (Z z)^2) P :=
      (hsq a).add hZ₂.integrable_sq
    have hmulInt : Integrable (fun z => 2 * (Y a z * Z z)) P := hmul.const_mul 2
    rw [integral_add hsumInt.integrableOn hmulInt.integrableOn,
      integral_add (hsq a).integrableOn hZ₂.integrable_sq.integrableOn, integral_const_mul,
      hcross, mul_zero, add_zero]
  rw [integral_sub (hsq a).integrableOn (hAi a).integrableOn,
    integral_sub (hsq b).integrableOn (hAi b).integrableOn, hsum]
  have he := hinc a b hab s hs
  rw [integral_sub (hAi b).integrableOn (hAi a).integrableOn] at he
  change (∫ z in s, (Z z)^2 ∂P) = _ at he
  rw [he]
  ring

private theorem intervalIntegral_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f)) {a b : ℝ} (hab : a ≤ b) :
    StronglyMeasurable (fun z => ∫ r in a..b, f r z) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact hf.stronglyMeasurable.integral_prod_left

private abbrev pathHessian (D : Trial) :=
  vectorMeasureHessianProcess (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)

private def directionalDensity (D : Trial) (v : Field D.N) (q : Level)
    (z : VectorDisorderBrownianSample D.N) : ℝ :=
  fieldSpeed D.β D.ρ * ‖pathHessian D q z v‖^2

private def directionalIntegral (D : Trial) (v : Field D.N) (q : Level)
    (z : VectorDisorderBrownianSample D.N) : ℝ :=
  ∫ r in (0 : ℝ)..(q : ℝ), directionalDensity D v (projIcc 0 1 zero_le_one r) z

private theorem directionalDensity_continuous (D : Trial) (v : Field D.N)
    (z : VectorDisorderBrownianSample D.N) : Continuous (fun q => directionalDensity D v q z) :=
  (((continuous_vectorMeasureHessianProcess_path D.profile.val D.β (oldTime D)
    (oldTimeBound D) z).clm_apply continuous_const).norm.pow 2).const_mul _

private theorem directionalDensity_adapted (D : Trial) (v : Field D.N) (q : Level) :
    Measurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] (directionalDensity D v q) := by
  have h : Continuous (fun H : Field D.N →L[ℝ] Field D.N => fieldSpeed D.β D.ρ * ‖H v‖^2) :=
    ((continuous_id.clm_apply continuous_const).norm.pow 2).const_mul _
  exact h.measurable.comp (adapted_vectorMeasureHessianProcess D.profile.val D.β (oldTime D)
    (oldTimeBound D) q)

private theorem directionalIntegral_adapted (D : Trial) (v : Field D.N) (q : Level) :
    StronglyMeasurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal]
      (directionalIntegral D v q) := by
  let f : ℝ → VectorDisorderBrownianSample D.N → ℝ :=
    fun r => directionalDensity D v (min (projIcc 0 1 zero_le_one r) q)
  have hf : Measurable[(inferInstance : MeasurableSpace ℝ).prod
      (vectorBrownianFiltration D.N (q : ℝ).toNNReal), inferInstance] (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun z => (directionalDensity_continuous D v z).comp (continuous_projIcc.min continuous_const))
      (fun r => (directionalDensity_adapted D v _).mono
        ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono
          (show min (projIcc 0 1 zero_le_one r) q ≤ q from min_le_right _ _))) le_rfl)
  have he : directionalIntegral D v q = fun z => ∫ r in (0 : ℝ)..(q : ℝ), f r z := by
    funext z
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le q.property.1] at hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans q.property.2⟩
    have hp : projIcc 0 1 zero_le_one r ≤ q := by
      rw [projIcc_of_mem zero_le_one hr']
      exact hr.2
    simp only [f, min_eq_left hp]
  rw [he]
  exact @intervalIntegral_stronglyMeasurable _ (vectorBrownianFiltration D.N (q : ℝ).toNNReal)
    f hf 0 q q.property.1

private theorem fieldSpeed_native (D : Trial) :
    (1 - oldTime D) * D.β^2 = fieldSpeed D.β D.ρ := by
  unfold oldTime fieldSpeed
  ring

private def densityBound (D : Trial) (v : Field D.N) :=
  fieldSpeed D.β D.ρ * ((D.N : ℝ) * ‖v‖)^2

private theorem directionalDensity_bound (D : Trial) (v : Field D.N) (q : Level)
    (z : VectorDisorderBrownianSample D.N) : ‖directionalDensity D v q z‖ ≤ densityBound D v := by
  have hc : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hH := norm_vectorMeasureHessianProcess_le D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have h := (pathHessian D q z).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right hH (norm_nonneg v))
  rw [directionalDensity, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hc

private theorem directionalIntegral_bound (D : Trial) (v : Field D.N) (q : Level)
    (z : VectorDisorderBrownianSample D.N) : ‖directionalIntegral D v q z‖ ≤ densityBound D v := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (q : ℝ)) (fun r _ => directionalDensity_bound D v
      (projIcc 0 1 zero_le_one r) z)
  rw [sub_zero, abs_of_nonneg q.property.1] at h
  have hC : 0 ≤ densityBound D v :=
    mul_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (sq_nonneg _)
  exact h.trans (mul_le_of_le_one_right hC q.property.2)

private theorem directionalIntegral_continuous (D : Trial) (v : Field D.N)
    (z : VectorDisorderBrownianSample D.N) : Continuous (fun q => directionalIntegral D v q z) :=
  (intervalIntegral.continuous_primitive
    ((directionalDensity_continuous D v z).comp continuous_projIcc).intervalIntegrable 0).comp
      continuous_subtype_val

set_option maxHeartbeats 1200000 in
private theorem directional_increment_on (D : Trial) (ht : oldTime D < 1) (v : Field D.N)
    (a b : Level) (hab : a ≤ b) (s : Set (VectorDisorderBrownianSample D.N))
    (hs : MeasurableSet[vectorBrownianFiltration D.N (a : ℝ).toNNReal] s) :
    (∫ z in s, (⟪v, spinMean D b z⟫ - ⟪v, spinMean D a z⟫)^2 ∂disorderTilt D) =
      ∫ z in s, directionalIntegral D v b z - directionalIntegral D v a z ∂disorderTilt D := by
  classical
  have := vectorMeasureDisorderTilt_probability (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)
  have hs' := (vectorBrownianFiltration D.N).le _ s hs

  let w := s.indicator (fun _ => v)
  have hw : Measurable[vectorBrownianFiltration D.N (a : ℝ).toNNReal] w :=
    measurable_const.indicator hs
  have he := vectorMean_direction_increment_isometry D.positiveSize D.profile.val D.β (oldTime D)
    D.s D.positiveBeta.ne' ht a b hab w hw ‖v‖₊ (fun z => by
      by_cases hz : z ∈ s <;> simp [w, hz])
  have hl : (∫ z, ⟪w z, spinMean D b z - spinMean D a z⟫^2 ∂disorderTilt D) =
      ∫ z in s, (⟪v, spinMean D b z⟫ - ⟪v, spinMean D a z⟫)^2 ∂disorderTilt D := by
    rw [← integral_indicator hs']
    apply integral_congr_ae
    exact .of_forall fun z => by
      by_cases hz : z ∈ s <;> simp [w, hz, inner_sub_right]
  have hr (q : Level) : fieldSpeed D.β D.ρ *
      vectorDirectionEnergy D.profile.val D.β (oldTime D) D.s (oldTimeBound D) w q =
      ∫ z in s, directionalDensity D v q z ∂disorderTilt D := by
    rw [vectorDirectionEnergy, ← integral_const_mul, ← integral_indicator hs']
    apply integral_congr_ae
    exact .of_forall fun z => by
      by_cases hz : z ∈ s <;> simp [w, hz, directionalDensity]
  let f : ℝ → VectorDisorderBrownianSample D.N → ℝ :=
    fun r => directionalDensity D v (projIcc 0 1 zero_le_one r)
  have henergy : fieldSpeed D.β D.ρ * (∫ r in (a : ℝ)..(b : ℝ),
      vectorDirectionEnergy D.profile.val D.β (oldTime D) D.s (oldTimeBound D) w
        (projIcc 0 1 zero_le_one r)) = ∫ r in (a : ℝ)..(b : ℝ), ∫ z in s, f r z ∂disorderTilt D := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => hr (projIcc 0 1 zero_le_one r)
  have hj : Measurable (Function.uncurry f) := measurable_uncurry_of_continuous_of_measurable
    (fun z => (directionalDensity_continuous D v z).comp continuous_projIcc)
    (fun r => (directionalDensity_adapted D v _).mono ((vectorBrownianFiltration D.N).le _) le_rfl)
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc (a : ℝ) (b : ℝ))).prod ((disorderTilt D).restrict s)) := by
    rw [uIoc_of_le (show (a : ℝ) ≤ (b : ℝ) from hab)]
    exact (integrable_const (densityBound D v)).mono' hj.aestronglyMeasurable
      (.of_forall fun x => directionalDensity_bound D v _ x.2)
  have he' := hl.symm.trans he
  rw [fieldSpeed_native D] at he'
  refine he'.trans (henergy.trans ((intervalIntegral_integral_swap hi).trans ?_))
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  have hf (x y : ℝ) : IntervalIntegrable (fun r => f r z) volume x y :=
    ((directionalDensity_continuous D v z).comp continuous_projIcc).intervalIntegrable x y
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a b))

private theorem spinMean_bound (D : Trial) (q : Level) (z : VectorDisorderBrownianSample D.N) :
    ‖spinMean D q z‖ ≤ Real.sqrt D.N :=
  norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1 _

private def directionalSquare (D : Trial) (v : Field D.N) (q : Level) (z : Sample D) : ℝ :=
  ⟪v, spinMean D q z.1⟫^2 - directionalIntegral D v q z.1

private theorem directionalSquare_martingale (D : Trial) (ht : oldTime D < 1)
    (hX : Martingale (fun q (z : Sample D) => spinMean D q z.1) (foundationSpinFiltration D.N)
      (physicalLaw D)) (hc : ∀ z : Sample D, Continuous (fun q => spinMean D q z.1))
    (v : Field D.N) :
    Martingale (fun q (z : CompletedSample D) => directionalSquare D v q z)
      (completedPast D).rightCont (physicalLaw D).completion := by
  have := physicalLaw_probability D
  let G := foundationSpinFiltration D.N
  let P := physicalLaw D
  let T := (InnerProductSpace.toDual ℝ (Field D.N)) v
  let Y := fun q (z : Sample D) => ⟪v, spinMean D q z.1⟫
  let A := fun q (z : Sample D) => directionalIntegral D v q z.1
  have hY : Martingale Y G P := by
    refine ⟨fun q => T.continuous.comp_stronglyMeasurable (hX.stronglyAdapted q), ?_⟩
    intro a b hab
    exact (T.comp_condExp_comm (m := G a) (hX.integrable b)).symm.trans
      ((hX.condExp_ae_eq hab).fun_comp T)
  have hBound (q : Level) (z : Sample D) : ‖Y q z‖ ≤ ‖v‖ * Real.sqrt D.N :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (spinMean_bound D q z.1) (norm_nonneg _))
  have hY₂ (q : Level) : MemLp (Y q) 2 P :=
    MemLp.of_bound ((hY.stronglyAdapted q).mono (G.le q)).aestronglyMeasurable _ (.of_forall (hBound q))
  have hA (q : Level) : StronglyMeasurable[G q] (A q) :=
    (directionalIntegral_adapted D v q).comp_measurable (comap_measurable Prod.fst)
  have hAi (q : Level) : Integrable (A q) P :=
    (integrable_const (densityBound D v)).mono' ((hA q).mono (G.le q)).aestronglyMeasurable
      (.of_forall fun z => directionalIntegral_bound D v q z.1)
  have hm := compensated_square hY hY₂ hA hAi
  refine martingale_usual (hm ?_) (fun z => ((T.continuous.comp (hc z)).pow 2).sub
    (directionalIntegral_continuous D v z.1)) (C := (‖v‖ * Real.sqrt D.N)^2 + densityBound D v) ?_
  · intro a b hab s hs
    have hraw : MeasurableSet[brownianPast D a] s := hs
    obtain ⟨t, ht', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hraw
    have ht'' := (vectorBrownianFiltration D.N).le _ t ht'
    have hm := fst_preserving D
    have hpull (f : VectorDisorderBrownianSample D.N → ℝ) (hf : Measurable f) :
        (∫ z in Prod.fst ⁻¹' t, f z.1 ∂P) = ∫ z in t, f z ∂disorderTilt D := by
      simpa only [hm.map_eq] using (setIntegral_map (μ := physicalLaw D) ht''
        hf.aestronglyMeasurable hm.measurable.aemeasurable).symm
    have hmean (q : Level) : Measurable (fun z => ⟪v, spinMean D q z⟫) :=
      T.continuous.measurable.comp ((adapted_vectorMeasureSpinMean D.profile.val D.β (oldTime D)
        (oldTimeBound D) q).mono ((vectorBrownianFiltration D.N).le _) le_rfl)
    have hprim (q : Level) : Measurable (directionalIntegral D v q) :=
      ((directionalIntegral_adapted D v q).mono ((vectorBrownianFiltration D.N).le _)).measurable
    have hleft := hpull (fun z => (⟪v, spinMean D b z⟫ - ⟪v, spinMean D a z⟫)^2)
      (((hmean b).sub (hmean a)).pow_const 2)
    have hright := hpull (fun z => directionalIntegral D v b z - directionalIntegral D v a z)
      ((hprim b).sub (hprim a))
    dsimp only [Y, A]
    exact hleft.trans ((directional_increment_on D ht v a b hab t ht').trans hright.symm)
  · intro q z
    exact (norm_sub_le _ _).trans (add_le_add (by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBound q z) 2)
      (directionalIntegral_bound D v q z.1))

private theorem density_polarization (D : Trial) (i j : Fin D.N) (q : Level)
    (z : VectorDisorderBrownianSample D.N) :
    directionalDensity D (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) q z -
      directionalDensity D (EuclideanSpace.single i 1) q z -
      directionalDensity D (EuclideanSpace.single j 1) q z =
      2 * fieldSpeed D.β D.ρ * (spinHessian D q z * spinHessian D q z) i j := by
  classical
  have h : ⟪pathHessian D q z (EuclideanSpace.single i 1),
      pathHessian D q z (EuclideanSpace.single j 1)⟫ =
      (spinHessian D q z * spinHessian D q z) i j := by
    rw [PiLp.inner_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    change spinHessian D q z k j * spinHessian D q z k i =
      spinHessian D q z i k * spinHessian D q z k j
    rw [show spinHessian D q z k i = spinHessian D q z i k from
      vectorMeasureHessianMatrix_symmetric D.profile.val D.β (oldTime D) (oldTimeBound D) q z k i]
    exact mul_comm _ _
  simp only [directionalDensity, map_add, norm_add_sq_real, h]
  ring

private theorem bracket_martingale (D : Trial) (ht : oldTime D < 1)
    (hX : Martingale (fun q (z : Sample D) => spinMean D q z.1) (foundationSpinFiltration D.N)
      (physicalLaw D)) (hc : ∀ z : Sample D, Continuous (fun q => spinMean D q z.1))
    (i j : Fin D.N) :
    Martingale (fun q (z : CompletedSample D) =>
      spinMean D q z.1 i * spinMean D q z.1 j / (D.N : ℝ) -
        ∫ r in (0 : ℝ)..(q : ℝ), fieldSpeed D.β D.ρ / (D.N : ℝ) *
          (let H := spinHessian D (projIcc 0 1 zero_le_one r) z.1; (H * H) i j))
      (completedPast D).rightCont (physicalLaw D).completion := by
  classical
  let u : Field D.N := EuclideanSpace.single i 1
  let v : Field D.N := EuclideanSpace.single j 1
  have hm := directionalSquare_martingale D ht hX hc
  have h := (((hm (u + v)).sub (hm u)).sub (hm v)).smul (2 * (D.N : ℝ))⁻¹
  convert h using 1
  funext q z
  let p : VectorDisorderBrownianSample D.N := z.1
  let f := fun r : ℝ => fieldSpeed D.β D.ρ / (D.N : ℝ) *
    (let H := spinHessian D (projIcc 0 1 zero_le_one r) p; (H * H) i j)
  let J := fun w : Field D.N => directionalIntegral D w q p
  have hN : (D.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.positiveSize.ne'
  have hint (w : Field D.N) : IntervalIntegrable
      (fun r => directionalDensity D w (projIcc 0 1 zero_le_one r) p) volume 0 q :=
    ((directionalDensity_continuous D w p).comp continuous_projIcc).intervalIntegrable 0 q
  have he : J (u + v) - J u - J v = (2 * (D.N : ℝ)) * ∫ r in (0 : ℝ)..(q : ℝ), f r := by
    dsimp only [J, directionalIntegral]
    rw [← intervalIntegral.integral_sub (hint (u + v)) (hint u),
      ← intervalIntegral.integral_sub ((hint (u + v)).sub (hint u)) (hint v),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [u, v, density_polarization, f]
    field_simp [hN]
  change spinMean D q p i * spinMean D q p j / (D.N : ℝ) -
      (∫ r in (0 : ℝ)..(q : ℝ), f r) =
      (2 * (D.N : ℝ))⁻¹ * ((⟪u + v, spinMean D q p⟫^2 - J (u + v)) -
        (⟪u, spinMean D q p⟫^2 - J u) - (⟪v, spinMean D q p⟫^2 - J v))
  rw [inner_add_left]
  simp only [u, v, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hJ : J (u + v) = J u + J v + (2 * (D.N : ℝ)) * ∫ r in (0 : ℝ)..(q : ℝ), f r := by
    linarith only [he]
  rw [hJ]
  field_simp [hN]
  ring

private theorem leftSum_completed (D : Trial) (ht : oldTime D < 1)
    (h : FoundationMartingaleContactTarget D.N D.profile.val D.β D.s (oldTime D) ht)
    (a b : Level) (hab : a ≤ b) :
    TendstoInMeasure (physicalLaw D).completion
      (fun n (z : CompletedSample D) => vectorMeanLeftSum D.profile.val D.β (oldTime D)
        (oldTimeBound D) a b hab n z.1) atTop (fun z => spinMean D b z.1 - spinMean D a z.1) := by
  let S := vectorMeanLeftSum (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) a b hab
  let U := fun z => spinMean D b z - spinMean D a z
  have hs (n : ℕ) : AEMeasurable (S n) (disorderTilt D) :=
    (memLp_vectorMeanLeftSum D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      a b hab n).aestronglyMeasurable.aemeasurable
  have hu : AEMeasurable U (disorderTilt D) :=
    ((memLp_vectorMeasureSpinMean D.profile.val D.β (oldTime D) D.s (oldTimeBound D) b).sub
      (memLp_vectorMeasureSpinMean D.profile.val D.β (oldTime D) D.s (oldTimeBound D) a)
      ).aestronglyMeasurable.aemeasurable
  intro ε hε
  have he (n : ℕ) : (physicalLaw D).completion
      {z : CompletedSample D | ε ≤ edist (S n z.1) (U z.1)} =
        disorderTilt D {z | ε ≤ edist (S n z) (U z)} :=
    (completed_fst_preserving D).measure_preimage
      ((measurable_edist.comp_aemeasurable ((hs n).prodMk hu)).nullMeasurableSet_preimage
        measurableSet_Ici)
  change Tendsto (fun n => (physicalLaw D).completion
    {z : CompletedSample D | ε ≤ edist (S n z.1) (U z.1)}) atTop (𝓝 0)
  simp_rw [he]
  exact h.stochastic_probability a b hab ε hε

public theorem main : ObservedPastIdentificationStatement → ContactNativeStatement →
    SpinMomentsBracketsMatrixOrderStatement → SpinMomentsBracketsConditionalMomentsStatement →
    SpinMomentsBracketsStochasticStatement := by
  intro _hObserved hContact hMatrix hMom D hN hρ
  have ht : oldTime D ∈ Ico (0 : ℝ) 1 := by
    unfold oldTime
    exact ⟨sub_nonneg.mpr D.timeRange.2, by linarith⟩
  have hNative := hContact D.positiveSize D.β D.positiveBeta D.s D.floorRange (oldTime D) ht
    D.profile.val D.profile.property
  have hraw : Martingale (fun q (z : Sample D) => spinMean D q z.1)
      (foundationSpinFiltration D.N) (physicalLaw D) := hNative.martingale
  have hc := (hMatrix D hN hρ).1
  have := physicalLaw_probability D
  refine ⟨(completedPast D).rightCont, usualFiltration_eq D (hMom D hN hρ).1, ?_, ?_, ?_,
    martingale_usual hraw hc (fun q z => spinMean_bound D q z.1),
    leftSum_completed D ht.2 hNative, bracket_martingale D ht.2 hraw hc⟩
  · intro z
    refine ⟨?_, innovation_continuous D z⟩
    have hzero : ((0 : Level) : ℝ) = 0 := rfl
    change disorderVectorBrownian ((0 : Level) : ℝ).toNNReal z.1 = 0
    rw [hzero, Real.toNNReal_zero]
    exact vectorBrownian_zero z.1.2
  · intro q
    exact (innovation_adapted D q).mono ((completedPast D).le_rightCont q)
  · intro a b hab
    refine ⟨?_, innovation_indep_usual D a b hab⟩
    exact (hasLaw_disorderVectorBrownianIncrement_tilted D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) _ _ (Real.toNNReal_mono hab)).comp (completed_fst_preserving D).hasLaw

end SKUpper.W.K_5_2_stochastic_b6c7aee40c99
