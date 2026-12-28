module
public import SKUpper.Statements.II.RestartStrictFuturePairingsV3
public import SKUpper.Assemblies.II.RestartStrictFutureScoreV2
public import SKUpper.Statements.II.RestartInnovation

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped ENNReal NNReal
namespace SKUpper

private theorem isPiSystem_predictableLevel {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) :
    IsPiSystem ({s : Set (Level × Ω) | ∃ A, MeasurableSet[F ⊥] A ∧ s = {⊥} ×ˢ A} ∪
      {s | ∃ t A, MeasurableSet[F t] A ∧ s = Ioi t ×ˢ A}) := by
  rintro S (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩) T (⟨B, hB, rfl⟩ | ⟨t, B, hB, rfl⟩) hST
  · refine Or.inl ⟨A ∩ B, hA.inter hB, ?_⟩
    rw [prod_inter_prod, inter_self]
  · obtain ⟨z, hz⟩ := hST
    have h0 : z.1 = ⊥ := Set.mem_singleton_iff.mp hz.1.1
    have ht : t < z.1 := hz.2.1
    rw [h0] at ht
    exact False.elim (not_lt_bot ht)
  · obtain ⟨z, hz⟩ := hST
    have h0 : z.1 = ⊥ := Set.mem_singleton_iff.mp hz.2.1
    have hs : s < z.1 := hz.1.1
    rw [h0] at hs
    exact False.elim (not_lt_bot hs)
  · refine Or.inr ⟨s ⊔ t, A ∩ B, ?_, ?_⟩
    · exact (F.mono le_sup_left _ hA).inter (F.mono le_sup_right _ hB)
    · rw [prod_inter_prod, Ioi_inter_Ioi]

private theorem predictableLevel_zero_of_tail_pairings {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) (ν : Measure Level) [IsFiniteMeasure ν]
    (Q : Measure Ω) [IsFiniteMeasure Q] (hν : ν ({⊥} : Set Level) = 0)
    (g : Level → Ω → ℝ) (hgp : IsStronglyPredictable F g)
    (hgi : Integrable (Function.uncurry g) (ν.prod Q))
    (hpair : ∀ t A, MeasurableSet[F t] A →
      (∫ z in Ioi t ×ˢ A, Function.uncurry g z ∂(ν.prod Q)) = 0) :
    Function.uncurry g =ᵐ[ν.prod Q] 0 := by
  let P := ν.prod Q
  let G : Set (Set (Level × Ω)) :=
    {s | ∃ A, MeasurableSet[F ⊥] A ∧ s = {⊥} ×ˢ A} ∪
    {s | ∃ t A, MeasurableSet[F t] A ∧ s = Ioi t ×ˢ A}
  have hGen : F.predictable = MeasurableSpace.generateFrom G := rfl
  have hSub : F.predictable ≤ (inferInstance : MeasurableSpace (Level × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun S hS => (measurableSet_singleton _).prod (F.le ⊥ _ hS))
      (fun s S hS => measurableSet_Ioi.prod (F.le s _ hS))
  have hbot (A : Set Ω) :
      (∫ z in {⊥} ×ˢ A, Function.uncurry g z ∂P) = 0 := by
    apply setIntegral_measure_zero
    change (ν.prod Q) (({⊥} : Set Level) ×ˢ A) = 0
    rw [Measure.prod_prod, hν, zero_mul]
  have htotal : ∫ z, Function.uncurry g z ∂P = 0 := by
    have hn : P (({⊥} : Set Level) ×ˢ (Set.univ : Set Ω)) = 0 := by
      change (ν.prod Q) (({⊥} : Set Level) ×ˢ (Set.univ : Set Ω)) = 0
      rw [Measure.prod_prod, hν, zero_mul]
    have hset : (Set.univ : Set (Level × Ω)) =ᵐ[P] (Ioi (⊥ : Level) ×ˢ Set.univ) := by
      filter_upwards [compl_mem_ae_iff.mpr hn] with z hz
      have hne : z.1 ≠ (⊥ : Level) := by simpa using hz
      simp [bot_lt_iff_ne_bot.mpr hne]
    rw [← setIntegral_univ, setIntegral_congr_set hset]
    exact hpair ⊥ Set.univ MeasurableSet.univ
  have hall : ∀ S, MeasurableSet[F.predictable] S →
      (∫ z in S, Function.uncurry g z ∂P) = 0 := by
    intro S hS
    refine MeasurableSpace.induction_on_inter
      (C := fun T _ => (∫ z in T, Function.uncurry g z ∂P) = 0)
      hGen (isPiSystem_predictableLevel F) setIntegral_empty ?_ ?_ ?_ S hS
    · rintro _ (⟨A, _, rfl⟩ | ⟨t, A, hA, rfl⟩)
      · exact hbot A
      · exact hpair t A hA
    · intro T hT h0
      have hs := integral_add_compl (hSub T hT) hgi
      linarith [htotal]
    · intro f hf hfm hzero
      rw [integral_iUnion (fun i => hSub (f i) (hfm i)) hf hgi.integrableOn]
      exact (tsum_congr hzero).trans tsum_zero
  have he := ae_eq_condExp_of_forall_setIntegral_eq hSub
    (μ := P) (f := fun _ => (0 : ℝ)) (g := Function.uncurry g) (integrable_zero _ _ _)
    (fun _ _ _ => hgi.integrableOn) (fun S hS _ => by simp [hall S hS])
    hgp.aestronglyMeasurable
  change Function.uncurry g =ᵐ[P] (fun _ => (0 : ℝ))
  simpa using he

private theorem elapsedMeasure_ae_mem_Ioc (a b : Level) :
    ∀ᵐ q ∂elapsedMeasure a b, q ∈ Ioc a b := by
  unfold elapsedMeasure
  apply (ae_map_iff continuous_projIcc.measurable.aemeasurable measurableSet_Ioc).mpr
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 :=
    ⟨a.property.1.trans hr.1.le, hr.2.trans b.property.2⟩
  change ((a : ℝ) < (projIcc 0 1 zero_le_one r : ℝ)) ∧
    ((projIcc 0 1 zero_le_one r : ℝ) ≤ (b : ℝ))
  rw [projIcc_of_mem _ h01]
  exact hr

private theorem elapsed_predictable_eq_of_pairings {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) (Q : Measure Ω) [IsFiniteMeasure Q] (a b : Level)
    (g h : Level → Ω → ℝ) (hgp : IsStronglyPredictable F g) (hhp : IsStronglyPredictable F h)
    (hgi : Integrable (Function.uncurry g) ((elapsedMeasure a b).prod Q))
    (hhi : Integrable (Function.uncurry h) ((elapsedMeasure a b).prod Q))
    (hp : ∀ s A, a ≤ s → MeasurableSet[F s] A →
      (∫ z in Ioc s b ×ˢ A, Function.uncurry g z ∂((elapsedMeasure a b).prod Q)) =
        ∫ z in Ioc s b ×ˢ A, Function.uncurry h z ∂((elapsedMeasure a b).prod Q)) :
    Function.uncurry g =ᵐ[(elapsedMeasure a b).prod Q] Function.uncurry h := by
  let ν := elapsedMeasure a b
  let P := ν.prod Q
  have hνFin : IsFiniteMeasure ν := by
    have hf : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  have hνSupport := elapsedMeasure_ae_mem_Ioc a b
  have hνbot : ν ({⊥} : Set Level) = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hνSupport] with q hq
    change q ≠ ⊥
    exact (bot_le.trans_lt hq.1).ne'
  have hPSupport : ∀ᵐ z ∂P, z.1 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae hνSupport
  let d : Level → Ω → ℝ := fun q x => g q x - h q x
  have hd : Function.uncurry d =ᵐ[P] 0 := by
    refine predictableLevel_zero_of_tail_pairings F ν Q hνbot d (hgp.sub hhp) (hgi.sub hhi) ?_
    intro t A hA
    let s := max a t
    have hs : a ≤ s := le_max_left a t
    have hAs : MeasurableSet[F s] A := F.mono (le_max_right a t) _ hA
    have hset : (Ioi t ×ˢ A) =ᵐ[P] (Ioc s b ×ˢ A) := by
      filter_upwards [hPSupport] with z hz
      apply propext
      change (t < z.1 ∧ z.2 ∈ A) ↔ (s < z.1 ∧ z.1 ≤ b) ∧ z.2 ∈ A
      exact ⟨fun h => ⟨⟨max_lt hz.1 h.1, hz.2⟩, h.2⟩,
        fun h => ⟨(le_max_right a t).trans_lt h.1.1, h.2⟩⟩
    rw [setIntegral_congr_set hset]
    change (∫ z in Ioc s b ×ˢ A, Function.uncurry g z - Function.uncurry h z ∂P) = 0
    rw [integral_sub hgi.integrableOn hhi.integrableOn, hp s A hs hAs, sub_self]
  filter_upwards [hd] with z hz using sub_eq_zero.mp hz

private theorem terminal_pairing_of_cross_compensator {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) (Q : Measure Ω) [IsFiniteMeasure Q]
    (a : Level) (Y : Ω → ℝ) (hY : Integrable Y Q)
    (p W N : Level → Ω → ℝ) (hW : StronglyAdapted F W)
    (hp : ∀ q, a ≤ q → p q =ᵐ[Q] Q[Y | F q])
    (hYW : ∀ q, a ≤ q → Integrable (fun x => W q x * Y x) Q)
    (hN : ∀ q, a ≤ q → Integrable (N q) Q)
    (hcomp : Martingale (fun q x => W q x * p q x - N q x) F Q)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ x in A, (W t x - W s x) * Y x ∂Q) =
      ∫ x in A, N t x - N s x ∂Q := by
  have hprod (q : Level) (hq : a ≤ q) :
      Q[(fun x => W q x * Y x) | F q] =ᵐ[Q] (fun x => W q x * p q x) := by
    refine (condExp_mul_of_stronglyMeasurable_left (hW q) (hYW q hq) hY).trans ?_
    filter_upwards [hp q hq] with x hx
    rw [Pi.mul_apply, hx]
  have hprodI (q : Level) (hq : a ≤ q) : Integrable (fun x => W q x * p q x) Q :=
    integrable_condExp.congr (hprod q hq)
  have hInt (q : Level) (hsq : s ≤ q) :
      (∫ x in A, W q x * p q x ∂Q) = ∫ x in A, W q x * Y x ∂Q := by
    have hAq := F.mono hsq _ hA
    calc
      _ = ∫ x in A, Q[(fun u => W q u * Y u) | F q] x ∂Q := by
        apply setIntegral_congr_ae (F.le q _ hAq)
        filter_upwards [hprod q (has.trans hsq)] with x hx _
        exact hx.symm
      _ = _ := setIntegral_condExp (F.le q) (hYW q (has.trans hsq)) hAq
  have hAt := has.trans hst
  have hc := hcomp.setIntegral_eq hst hA
  rw [integral_sub (hprodI s has).integrableOn (hN s has).integrableOn,
    integral_sub (hprodI t hAt).integrableOn (hN t hAt).integrableOn,
    hInt s le_rfl, hInt t hst] at hc
  simp_rw [sub_mul]
  rw [integral_sub (hYW t hAt).integrableOn (hYW s has).integrableOn,
    integral_sub (hN t hAt).integrableOn (hN s has).integrableOn]
  linarith only [hc]

private theorem elapsed_setIntegral_eq_interval (a s t b : Level)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (f : Level → ℝ) (hf : Measurable f) :
    (∫ q in Ioc s t, f q ∂elapsedMeasure a b) =
      ∫ r in (s : ℝ)..(t : ℝ), f (projIcc 0 1 zero_le_one r) := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hpm : Measurable p := continuous_projIcc.measurable
  have he : p ⁻¹' Ioc s t ∩ Icc (a : ℝ) (b : ℝ) = Ioc (s : ℝ) (t : ℝ) := by
    ext r
    constructor
    · rintro ⟨hr, hab⟩
      have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hab.1, hab.2.trans b.property.2⟩
      change ((s : ℝ) < (p r : ℝ)) ∧ (p r : ℝ) ≤ (t : ℝ) at hr
      simpa [p, projIcc_of_mem _ h01] using hr
    · intro hr
      have hab : r ∈ Icc (a : ℝ) (b : ℝ) := ⟨(show (a : ℝ) ≤ (s : ℝ) from has).trans hr.1.le,
        hr.2.trans (show (t : ℝ) ≤ (b : ℝ) from htb)⟩
      have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hab.1, hab.2.trans b.property.2⟩
      refine ⟨?_, hab⟩
      change ((s : ℝ) < (p r : ℝ)) ∧ (p r : ℝ) ≤ (t : ℝ)
      simpa [p, projIcc_of_mem _ h01] using hr
  change (∫ q in Ioc s t, f q ∂(volume.restrict (Icc (a : ℝ) (b : ℝ))).map p) = _
  rw [setIntegral_map measurableSet_Ioc hf.aestronglyMeasurable hpm.aemeasurable,
    intervalIntegral.integral_of_le (show (s : ℝ) ≤ (t : ℝ) from hst)]
  change (∫ r, f (p r) ∂((volume.restrict (Icc (a : ℝ) (b : ℝ))).restrict (p ⁻¹' Ioc s t))) = _
  rw [Measure.restrict_restrict (hpm measurableSet_Ioc), he]

private theorem ae_prod_of_sample_completion {Ω : Type} [m : MeasurableSpace Ω]
    (ν : Measure Level) [IsFiniteMeasure ν] (Q : Measure Ω) [IsFiniteMeasure Q]
    (K : Level × Ω → Prop)
    (hK : ∀ᵐ z ∂(@Measure.prod Level Ω inferInstance
      (NullMeasurableSpace.instMeasurableSpace (μ := Q)) ν Q.completion), K z) :
    ∀ᵐ z ∂(ν.prod Q), K z := by
  let T : MeasurableSpace Level := inferInstance
  let P := ν.prod Q
  let mP : MeasurableSpace (Level × Ω) := NullMeasurableSpace.instMeasurableSpace (μ := P)
  let mQ : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace (μ := Q)
  let R := @Measure.prod Level Ω T mQ ν Q.completion
  have hFinP : IsFiniteMeasure P.completion := ⟨show P univ < ⊤ from measure_lt_top P _⟩
  have hFinQ : IsFiniteMeasure Q.completion := ⟨show Q univ < ⊤ from measure_lt_top Q _⟩
  have hSFQ : @SFinite Ω mQ Q.completion :=
    @instSFiniteOfSigmaFinite Ω mQ Q.completion
      (@IsFiniteMeasure.toSigmaFinite Ω mQ Q.completion hFinQ)
  have hf : @Measurable (Level × Ω) Level mP T Prod.fst :=
    fun _ hS => (measurable_fst hS).nullMeasurableSet
  have hs : @Measurable (Level × Ω) Ω mP mQ Prod.snd := by
    intro S hS
    exact @NullMeasurableSet.preimage (Level × Ω) Ω (T.prod m) m P Q Prod.snd S hS
      (@Measure.quasiMeasurePreserving_snd Level Ω T m ν Q inferInstance)
  have hId : @Measurable (Level × Ω) (Level × Ω) mP (T.prod mQ) id :=
    hf.prodMk hs
  have hFinMap : IsFiniteMeasure (@Measure.map (Level × Ω) (Level × Ω) mP (T.prod mQ) id P.completion) :=
    @Measure.isFiniteMeasure_map _ _ (T.prod mQ) mP P.completion hFinP id
  have hm : @Measure.map (Level × Ω) (Level × Ω) mP (T.prod mQ) id P.completion = R := by
    apply Measure.ext_prod
    intro S U hS hU
    calc
      _ = P.completion (id ⁻¹' (S ×ˢ U)) :=
        @Measure.map_apply (Level × Ω) (Level × Ω) mP (T.prod mQ) P.completion
          id hId (S ×ˢ U) (hS.prod hU)
      _ = P (S ×ˢ U) := rfl
      _ = ν S * Q U := @Measure.prod_prod Level Ω T m ν Q inferInstance S U
      _ = R (S ×ˢ U) :=
        (@Measure.prod_prod Level Ω T mQ ν Q.completion hSFQ S U).symm
  have hMapAe : ∀ᵐ (z : Level × Ω) ∂(@Measure.map (Level × Ω) (Level × Ω) mP
      (T.prod mQ) id P.completion), K z := hm.symm ▸ hK
  change ∀ᵐ z ∂P.completion, K z
  exact @ae_of_ae_map (Level × Ω) (Level × Ω) mP (T.prod mQ) P.completion id
    (@Measurable.aemeasurable (Level × Ω) (Level × Ω) mP (T.prod mQ) id P.completion hId)
    K hMapAe

private theorem elapsedMeasure_finite (a b : Level) : IsFiniteMeasure (elapsedMeasure a b) := by
  have hf : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact Measure.isFiniteMeasure_map _ _

private theorem elapsedMeasure_mono_right (a : Level) {b c : Level} (h : b ≤ c) :
    elapsedMeasure a b ≤ elapsedMeasure a c := by
  exact Measure.map_mono
    (Measure.restrict_mono (Icc_subset_Icc_right (show (b : ℝ) ≤ (c : ℝ) from h)) le_rfl)
    continuous_projIcc.measurable

private theorem elapsed_primitive_pairing {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] (a b : Level)
    (g : Level → Ω → ℝ) (hg : ∀ x, Measurable (fun q => g q x))
    (hgi : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod Q)) :
    let N := fun q x =>
      ∫ r in (a : ℝ)..(max a q : Level), g (projIcc 0 1 zero_le_one r) x
    (∀ q, a ≤ q → Integrable (N q) Q) ∧
      ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ A : Set Ω,
        (∫ x in A, N t x - N s x ∂Q) =
          ∫ u in Ioc s t ×ˢ A, Function.uncurry g u ∂((elapsedMeasure a b).prod Q) := by
  let ν₁ := elapsedMeasure a 1
  let ν := elapsedMeasure a b
  have hν₁ := elapsedMeasure_finite a 1
  have hν := elapsedMeasure_finite a b
  have hb : b ≤ (1 : Level) := b.property.2
  intro N
  have hNg (q : Level) (hq : a ≤ q) (x : Ω) :
      N q x = ∫ r in Ioc a q, g r x ∂ν₁ := by
    change (∫ r in (a : ℝ)..(max a q : Level), g (projIcc 0 1 zero_le_one r) x) = _
    rw [max_eq_right hq]
    exact (elapsed_setIntegral_eq_interval a a q 1 le_rfl hq q.property.2 _ (hg x)).symm
  refine ⟨fun q hq => ?_, ?_⟩
  · have hi : Integrable (Function.uncurry g) ((ν₁.restrict (Ioc a q)).prod Q) :=
      hgi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact hi.integral_prod_right.congr (.of_forall fun x => (hNg q hq x).symm)
  · intro s t hs hst ht A
    have hSec : ∀ᵐ x ∂Q, Integrable (fun q => g q x) ν₁ := hgi.prod_left_ae
    have hD : (fun x => N t x - N s x) =ᵐ[Q] fun x => ∫ r in Ioc s t, g r x ∂ν := by
      filter_upwards [hSec] with x hx
      rw [hNg t (hs.trans hst), hNg s hs]
      have hdis : Disjoint (Ioc a s) (Ioc s t) :=
        Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2 h₂.1).elim
      have hsum := setIntegral_union hdis measurableSet_Ioc
        (hx.integrableOn (s := Ioc a s)) (hx.integrableOn (s := Ioc s t))
      rw [Ioc_union_Ioc_eq_Ioc hs hst] at hsum
      have heq : (∫ r in Ioc s t, g r x ∂ν₁) = ∫ r in Ioc s t, g r x ∂ν :=
        (elapsed_setIntegral_eq_interval a s t 1 hs hst (ht.trans hb) _ (hg x)).trans
          (elapsed_setIntegral_eq_interval a s t b hs hst ht _ (hg x)).symm
      linarith only [hsum, heq]
    have hcut : Integrable (Function.uncurry g) ((ν.restrict (Ioc s t)).prod (Q.restrict A)) :=
      hgi.mono_measure (Measure.prod_mono
        (Measure.restrict_le_self.trans (elapsedMeasure_mono_right a hb)) Measure.restrict_le_self)
    refine (integral_congr_ae (ae_restrict_of_ae hD)).trans ?_
    change _ = ∫ u, Function.uncurry g u ∂((ν.prod Q).restrict (Ioc s t ×ˢ A))
    rw [← Measure.prod_restrict, integral_prod_symm _ hcut]
    rfl

private theorem eventIndicator_borel {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) : Measurable (X.eventIndicator E) := by
  have hm : Measurable (fun ω σ => E ω σ) := Measurable.of_eval
    fun σ => (hE σ).mono hX.2.2.2.1 le_rfl
  let g : ((Configuration D.N → Bool) × Configuration D.N) → ℝ :=
    fun u => if u.1 u.2 then 1 else 0
  exact (measurable_of_finite g).comp (hm.prodMk (measurable_snd.comp hX.1))

private theorem integrable_incrementCoordinate (n : ℕ) (v : ℝ≥0) (i : Fin n) :
    Integrable (fun z : Field n => z i) (fieldIncrementLaw n v) := by
  let L : Field n →L[ℝ] ℝ := PiLp.proj _ _ i
  have hG : Integrable (id : Field n → Field n) (fieldGaussian n) :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).mp (integrable_fieldGaussian_norm n)
  have hF : Measurable (fun z : Field n => Real.sqrt (v : ℝ) • z) := by fun_prop
  unfold fieldIncrementLaw
  exact (integrable_map_measure L.continuous.aestronglyMeasurable hF.aemeasurable).mpr
    (L.integrable_comp (hG.smul (Real.sqrt (v : ℝ))))

private theorem strictFutureCandidate_norm_le {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N)
    (hJm : Measurable J) (hCb : ∀ u, ‖C u‖ ≤ 2) (hJb : ∀ u, ‖J u‖ ≤ 2)
    (u : Level × Ω) :
    ‖Real.sqrt (clockMass D.N D.β D.ρ) •
      (cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D)‖ ≤
      Real.sqrt (clockMass D.N D.β D.ρ) * (2 + 2 * (freeMeasure D).real Set.univ) := by
  have hFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hm : Measurable (fun r => J (u.1, r, u.2)) :=
    hJm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hi : IntegrableOn (fun r => J (u.1, r, u.2)) (Ioi u.1) (freeMeasure D) :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun r => hJb (u.1, r, u.2))
  have ht : ‖∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D‖ ≤ 2 * (freeMeasure D).real Set.univ := by
    calc
      _ ≤ ∫ r in Ioi u.1, ‖J (u.1, r, u.2)‖ ∂freeMeasure D := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioi u.1, (2 : ℝ) ∂freeMeasure D := integral_mono hi.norm (integrable_const _) (fun r => hJb _)
      _ = 2 * (freeMeasure D).real (Ioi u.1) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by norm_num)
  have hc0 : 0 ≤ cdf D u.1 := Paper.parisiCDF_nonneg _ _
  have hc1 : cdf D u.1 ≤ 1 := Paper.parisiCDF_le_one _ _
  have hc : ‖cdf D u.1 • C u‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc0]
    simpa using mul_le_mul hc1 (hCb u) (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hc ht)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 450000 in
theorem restartStrictFutureCoefficientV2_of_physicalPairings :
    RestartStrictFuturePhysicalPairingsV3Statement → RestartStrictFutureCoefficientV2Statement := by
  intro hPair D hN hρ Ω m X a b hab hX E hE p ζ hζ C J hCm hJm hCb hJb hC hJ
  let P := (X.law : Measure Ω)
  let Q : Measure (NullMeasurableSpace Ω P) := P.completion
  let ν := elapsedMeasure a b
  let ν₁ := elapsedMeasure a 1
  have hν := elapsedMeasure_finite a b
  have hν₁ := elapsedMeasure_finite a 1
  have hQ : IsFiniteMeasure Q := ⟨show P Set.univ < ⊤ from measure_lt_top P _⟩
  have hPhysical := hPair D hN hρ Ω X a b hab hX E hE p ζ hζ C J hCm hJm hCb hJb hC hJ
  obtain ⟨hp, _, F, hF, hW, hGauss, hPred, hLp, _, _, hCross⟩ := hζ
  let Y : NullMeasurableSpace Ω P → ℝ := X.eventIndicator E
  have hYm : Measurable Y := (eventIndicator_borel X a hX E hE).nullMeasurable.measurable'
  have hYbd (x : NullMeasurableSpace Ω P) : ‖Y x‖ ≤ 1 := by
    cases hx : E x (X.sample x).2 <;> simp [Y, ElapsedExperiment.eventIndicator, hx]
  have hYi : Integrable Y Q := Integrable.of_bound hYm.aestronglyMeasurable 1
    (.of_forall hYbd)
  have hpQ (q : Level) (hq : a ≤ q) : p q =ᵐ[Q] Q[Y | F q] := by
    rw [hF, max_eq_right hq]
    exact hp q hq
  have hret {q : Level} (x : NullMeasurableSpace Ω P) : X.innovation q q x = 0 := by
    simp [ElapsedExperiment.innovation]
  have hSub : F.predictable ≤ (inferInstance : MeasurableSpace (Level × NullMeasurableSpace Ω P)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun S hS => (measurableSet_singleton _).prod (F.le ⊥ _ hS))
      (fun s S hS => measurableSet_Ioi.prod (F.le s _ hS))
  have hcoords (i : Fin D.N) :
      ∀ᵐ u ∂(ν.prod Q), ζ u.1 u.2 i = (Real.sqrt (clockMass D.N D.β D.ρ) •
        (cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D)) i := by
    let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
    let g : Level → NullMeasurableSpace Ω P → ℝ := fun q x => ζ q x i
    let W : Level → NullMeasurableSpace Ω P → ℝ := fun q x => X.innovation a q x i
    let N : Level → NullMeasurableSpace Ω P → ℝ := fun q x =>
      ∫ r in (a : ℝ)..(max a q : Level), g (projIcc 0 1 zero_le_one r) x
    have hgP : IsStronglyPredictable F g := L.continuous.comp_stronglyMeasurable hPred
    have hgM : Measurable (Function.uncurry g) := hgP.measurable.mono hSub le_rfl
    have hgq (x : NullMeasurableSpace Ω P) : Measurable (fun q => g q x) :=
      hgM.comp (measurable_id.prodMk measurable_const)
    have hgI : Integrable (Function.uncurry g) (ν₁.prod Q) :=
      L.integrable_comp (hLp.integrable (by norm_num))
    have hgi : Integrable (Function.uncurry g) (ν.prod Q) :=
      hgI.mono_measure (Measure.prod_mono (elapsedMeasure_mono_right a b.property.2) le_rfl)
    have hWA : StronglyAdapted F W := fun q => L.continuous.comp_stronglyMeasurable (hW q)
    have hYW (q : Level) (hq : a ≤ q) : Integrable (fun x => W q x * Y x) Q := by
      have hLaw : HasLaw (fun x : NullMeasurableSpace Ω P => X.innovation a q x)
          (fieldIncrementLaw D.N ((q : ℝ).toNNReal - (a : ℝ).toNNReal)) Q := by
        exact (hGauss a q le_rfl hq).1.congr (.of_forall fun x => by
          have he : X.innovation a a x = 0 := hret x
          exact (sub_eq_self.mpr he).symm)
      have hWI : Integrable (W q) Q :=
        hLaw.integrable_fun_comp (integrable_incrementCoordinate _ _ i)
      refine hWI.norm.mono' (hWI.1.mul hYi.1) (.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hYbd x)
    have hNI := elapsed_primitive_pairing Q a b g hgq hgI
    have hcomp : Martingale (fun q x => W q x * p q x - N q x) F Q := by
      have hm : (fun q x => W q x * p q x - N q x) =
          (fun q x => p q x * W q x - N q x) := by
        funext q x
        rw [mul_comm]
      rw [hm]
      exact hCross i
    obtain ⟨r, hrP, hr, hrPair⟩ := hPhysical F hF i
    have hrM : Measurable (Function.uncurry r) := hrP.measurable.mono hSub le_rfl
    have hrI : Integrable (Function.uncurry r) (ν.prod Q) :=
      Integrable.of_bound hrM.aestronglyMeasurable
        (Real.sqrt (clockMass D.N D.β D.ρ) * (2 + 2 * (freeMeasure D).real Set.univ)) <| by
          filter_upwards [hr] with u hu
          change ‖r u.1 u.2‖ ≤ _
          rw [hu]
          exact (PiLp.norm_apply_le _ i).trans (strictFutureCandidate_norm_le C J hJm hCb hJb u)
    have hgEq : Function.uncurry g =ᵐ[ν.prod Q] Function.uncurry r := by
      refine elapsed_predictable_eq_of_pairings F Q a b g r hgP hrP hgi hrI ?_
      intro s A has hA
      by_cases hsb : s ≤ b
      · have hterm := terminal_pairing_of_cross_compensator F Q a Y hYi p W N hWA hpQ hYW
          hNI.1 hcomp has hsb hA
        exact (hNI.2 s b has hsb le_rfl A).symm.trans
          (hterm.symm.trans (hrPair s A has hsb hA))
      · simp [Ioc_eq_empty_of_le (le_of_not_ge hsb)]
    exact hgEq.trans hr
  apply ae_prod_of_sample_completion ν P
  filter_upwards [ae_all_iff.mpr hcoords] with u hu
  ext i
  exact hu i

theorem restartInnovationFromPhysicalPairingsV3_of_deps :
    RestartInnovationFiniteEventScoreStatement → RestartInnovationRestartLimitStatement →
    RestartInnovationPredictableInnovationStatement →
    (RestartInnovationFiniteEventScoreStatement → RestartInnovationRestartLimitStatement →
      RestartStrictFuturePhysicalPairingsV3Statement) → RestartInnovationStatement :=
  fun finite restart predictable pairings =>
    ⟨finite, restart, predictable, restartInnovationStrictFutureTailV2_of_deps predictable
      (restartStrictFutureCoefficientV2_of_physicalPairings (pairings finite restart))⟩

end SKUpper
