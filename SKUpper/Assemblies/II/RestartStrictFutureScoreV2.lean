module
public import SKUpper.Statements.II.RestartStrictFutureScoreV2

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped BigOperators NNReal ENNReal Topology

namespace SKUpper

private theorem measurable_path_version {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Level → Ω → ℝ)
    (hm : ∀ q, @Measurable Ω ℝ (NullMeasurableSpace.instMeasurableSpace (μ := μ)) _ (p q))
    (hc : ∀ᵐ ω ∂μ, Continuous (fun q => p q ω)) :
    ∃ g : Ω → C(Level, ℝ), Measurable g ∧ ∀ᵐ ω ∂μ, ∀ q, g ω q = p q ω := by
  classical
  obtain ⟨S, hS, hSm, hgood⟩ :=
    IsMeasurablyGenerated.exists_measurable_subset hc
  let g : Ω → C(Level, ℝ) := fun ω =>
    if h : ω ∈ S then ⟨fun q => p q ω, hgood h⟩ else 0
  have hm' (q : Level) : (fun ω => g ω q) = S.indicator (p q) := by
    funext ω
    by_cases h : ω ∈ S <;> simp [g, h]
  have hg : NullMeasurable g μ := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω μ)).2 ?_
    intro q
    change @Measurable Ω ℝ (NullMeasurableSpace.instMeasurableSpace (μ := μ)) _
      (fun ω => g ω q)
    rw [hm' q]
    exact Measurable.indicator (m := NullMeasurableSpace.instMeasurableSpace (μ := μ))
      (hm q) hSm.nullMeasurableSet
  refine ⟨hg.aemeasurable.mk g, hg.aemeasurable.measurable_mk, ?_⟩
  filter_upwards [hg.aemeasurable.ae_eq_mk, hS] with ω hω hs q
  rw [← hω]
  simp [g, hs]

private theorem entry_le_past {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : X.entry ≤ X.past a q := by
  unfold ElapsedExperiment.past augmentedPast
  split
  · exact le_sup_left.trans le_sup_left
  · exact le_iInf fun _ => le_sup_left.trans le_sup_left

private def spinAtom {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (σ : Configuration D.N) : Ω → ℝ :=
  fun ω => if (X.sample ω).2 = σ then 1 else 0

private theorem singleton_paths {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (h : RestartInnovationPredictableInnovationStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (X : ElapsedExperiment D Ω) (a : Level) (ha : a < 1) (hX : X.IsCompatible a) :
    ∃ w : Configuration D.N → Ω → C(Level, ℝ), (∀ σ, Measurable (w σ)) ∧
      ∀ q, a ≤ q → ∀ σ, (fun ω => w σ ω q) =ᵐ[(X.law : Measure Ω)]
        X.project a q (spinAtom X σ) := by
  classical
  have hw (σ : Configuration D.N) :
      ∃ w : Ω → C(Level, ℝ), Measurable w ∧
        ∀ q, a ≤ q → (fun ω => w ω q) =ᵐ[(X.law : Measure Ω)] X.project a q (spinAtom X σ) := by
    let E : Ω → Configuration D.N → Bool := fun _ τ => decide (τ = σ)
    have hE : X.Event E := fun τ => measurable_const
    obtain ⟨p, ζ, hcoeff, hcont, F, _, _, _, _, _, hp, _, _⟩ := h D hn hρ Ω X a ha hX E hE
    obtain ⟨w, hm, hw⟩ := measurable_path_version (X.law : Measure Ω) p
      (fun q => ((hp.stronglyAdapted q).mono (F.le q)).measurable) hcont
    have heq : X.eventIndicator E = spinAtom X σ := by
      funext ω
      simp [ElapsedExperiment.eventIndicator, E, spinAtom]
    refine ⟨w, hm, fun q hq => ?_⟩
    rw [← heq]
    filter_upwards [hw, hcoeff q hq] with ω hω hep
    exact (hω q).trans hep
  choose w hm hproj using hw
  exact ⟨w, hm, fun q hq σ => hproj σ q hq⟩

private theorem condExp_finite_observable {Ω S : Type} [m : MeasurableSpace Ω]
    [mS : MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [DecidableEq S]
    {P : Measure Ω} [IsFiniteMeasure P] {F : MeasurableSpace Ω} (hF : F ≤ m)
    {Y : Ω → S} (hY : @Measurable Ω S m mS Y) (d : S → Ω → ℝ)
    (hd : ∀ σ, StronglyMeasurable[F] (d σ)) (B : ℝ)
    (hB : ∀ σ ω, ‖d σ ω‖ ≤ B) :
    P[(fun ω => d (Y ω) ω) | F] =ᵐ[P]
      fun ω => ∑ σ, d σ ω * P[(fun u => if Y u = σ then (1 : ℝ) else 0) | F] ω := by
  let _ : MeasurableSpace Ω := m
  let e (σ : S) (ω : Ω) : ℝ := if Y ω = σ then 1 else 0
  let f (σ : S) (ω : Ω) : ℝ := d σ ω * e σ ω
  have he (σ : S) : Measurable (e σ) :=
    (measurable_of_finite (fun τ : S => if τ = σ then (1 : ℝ) else 0)).comp hY
  have hI (σ : S) : Integrable (e σ) P :=
    (integrable_const (1 : ℝ)).mono' (he σ).aestronglyMeasurable
      (.of_forall fun ω => by by_cases h : Y ω = σ <;> simp [e, h])
  have hf (σ : S) : Integrable (f σ) P :=
    (integrable_const B).mono'
      (((hd σ).mono hF).mul (he σ).stronglyMeasurable).aestronglyMeasurable
      (.of_forall fun ω => by
        by_cases h : Y ω = σ
        · simpa [f, e, h] using hB σ ω
        · simpa [f, e, h] using (norm_nonneg (d σ ω)).trans (hB σ ω))
  have hs : (fun ω => d (Y ω) ω) = ∑ σ, f σ := by
    funext ω
    simp [f, e, Finset.sum_apply, mul_ite]
  have hp (σ : S) : P[f σ | F] =ᵐ[P] fun ω => d σ ω * P[e σ | F] ω :=
    condExp_mul_of_stronglyMeasurable_left (hd σ) (hf σ) (hI σ)
  rw [hs]
  refine (condExp_finsetSum (fun σ _ => hf σ) F).trans ?_
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun σ _ => hω σ

private theorem project_terminal_observable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : Measurable X.sample)
    (hF : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    (d : Configuration D.N → Ω → ℝ)
    (hd : ∀ σ, StronglyMeasurable[X.past a q] (d σ)) (B : ℝ)
    (hB : ∀ σ ω, ‖d σ ω‖ ≤ B) :
    X.project a q (fun ω => d (X.sample ω).2 ω) =ᵐ[(X.law : Measure Ω)]
      fun ω => ∑ σ, d σ ω * X.project a q (spinAtom X σ) ω := by
  classical
  let P := (X.law : Measure Ω)
  have : IsFiniteMeasure P.completion :=
    ⟨show P univ < ∞ from measure_lt_top P univ⟩
  exact condExp_finite_observable (m := NullMeasurableSpace.instMeasurableSpace (μ := P))
    (P := P.completion) hF
    (measurable_snd.comp hX).nullMeasurable.measurable' d hd B hB

private theorem current_covariance_version {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (h : RestartInnovationPredictableInnovationStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (X : ElapsedExperiment D Ω) (a : Level) (ha : a < 1) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E)
    (hF : ∀ q, a ≤ q →
      X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))) :
    ∃ C : Level × Ω → Field D.N, Measurable C ∧
      (∀ ω, Continuous (fun q => C (q, ω))) ∧
      ∀ q, a ≤ q → ∀ i, (fun ω => C (q, ω) i) =ᵐ[(X.law : Measure Ω)]
        X.eventCovariance a q E i := by
  classical
  obtain ⟨w, hwm, hw⟩ := singleton_paths h hn hρ X a ha hX
  let e (σ : Configuration D.N) (ω : Ω) : ℝ := if E ω σ then 1 else 0
  let s (i : Fin D.N) (σ : Configuration D.N) : ℝ :=
    Paper.spinSign (σ i) / Real.sqrt D.N
  have he (σ : Configuration D.N) : Measurable[X.entry] (e σ) :=
    (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp (hE σ)
  have he1 (σ : Configuration D.N) (ω : Ω) : ‖e σ ω‖ ≤ 1 := by
    cases hσ : E ω σ <;> simp [e, hσ]
  have hs1 (i : Fin D.N) (σ : Configuration D.N) : ‖s i σ‖ = (Real.sqrt D.N)⁻¹ := by
    simp [s, norm_div, Real.norm_eq_abs, Paper.abs_spinSign, abs_of_nonneg (Real.sqrt_nonneg _)]
  let proj (d : Configuration D.N → Ω → ℝ) (u : Level × Ω) : ℝ :=
    ∑ σ, d σ u.2 * w σ u.2 u.1
  have hproj (q : Level) (hq : a ≤ q) (d : Configuration D.N → Ω → ℝ)
      (hd : ∀ σ, StronglyMeasurable[X.past a q] (d σ)) (B : ℝ) (hB : ∀ σ ω, ‖d σ ω‖ ≤ B) :
      (fun ω => proj d (q, ω)) =ᵐ[(X.law : Measure Ω)]
        X.project a q (fun ω => d (X.sample ω).2 ω) := by
    refine EventuallyEq.trans ?_ (project_terminal_observable X a q hX.1 (hF q hq) d hd B hB).symm
    filter_upwards [ae_all_iff.mpr (hw q hq)] with ω hω
    exact Finset.sum_congr rfl fun σ _ => congrArg (d σ ω * ·) (hω σ)
  have hmproj (d : Configuration D.N → Ω → ℝ) (hd : ∀ σ, Measurable (d σ)) :
      Measurable (proj d) := by
    apply Finset.measurable_fun_sum
    intro σ _
    exact ((hd σ).comp measurable_snd).mul
      (measurable_uncurry_of_continuous_of_measurable
        (fun ω => (w σ ω).continuous) (fun q => (ContinuousMap.measurable_eval q).comp (hwm σ)))
  have hcproj (d : Configuration D.N → Ω → ℝ) (ω : Ω) :
      Continuous (fun q => proj d (q, ω)) := by
    apply continuous_finsetSum
    intro σ _
    change Continuous (fun q => d σ ω * w σ ω q)
    exact (w σ ω).continuous.const_mul (d σ ω)
  let C : Level × Ω → Field D.N := fun u => WithLp.toLp 2 fun i =>
    proj (fun σ ω => e σ ω * s i σ) u -
      proj e u * proj (fun σ _ => s i σ) u
  have het (σ : Configuration D.N) : Measurable (e σ) := (he σ).mono hX.2.2.2.1 le_rfl
  have hmC : Measurable C := (PiLp.continuous_toLp 2 (fun _ : Fin D.N => ℝ)).measurable.comp
    (Measurable.of_eval fun i =>
      (hmproj _ fun σ => (het σ).mul_const _).sub
        ((hmproj _ het).mul (hmproj _ fun _ => measurable_const)))
  refine ⟨C, hmC, fun ω => (PiLp.continuous_toLp 2 (fun _ : Fin D.N => ℝ)).comp
    (continuous_pi fun i => (hcproj (fun σ ω => e σ ω * s i σ) ω).sub
      ((hcproj e ω).mul (hcproj (fun σ _ => s i σ) ω))), ?_⟩
  intro q hq i
  have hed (σ : Configuration D.N) : StronglyMeasurable[X.past a q] (e σ) :=
    ((he σ).mono (entry_le_past X a q) le_rfl).stronglyMeasurable
  have hpe := hproj q hq e hed 1 he1
  have hps := hproj q hq (fun σ _ => s i σ) (fun _ => stronglyMeasurable_const)
    (Real.sqrt D.N)⁻¹ (fun σ _ => (hs1 i σ).le)
  have hpes := hproj q hq (fun σ ω => e σ ω * s i σ) (fun σ => (hed σ).mul_const _)
    (Real.sqrt D.N)⁻¹ (fun σ ω => by
      rw [norm_mul, hs1]
      exact mul_le_of_le_one_left (by positivity) (he1 σ ω))
  filter_upwards [hpe, hps, hpes] with ω hpe hps hpes
  change proj (fun σ ω => e σ ω * s i σ) (q, ω) -
    proj e (q, ω) * proj (fun σ _ => s i σ) (q, ω) = _
  rw [hpe, hps, hpes]
  rfl

private def conditionalCovariance {Ω V : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (P : Measure Ω) (F : MeasurableSpace Ω)
    (f : Ω → ℝ) (v : Ω → V) (ω : Ω) : V := by
  let _ : MeasurableSpace Ω := m
  exact P[(fun u => f u • v u) | F] ω - P[f | F] ω • P[v | F] ω

private theorem integrable_event_covariance {Ω V : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (P : Measure Ω) [IsFiniteMeasure P] (F : MeasurableSpace Ω)
    {f : Ω → ℝ} {v : Ω → V} (hv1 : ∀ ω, ‖v ω‖ ≤ 1) :
    Integrable (conditionalCovariance (m := m) P F f v) P := by
  let _ : MeasurableSpace Ω := m
  refine integrable_condExp.sub (Integrable.smul_bdd integrable_condExp 1 ?_ ?_)
  · exact integrable_condExp.aestronglyMeasurable
  · exact ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall hv1)

private theorem norm_event_covariance {Ω V : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (P : Measure Ω) [IsFiniteMeasure P] (F : MeasurableSpace Ω)
    {f : Ω → ℝ} {v : Ω → V} (hf : Integrable f P) (hv : Integrable v P)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) (hv1 : ∀ ω, ‖v ω‖ ≤ 1) :
    ∀ᵐ ω ∂P, ‖conditionalCovariance (m := m) P F f v ω‖ ≤ 2 * P[f | F] ω := by
  let _ : MeasurableSpace Ω := m
  have hfv : Integrable (fun ω => f ω • v ω) P :=
    hv.bdd_smul 1 hf.aestronglyMeasurable (.of_forall fun ω => by
      simpa [Real.norm_of_nonneg (hf0 ω)] using hf1 ω)
  have hn : (fun ω => ‖P[(fun u => f u • v u) | F] ω‖) ≤ᵐ[P] P[f | F] :=
    (norm_condExp_le (m := F) (μ := P) _).trans (condExp_mono hfv.norm hf (.of_forall fun ω => by
      change ‖f ω • v ω‖ ≤ f ω
      rw [norm_smul, Real.norm_of_nonneg (hf0 ω)]
      exact mul_le_of_le_one_right (hf0 ω) (hv1 ω)))
  have hv' := ae_bdd_norm_condExp_of_ae_bdd_norm (m := F) (μ := P) (.of_forall hv1)
  have hf' := condExp_nonneg (m := F) (μ := P) (f := f) (.of_forall hf0)
  filter_upwards [hn, hv', hf'] with ω hn hv' hf'
  unfold conditionalCovariance
  calc
    _ ≤ ‖P[(fun u => f u • v u) | F] ω‖ + ‖P[f | F] ω • P[v | F] ω‖ := norm_sub_le _ _
    _ ≤ P[f | F] ω + P[f | F] ω := by
      rw [norm_smul, Real.norm_of_nonneg hf']
      exact add_le_add hn (mul_le_of_le_one_right hf' hv')
    _ = _ := (two_mul _).symm

private theorem stronglyMeasurable_filtration_projection {Ω V : Type}
    [m : MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (P : Measure Ω) (F : Filtration Level m) (x : Lp V 2 P) :
    StronglyMeasurable (fun q => (condExpL2 V ℝ (F.le q) x : Lp V 2 P)) := by
  let S (q : Level) := lpMeas V ℝ (F q) 2 P
  let g (q : Level) : Lp V 2 P := condExpL2 V ℝ (F.le q) x
  let e (q : Level) : ℝ := ‖g q‖ ^ 2
  have hdist (s t : Level) (hst : s ≤ t) : dist (g s) (g t) ^ 2 = e t - e s := by
    have : Fact (F s ≤ m) := ⟨F.le s⟩
    have : Fact (F t ≤ m) := ⟨F.le t⟩
    have hS : S s ≤ S t := fun _ hu =>
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((mem_lpMeas_iff_aestronglyMeasurable.mp hu).mono (F.mono hst))
    have hpr : (S s).starProjection (g t) = g s :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_starProjection_of_le hS x)
    have ho : g t - g s ∈ (S s)ᗮ := hpr ▸ (S s).sub_starProjection_mem_orthogonal (g t)
    have hmem : g s ∈ S s := (condExpL2 V ℝ (F.le s) x).property
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g s) (g t - g s)
      (((S s).mem_orthogonal _).1 ho _ hmem)
    rw [show g s + (g t - g s) = g t by abel] at hsq
    rw [dist_comm, dist_eq_norm]
    dsimp only [e]
    linarith
  have hmono : Monotone e := fun s t hst =>
    sub_nonneg.mp ((hdist s t hst) ▸ sq_nonneg (dist (g s) (g t)))
  have habs (s t : Level) : dist (g s) (g t) ^ 2 = dist (e s) (e t) := by
    rcases le_total s t with hst | hts
    · rw [hdist s t hst, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hst))]
    · rw [dist_comm (g s) (g t), hdist t s hts, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hmono hts))]
  apply StronglyMeasurable.of_countable_not_continuousAt
  refine hmono.countable_not_continuousAt.mono ?_
  intro t ht
  change ¬ ContinuousAt e t
  intro hcont
  apply ht
  change ContinuousAt g t
  rw [Metric.continuousAt_iff] at hcont ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hcont (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hlt := h hs
  rw [← habs] at hlt
  nlinarith [dist_nonneg (x := g s) (y := g t)]

set_option maxHeartbeats 650000 in

private theorem measurable_lp_sections {A Ω V : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    [NormedAddCommGroup V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    (P : Measure Ω) (f : A → Lp V 2 P.completion) (hf : StronglyMeasurable f) :
    ∃ j : A × Ω → V, Measurable j ∧ ∀ a, (fun ω => j (a, ω)) =ᵐ[P] f a := by
  classical
  borelize (↥(Lp V 2 P.completion))
  let R (n : ℕ) := ((1 : ℝ) / 2) ^ n
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hnear (n : ℕ) (a : A) : ∃ k, dist (hf.approx k a) (f a) < R n :=
    ((hf.tendsto_approx a).eventually (Metric.ball_mem_nhds _ (hR n))).exists
  let k (n : ℕ) (a : A) := Nat.find (hnear n a)
  have hkm (n : ℕ) : Measurable (k n) :=
    measurable_find (hnear n) fun i =>
      measurableSet_lt
        (by simpa only [dist_eq_norm, Pi.sub_apply] using
          ((hf.approx i).stronglyMeasurable.sub hf).norm.measurable)
        measurable_const
  let A₀ (n : ℕ) (a : A) := hf.approx (k n a) a
  have hW (x : Lp V 2 P.completion) : AEMeasurable (fun ω : Ω => x ω) P := by
    let g := (Lp.aestronglyMeasurable x).mk (fun ω => x ω)
    have h : NullMeasurable (fun ω : Ω => g ω) P :=
      (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
    exact h.aemeasurable.congr (Lp.aestronglyMeasurable x).ae_eq_mk.symm
  let W (x : Lp V 2 P.completion) := (hW x).mk _
  let v (n : ℕ) (u : A × Ω) := W (A₀ n u.1) u.2
  have hv (n : ℕ) : Measurable (v n) := by
    let w (i : ℕ) (u : A × Ω) := W (hf.approx i u.1) u.2
    have hw (i : ℕ) : Measurable (w i) := by
      let T := (hf.approx i).range
      let chooseValue (a : A) : T := ⟨hf.approx i a, SimpleFunc.mem_range_self _ _⟩
      have hm : Measurable chooseValue := (hf.approx i).measurable.subtype_mk
      have hWm : Measurable (fun u : T × Ω => W u.1 u.2) :=
        measurable_from_prod_countable_right fun b => (hW b.val).measurable_mk
      exact hWm.comp ((hm.comp measurable_fst).prodMk measurable_snd)
    have hi : Measurable (fun u : ℕ × (A × Ω) => w u.1 u.2) :=
      measurable_from_prod_countable_right hw
    exact hi.comp (((hkm n).comp measurable_fst).prodMk measurable_id)
  refine ⟨fun u => limUnder atTop (fun n => v n u),
    (StronglyMeasurable.limUnder fun n => (hv n).stronglyMeasurable).measurable, ?_⟩
  intro a
  have hA (n : ℕ) : dist (A₀ n a) (f a) < R n := Nat.find_spec (hnear n a)
  have hsum : (∑' n, eLpNorm (fun ω => A₀ n a ω - f a ω) 2 P.completion) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (R n)) fun n => ?_).trans_lt ?_
    · change eLpNorm ((A₀ n a : NullMeasurableSpace Ω P → V) -
        (f a : NullMeasurableSpace Ω P → V)) 2 P.completion ≤ _
      rw [← Lp.edist_def (A₀ n a) (f a), Lp.edist_dist]
      exact ENNReal.ofReal_le_ofReal (hA n).le
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
        Summable R).tsum_ofReal_lt_top
  have hver : ∀ᵐ ω ∂P, ∀ n, A₀ n a ω = v n (a, ω) :=
    ae_all_iff.mpr fun n => (hW (A₀ n a)).ae_eq_mk
  have hsa : ∀ᵐ ω ∂P, Summable (fun n => ‖A₀ n a ω - f a ω‖) :=
    summable_norm_of_tsum_eLpNorm_ne_top (μ := P.completion) one_le_two hsum
  filter_upwards [hsa, hver] with ω hs hvω
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change ∀ n, A₀ n a ω = v n (a, ω) at hvω
  simpa only [← hvω] using hs.tendsto_atTop_zero

private def normalizedSpin {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (ω : Ω) : Field D.N :=
  WithLp.toLp 2 (fun i => X.spinCoordinate i ω)

private theorem norm_normalizedSpin {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (ω : Ω) : ‖normalizedSpin X ω‖ = 1 := by
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  rw [PiLp.norm_eq_of_L2]
  simp [normalizedSpin, ElapsedExperiment.spinCoordinate, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hN.le, hN.ne']

private theorem measurable_eventIndicator {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) : Measurable (X.eventIndicator E) := by
  have hm : Measurable (fun ω σ => E ω σ) :=
    Measurable.of_eval fun σ => (hE σ).mono hX.2.2.2.1 le_rfl
  let g : ((Configuration D.N → Bool) × Configuration D.N) → ℝ :=
    fun u => if u.1 u.2 then 1 else 0
  exact (measurable_of_finite g).comp (hm.prodMk (measurable_snd.comp hX.1))

private theorem measurable_normalizedSpin {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (hX : Measurable X.sample) :
    Measurable (normalizedSpin X) :=
  (measurable_of_finite (fun σ : Configuration D.N => WithLp.toLp 2
    (fun i => Paper.spinSign (σ i) / Real.sqrt D.N))).comp (measurable_snd.comp hX)

private theorem covariance_vector_sections {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) :
    let P := (X.law : Measure Ω)
    let v := normalizedSpin X
    let f := X.eventIndicator E
    let G := conditionalCovariance (m := NullMeasurableSpace.instMeasurableSpace (μ := P))
      P.completion (X.past a q) f v
    Integrable G P.completion ∧
    (∀ᵐ ω ∂P, ‖G ω‖ ≤ 2 * X.project a q f ω) ∧
    ∀ i, (fun ω => G ω i) =ᵐ[P] X.eventCovariance a q E i := by
  let P := (X.law : Measure Ω)
  let Pc : Measure (NullMeasurableSpace Ω P) := P.completion
  have : IsFiniteMeasure Pc := ⟨show P univ < ∞ from measure_lt_top P univ⟩
  let f := X.eventIndicator E
  let v := normalizedSpin X
  have hf0 (ω : Ω) : 0 ≤ f ω := by
    dsimp [f, ElapsedExperiment.eventIndicator]
    split <;> norm_num
  have hf1 (ω : Ω) : f ω ≤ 1 := by
    dsimp [f, ElapsedExperiment.eventIndicator]
    split <;> norm_num
  have hv1 (ω : Ω) : ‖v ω‖ ≤ 1 := (norm_normalizedSpin X ω).le
  have hf : Integrable f Pc := (integrable_const (μ := Pc) (1 : ℝ)).mono'
    ((measurable_eventIndicator X a hX E hE).nullMeasurable.measurable').aestronglyMeasurable
    (.of_forall fun ω => by simpa [Real.norm_of_nonneg (hf0 ω)] using hf1 ω)
  have hv : Integrable v Pc := (integrable_const (μ := Pc) (1 : ℝ)).mono'
    ((measurable_normalizedSpin X hX.1).nullMeasurable.measurable').aestronglyMeasurable
    (.of_forall hv1)
  have hfv : Integrable (fun ω => f ω • v ω) Pc := hv.bdd_smul 1 hf.aestronglyMeasurable
    (.of_forall fun ω => by simpa [Real.norm_of_nonneg (hf0 ω)] using hf1 ω)
  let G := conditionalCovariance (m := NullMeasurableSpace.instMeasurableSpace (μ := P))
    Pc (X.past a q) f v
  change Integrable G Pc ∧ (∀ᵐ ω ∂P, ‖G ω‖ ≤ 2 * X.project a q f ω) ∧ _
  refine ⟨integrable_event_covariance (m := NullMeasurableSpace.instMeasurableSpace (μ := P))
    Pc (X.past a q) hv1, norm_event_covariance
      (m := NullMeasurableSpace.instMeasurableSpace (μ := P)) Pc (X.past a q) hf hv hf0 hf1 hv1, ?_⟩
  intro i
  let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
  have h1 := L.comp_condExp_comm (m := X.past a q) hv
  have h2 := L.comp_condExp_comm (m := X.past a q) hfv
  filter_upwards [h1, h2] with ω h1 h2
  change L (Pc[v | X.past a q] ω) = X.project a q (X.spinCoordinate i) ω at h1
  change L (Pc[(fun u => f u • v u) | X.past a q] ω) =
    X.project a q (fun u => f u * X.spinCoordinate i u) ω at h2
  change L (Pc[(fun u => f u • v u) | X.past a q] ω -
    Pc[f | X.past a q] ω • Pc[v | X.past a q] ω) = _
  rw [map_sub, map_smul, h1, h2]
  rfl

private theorem future_projection_version {Ω V : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := P)))
    (C : Level × Ω → V) (hCm : Measurable C) (hCc : ∀ ω, Continuous (fun r => C (r, ω)))
    (B : ℝ) (hB : ∀ u, ‖C u‖ ≤ B) :
    ∃ J : Level × Level × Ω → V, Measurable J ∧ ∀ z r,
      (fun ω => J (z, r, ω)) =ᵐ[P] P.completion[(fun ω => C (r, ω)) | F z] := by
  let Pc : Measure (NullMeasurableSpace Ω P) := P.completion
  have : IsFiniteMeasure Pc := ⟨show P univ < ∞ from measure_lt_top P _⟩
  let g (r : Level) (ω : NullMeasurableSpace Ω P) := C (r, ω)
  have hmem (r : Level) : MemLp (g r) 2 Pc :=
    (memLp_top_of_bound ((hCm.comp measurable_prodMk_left).nullMeasurable.measurable').aestronglyMeasurable
      B (.of_forall fun ω => hB (r, ω))).mono_exponent le_top
  let x (r : Level) := (hmem r).toLp (g r)
  have hxc : Continuous x := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    let h (s : Level) (ω : NullMeasurableSpace Ω P) := ‖g s ω - g r ω‖ ^ 2
    have hdist (s : Level) : dist (x s) (x r) = Real.sqrt (∫ ω, h s ω ∂Pc) := by
      rw [Lp.dist_edist, Lp.edist_toLp_toLp, ((hmem s).sub (hmem r)).eLpNorm_eq_integral_rpow_norm
        (by norm_num) (by norm_num)]
      have hn : 0 ≤ ∫ ω, h s ω ∂Pc := integral_nonneg (fun _ => sq_nonneg _)
      change (ENNReal.ofReal ((∫ ω, ‖g s ω - g r ω‖ ^ (2 : ℝ≥0∞).toReal ∂Pc) ^
        ((2 : ℝ≥0∞).toReal)⁻¹)).toReal = _
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [show (∫ ω, ‖g s ω - g r ω‖ ^ 2 ∂Pc) = ∫ ω, h s ω ∂Pc by rfl,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), Real.sqrt_eq_rpow, one_div]
    simp_rw [hdist]
    have ht : Tendsto (fun s => ∫ ω, h s ω ∂Pc) (𝓝 r) (𝓝 0) := by
      have hm : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (h s) Pc :=
        .of_forall fun s => (((hmem s).aestronglyMeasurable.sub
          (hmem r).aestronglyMeasurable).norm.aemeasurable.pow_const 2).aestronglyMeasurable
      have hb : ∀ᶠ s in 𝓝 r, ∀ᵐ ω ∂Pc, ‖h s ω‖ ≤ (B + B) ^ 2 := by
        refine .of_forall fun s => .of_forall fun ω => ?_
        change ‖‖g s ω - g r ω‖ ^ 2‖ ≤ (B + B) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hB (s, ω)) (hB (r, ω)))) _
      have hl : ∀ᵐ ω ∂Pc, Tendsto (fun s => h s ω) (𝓝 r) (𝓝 0) := by
        refine .of_forall fun ω => ?_
        have hh : Continuous (fun s => h s ω) :=
          (((hCc ω).sub continuous_const).norm).pow 2
        simpa [h] using hh.tendsto r
      simpa using tendsto_integral_filter_of_dominated_convergence
        (μ := Pc) (F := h) (f := fun _ => (0 : ℝ)) (fun _ => (B + B) ^ 2) hm hb
        (integrable_const _) hl
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  let y (r z : Level) : Lp V 2 Pc := condExpL2 V ℝ (F.le z) (x r)
  have hyc (z : Level) : Continuous (fun r => y r z) :=
    continuous_subtype_val.comp ((condExpL2 V ℝ (F.le z)).continuous.comp hxc)
  have hym (r : Level) : StronglyMeasurable (y r) :=
    stronglyMeasurable_filtration_projection Pc F (x r)
  obtain ⟨J₀, hJ₀m, hJ₀⟩ := measurable_lp_sections P (Function.uncurry y)
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hyc hym)
  let J (u : Level × Level × Ω) := J₀ ((u.2.1, u.1), u.2.2)
  refine ⟨J, hJ₀m.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd), ?_⟩
  intro z r
  exact (hJ₀ (r, z)).trans ((hmem r).condExpL2_ae_eq_condExp (F.le z))

private def capCovariance {n : ℕ} (v : Field n) : Field n :=
  (2 / max 2 ‖v‖ : ℝ) • v

private theorem continuous_capCovariance {n : ℕ} : Continuous (capCovariance (n := n)) := by
  unfold capCovariance
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun v => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left 2 ‖v‖)))).smul continuous_id

private theorem norm_capCovariance {n : ℕ} (v : Field n) : ‖capCovariance v‖ ≤ 2 := by
  have hm : 0 < max 2 ‖v‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc : 0 ≤ (2 : ℝ) / max 2 ‖v‖ := div_nonneg (by norm_num) hm.le
  rw [capCovariance, norm_smul, Real.norm_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc).trans_eq
    (div_mul_cancel₀ _ hm.ne')

private theorem capCovariance_eq {n : ℕ} {v : Field n} (hv : ‖v‖ ≤ 2) :
    capCovariance v = v := by simp [capCovariance, max_eq_left hv]

private theorem elapsedMeasure_ae_le (a b : Level) :
    ∀ᵐ q ∂elapsedMeasure a b, a ≤ q := by
  unfold elapsedMeasure
  apply (ae_map_iff continuous_projIcc.measurable.aemeasurable measurableSet_Ici).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 :=
    ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩
  change (a : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ)
  rw [projIcc_of_mem _ h01]
  exact hr.1

private theorem free_tail_mass (D : Trial) (q : Level) :
    (freeMeasure D).real (Ioi q) = 1 - cdf D q := by
  have hm := QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ D.profile.property
  have hz : zeroOverlap ∉ Ioi q := not_lt_of_ge q.property.1
  have he := congrArg (fun μ : Measure Level => μ (Ioi q)) hm
  rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
    Set.indicator_of_notMem hz, smul_zero, zero_add] at he
  have hsum := measureReal_add_measureReal_compl
    (μ := (D.profile.val : Measure Level)) (s := Iic q) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at hsum
  change cdf D q + (D.profile.val : Measure Level).real (Ioi q) = 1 at hsum
  rw [show (freeMeasure D).real (Ioi q) = (D.profile.val : Measure Level).real (Ioi q) from
    congrArg ENNReal.toReal he]
  linarith

private theorem norm_weighted_covariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (a b : Level)
    {C : Level × Ω → Field D.N} {J : Level × Level × Ω → Field D.N}
    {B : Level × Ω → ℝ} (hCm : Measurable C) (hJm : Measurable J) (hBm : Measurable B)
    (hC : ∀ z, a ≤ z → ∀ᵐ ω ∂P, ‖C (z, ω)‖ ≤ B (z, ω))
    (hJ : ∀ z, a ≤ z → ∀ r, z < r → ∀ᵐ ω ∂P, ‖J (z, r, ω)‖ ≤ B (z, ω)) :
    ∀ᵐ u ∂(elapsedMeasure a b).prod P,
      ‖cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D‖ ≤ B u := by
  let T (u : Level × Ω) := ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hmT : Measurable T := by
    let G (v : (Level × Ω) × Level) : Field D.N :=
      if v.1.1 < v.2 then J (v.1.1, v.2, v.1.2) else 0
    have hm : Measurable G := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
      (hJm.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
      measurable_const
    have he (u : Level × Ω) : T u = ∫ r, G (u, r) ∂freeMeasure D := by
      dsimp only [T]
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [show T = (fun u => ∫ r, G (u, r) ∂freeMeasure D) from funext he]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hcdf : Measurable (fun u : Level × Ω => cdf D u.1) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp
      (measurable_subtype_coe.comp measurable_fst)
  change ∀ᵐ u ∂(elapsedMeasure a b).prod P, ‖cdf D u.1 • C u + T u‖ ≤ B u
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_le ((hcdf.smul hCm).add hmT).norm hBm)).2 ?_
  filter_upwards [elapsedMeasure_ae_le a b] with z hz
  have hJb : ∀ᵐ ω ∂P, ∀ᵐ r ∂(freeMeasure D).restrict (Ioi z),
      ‖J (z, r, ω)‖ ≤ B (z, ω) := by
    have hleft : Measurable (fun u : Level × Ω => ‖J (z, u.1, u.2)‖) :=
      (hJm.comp ((measurable_const (a := z)).prodMk measurable_id)).norm
    have hright : Measurable (fun u : Level × Ω => B (z, u.2)) :=
      hBm.comp ((measurable_const (a := z)).prodMk measurable_snd)
    refine (Measure.ae_ae_comm (μ := (freeMeasure D).restrict (Ioi z)) (ν := P)
      (p := fun r ω => ‖J (z, r, ω)‖ ≤ B (z, ω)) (measurableSet_le hleft hright)).1 ?_
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) (measurableSet_Ioi (a := z))] with r hr
    exact hJ z hz r hr
  filter_upwards [hC z hz, hJb] with ω hc hj
  have htail := norm_integral_le_of_norm_le_const hj
  rw [measureReal_restrict_apply_univ, free_tail_mass] at htail
  have hcdf0 : 0 ≤ cdf D z := Paper.parisiCDF_nonneg D.profile.val z
  calc
    _ ≤ ‖cdf D z • C (z, ω)‖ + ‖T (z, ω)‖ := norm_add_le _ _
    _ ≤ cdf D z * B (z, ω) + B (z, ω) * (1 - cdf D z) := by
      rw [norm_smul, Real.norm_of_nonneg hcdf0]
      exact add_le_add (mul_le_mul_of_nonneg_left hc hcdf0) htail
    _ = _ := by ring

private theorem strict_future_covariance_versions {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (h : RestartInnovationPredictableInnovationStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (X : ElapsedExperiment D Ω) (a b : Level) (hab : a < b) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E)
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N) (hζ : X.HasEventInnovation a E p ζ) :
    ∃ (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N),
      Measurable C ∧ Measurable J ∧ (∀ u, ‖C u‖ ≤ 2) ∧ (∀ u, ‖J u‖ ≤ 2) ∧
      (∀ z, a ≤ z → ∀ i, (fun ω => C (z, ω) i) =ᵐ[(X.law : Measure Ω)]
        X.eventCovariance a z E i) ∧
      (∀ z r, a ≤ z → z < r → ∀ i, (fun ω => J (z, r, ω) i) =ᵐ[(X.law : Measure Ω)]
        X.project a z (X.eventCovariance a r E i)) ∧
      (∀ᵐ u ∂(elapsedMeasure a b).prod (X.law : Measure Ω),
        ‖cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D‖ ≤ 2 * p u.1 u.2) := by
  classical
  have ha : a < 1 := lt_of_lt_of_le hab (show b ≤ (1 : Level) from b.property.2)
  let P := (X.law : Measure Ω)
  let Pc : Measure (NullMeasurableSpace Ω P) := P.completion
  have : IsFiniteMeasure Pc := ⟨show P univ < ∞ from measure_lt_top P _⟩
  obtain ⟨hp, hpc, F, hF, _, _, _, _, hpM, _, _⟩ := hζ
  have hFq (q : Level) (hq : a ≤ q) : F q = X.past a q := by simpa [max_eq_right hq] using hF q
  have hFle (q : Level) (hq : a ≤ q) :
      X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := P) :=
    hFq q hq ▸ F.le q
  obtain ⟨C₀, hC₀m, hC₀c, hC₀⟩ :=
    current_covariance_version h hn hρ X a ha hX E hE hFle
  let f := X.eventIndicator E
  let v := normalizedSpin X
  let g (q : Level) := conditionalCovariance
    (m := NullMeasurableSpace.instMeasurableSpace (μ := P)) Pc (F q) f v
  have hg (q : Level) (hq : a ≤ q) :
      Integrable (g q) Pc ∧ (∀ᵐ ω ∂P, ‖g q ω‖ ≤ 2 * X.project a q f ω) ∧
      ∀ i, (fun ω => g q ω i) =ᵐ[P] X.eventCovariance a q E i := by
    simpa only [g, Pc, f, v, hFq q hq] using covariance_vector_sections X a q hX E hE
  have hCg₀ (q : Level) (hq : a ≤ q) : (fun ω => C₀ (q, ω)) =ᵐ[P] g q := by
    filter_upwards [ae_all_iff.mpr (hC₀ q hq), ae_all_iff.mpr (hg q hq).2.2] with ω h₀ h₁
    ext i
    exact (h₀ i).trans (h₁ i).symm
  have hf1 : ∀ᵐ ω ∂Pc, |f ω| ≤ 1 := .of_forall fun ω => by
    cases he : E ω (X.sample ω).2 <;> simp [f, ElapsedExperiment.eventIndicator, he]
  let C := capCovariance ∘ C₀
  have hCm : Measurable C := continuous_capCovariance.measurable.comp hC₀m
  have hCg (q : Level) (hq : a ≤ q) : (fun ω => C (q, ω)) =ᵐ[P] g q := by
    have hh : ∀ᵐ ω ∂P, |X.project a q f ω| ≤ 1 :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (m := X.past a q) hf1
    filter_upwards [hCg₀ q hq, (hg q hq).2.1, hh] with ω he hb hp₁
    change ‖g q ω‖ ≤ 2 * X.project a q f ω at hb
    have hb' : ‖g q ω‖ ≤ 2 := by linarith [le_abs_self (X.project a q f ω)]
    change capCovariance (C₀ (q, ω)) = _
    rw [he, capCovariance_eq hb']
  obtain ⟨J₀, hJ₀m, hJ₀⟩ := future_projection_version P F C hCm
    (fun ω => continuous_capCovariance.comp (hC₀c ω)) 2 (fun u => norm_capCovariance _)
  let J := capCovariance ∘ J₀
  have hJm : Measurable J := continuous_capCovariance.measurable.comp hJ₀m
  have hJ (z r : Level) : (fun ω => J (z, r, ω)) =ᵐ[P] Pc[(fun ω => C (r, ω)) | F z] := by
    have hb : ∀ᵐ ω ∂Pc, ‖Pc[(fun ω => C (r, ω)) | F z] ω‖ ≤ 2 :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall fun _ => norm_capCovariance _)
    filter_upwards [hJ₀ z r, hb] with ω hω hh
    change capCovariance (J₀ (z, r, ω)) = _
    exact (congrArg capCovariance hω).trans (capCovariance_eq hh)
  have hJg (z r : Level) (hz : a ≤ z) (hzr : z < r) :
      (fun ω => J (z, r, ω)) =ᵐ[P] Pc[g r | F z] :=
    (hJ z r).trans (condExp_congr_ae (hCg r (hz.trans hzr.le)))
  have hCeq (q : Level) (hq : a ≤ q) (i : Fin D.N) :
      (fun ω => C (q, ω) i) =ᵐ[P] X.eventCovariance a q E i :=
    ((hCg q hq).fun_comp (fun v : Field D.N => v i)).trans ((hg q hq).2.2 i)
  have hJeq (z r : Level) (hz : a ≤ z) (hzr : z < r) (i : Fin D.N) :
      (fun ω => J (z, r, ω) i) =ᵐ[P] X.project a z (X.eventCovariance a r E i) := by
    let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
    have hL := L.comp_condExp_comm (m := F z) (hg r (hz.trans hzr.le)).1
    exact ((hJg z r hz hzr).fun_comp L).trans (hL.trans (by
      rw [hFq z hz]
      exact condExp_congr_ae ((hg r (hz.trans hzr.le)).2.2 i)))
  obtain ⟨p₀, hp₀m, hp₀⟩ := measurable_path_version P p
    (fun q => ((hpM.stronglyAdapted q).mono (F.le q)).measurable) hpc
  let B (u : Level × Ω) := 2 * p₀ u.2 u.1
  have hBm : Measurable B := (measurable_uncurry_of_continuous_of_measurable
    (fun ω => (p₀ ω).continuous) (fun q => (ContinuousMap.measurable_eval q).comp hp₀m)).const_mul 2
  have hB (q : Level) (hq : a ≤ q) :
      (fun ω => B (q, ω)) =ᵐ[P] fun ω => 2 * X.project a q f ω := by
    filter_upwards [hp₀, hp q hq] with ω h₀ h₁
    change 2 * p₀ ω q = _
    rw [h₀ q, h₁]
  have hCb (q : Level) (hq : a ≤ q) : ∀ᵐ ω ∂P, ‖C (q, ω)‖ ≤ B (q, ω) := by
    filter_upwards [hCg q hq, hB q hq, (hg q hq).2.1] with ω hc hb hgω
    rw [hc, hb]
    exact hgω
  have hJb (z : Level) (hz : a ≤ z) (r : Level) (hzr : z < r) :
      ∀ᵐ ω ∂P, ‖J (z, r, ω)‖ ≤ B (z, ω) := by
    let H := fun ω : NullMeasurableSpace Ω P => Pc[f | F r] ω
    have he : ∀ᵐ ω ∂Pc, ‖g r ω‖ ≤ 2 * H ω := by
      simp only [H, hFq r (hz.trans hzr.le)]
      exact (hg r (hz.trans hzr.le)).2.1
    have hmono := condExp_mono (m := F z) (hg r (hz.trans hzr.le)).1.norm
      (integrable_condExp.const_mul (2 : ℝ)) he
    have hmul := condExp_smul (μ := Pc) (2 : ℝ) H (F z)
    have htw := condExp_condExp_of_le (α := NullMeasurableSpace Ω P)
      (μ := Pc) (f := fun ω => f ω) (F.mono hzr.le) (F.le r)
    have hb := hB z hz
    filter_upwards [hJg z r hz hzr, norm_condExp_le (m := F z) (μ := Pc) (g r),
      hmono, hmul, htw, hb] with ω hj hnω hm hmul htw hb
    rw [hj, hb]
    refine hnω.trans (hm.trans_eq (hmul.trans ?_))
    change 2 * Pc[H | F z] ω = 2 * X.project a z f ω
    apply congrArg (2 * ·)
    refine htw.trans ?_
    rw [hFq z hz]
    rfl
  refine ⟨C, J, hCm, hJm, fun _ => norm_capCovariance _, fun _ => norm_capCovariance _, hCeq, hJeq, ?_⟩
  filter_upwards [norm_weighted_covariance P a b hCm hJm hBm hCb hJb,
    (Measure.quasiMeasurePreserving_snd (μ := elapsedMeasure a b) (ν := P)).ae hp₀] with u hu h₀
  simpa only [B, h₀ u.1] using hu

theorem restartInnovationStrictFutureTailV2_of_deps :
    RestartInnovationPredictableInnovationStatement → RestartStrictFutureCoefficientV2Statement →
      RestartInnovationStrictFutureTailStatement := by
  intro hPredictable hCoefficient D hN hρ Ω _ X a b hab hX E hE p ζ hζ
  obtain ⟨C, J, hCm, hJm, hCb, hJb, hC, hJ, hnorm⟩ :=
    strict_future_covariance_versions hPredictable hN hρ X a b hab hX E hE p ζ hζ
  refine ⟨C, J, hCm, hJm, hC, hJ, ?_⟩
  have hi := hCoefficient D hN hρ Ω X a b hab hX E hE p ζ hζ C J hCm hJm hCb hJb hC hJ
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  filter_upwards [hi, hnorm] with u hu hn
  constructor
  · intro i
    let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
    have hm : Measurable (fun r => J (u.1, r, u.2)) :=
      hJm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hj : IntegrableOn (fun r => J (u.1, r, u.2)) (Ioi u.1) (freeMeasure D) :=
      (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun r => hJb (u.1, r, u.2))
    have hcomm := L.integral_comp_comm hj
    change (∫ r in Ioi u.1, J (u.1, r, u.2) i ∂freeMeasure D) =
      (∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D) i at hcomm
    rw [hcomm, hu]
    rfl
  · rw [hu, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (clockMass D.N D.β D.ρ) * (2 * p u.1 u.2) :=
        mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
      _ = _ := by ring

end SKUpper
