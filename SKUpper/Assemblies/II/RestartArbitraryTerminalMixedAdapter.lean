module
public import SKUpper.Statements.II.RestartInnovationConstantV3
public import SKUpper.Assemblies.II.RestartArbitraryActualMixed
public import SKUpper.Assemblies.II.RestartActualScoreProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 1400000

theorem actual_terminal_mixed_eq_physical_prediction {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hρ : 0 < D.ρ) (selected : Configuration D.N → Bool)
    {F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))}
    {p : Level → Ω → ℝ} {ζ : Level → Ω → Field D.N}
    (hBrown : RestartConstantEventBrownianOn X a F)
    (hc : RestartConstantEventCandidateOn X a (fun _ => selected) F p ζ)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[restartRawPast X a s] A) (i : Fin D.N) :
    let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
    let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d q (X.sample ω)
    (∫ ω in A, (X.innovation a t ω i - X.innovation a s ω i) *
      X.eventIndicator (fun _ => selected) ω ∂(X.law : Measure Ω)) =
    ∫ ω in A, (X.innovation a t ω i - X.innovation a s ω i) * p₀ t ω ∂(X.law : Measure Ω) := by
  intro d p₀
  let P : Measure Ω := X.law
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  let Y : Ω → ℝ := X.eventIndicator (fun _ => selected)
  let Li : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
  let W (ω : Ω) := X.innovation a t ω i - X.innovation a s ω i
  let Ac : Set Ωc := A
  let Z : Ωc → ℝ := Ac.indicator (fun ω : Ωc => W ω)
  have hat := has.trans hst
  have hA₀ := restartRawPast_le_ambient X a s hX _ hA
  have hAs : MeasurableSet[F s] (A : Set Ωc) := by
    rw [hBrown.filtration_eq s, max_eq_right has]
    exact restartRawPast_le_actualPast X a s _ hA
  have hAt : MeasurableSet[F t] (A : Set Ωc) := F.mono hst _ hAs
  have hW (q r : Level) (haq : a ≤ q) (hqr : q ≤ r) :=
    (hBrown.increments q r haq hqr).1
  have hW₂ : MemLp (fun ω : Ωc => W ω) 2 Q :=
    (innovation_coord_memLp_two X a hW t i).sub (innovation_coord_memLp_two X a hW s i)
  have hZ₂ : MemLp Z 2 Q := hW₂.indicator (F.le t A hAt)
  have hWF : StronglyMeasurable[F t] (fun ω : Ωc => W ω) :=
    Li.continuous.comp_stronglyMeasurable
      ((hBrown.adapted t).sub ((hBrown.adapted s).mono (F.mono hst)))
  have hZF : StronglyMeasurable[F t] Z := hWF.indicator hAt
  have hY₂ : MemLp (fun ω : Ωc => Y ω) 2 Q := hc.event_memLp
  have hPull := condExp_mul_of_stronglyMeasurable_left hZF
    (hZ₂.integrable_mul hY₂) (hY₂.integrable (by norm_num))
  have hproj : (fun ω : Ωc => p₀ t ω) =ᵐ[Q] Q[(fun ω : Ωc => Y ω) | F t] := by
    rw [hBrown.filtration_eq t, max_eq_right hat]
    exact physicalRestartSpinMean_project X a hX hρ d t hat
  have hprod :
      (∫ ω in A, W ω * Y ω ∂Q) = ∫ ω in A, W ω * p₀ t ω ∂Q := by
    have hTest (φ : Ωc → ℝ) : (fun ω => Z ω * φ ω) =
        Ac.indicator (fun ω => W ω * φ ω) := by
      funext ω
      by_cases hω : ω ∈ Ac
      · simp only [Z, indicator_of_mem hω]
      · simp only [Z, indicator_of_notMem hω, zero_mul]
    have hAc : @MeasurableSet Ωc (NullMeasurableSpace.instMeasurableSpace (μ := P)) Ac := F.le t A hAt
    calc
      (∫ ω : Ωc in Ac, W ω * Y ω ∂Q) = ∫ ω, Z ω * Y ω ∂Q := by
        rw [hTest (fun ω : Ωc => Y ω), integral_indicator hAc]
      _ = ∫ ω, Q[(fun ω => Z ω * Y ω) | F t] ω ∂Q :=
        (integral_condExp (F.le t)).symm
      _ = ∫ ω, Z ω * Q[(fun ω : Ωc => Y ω) | F t] ω ∂Q := integral_congr_ae hPull
      _ = ∫ ω, Z ω * p₀ t ω ∂Q :=
        integral_congr_ae (hproj.symm.mono (fun ω hw => congrArg (Z ω * ·) hw))
      _ = ∫ ω : Ωc in Ac, W ω * p₀ t ω ∂Q := by
        rw [hTest (fun ω : Ωc => p₀ t ω), integral_indicator hAc]
  have hYm : Measurable Y := (measurable_of_finite d).comp hX.1.snd
  obtain ⟨hpm, _, _, _⟩ := physicalRestartSpinMean_martingale X a hX hρ F hBrown.filtration_eq d
  have hpt : Measurable (p₀ t) := by
    have hh := hpm.comp (measurable_prodMk_left (x := t))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, max_eq_right hat, p₀] using hh
  have hWm (q : Level) : Measurable (fun ω => X.innovation a q ω i) :=
    Li.continuous.measurable.comp
      (((measurable_disorderVectorBrownian _).comp hX.1.fst).sub
        ((measurable_disorderVectorBrownian _).comp hX.1.fst))
  have hw : Measurable W := (hWm t).sub (hWm s)
  exact (restart_setIntegral_completed_eq_raw P hA₀ _ (hw.mul hYm)).symm.trans
    (hprod.trans (restart_setIntegral_completed_eq_raw P hA₀ _ (hw.mul hpt)))

private theorem elapsed_rectangle_clock_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P]
    {a s t : Level} (has : a ≤ s) (hst : s ≤ t) (A : Set Ω) :
    ((elapsedMeasure a t).prod P).restrict (Ioc s t ×ˢ A) =
      ((elapsedMeasure a 1).prod P).restrict (Ioc s t ×ˢ A) := by
  have hc : (elapsedMeasure a t).restrict (Ioc s t) =
      (elapsedMeasure a 1).restrict (Ioc s t) :=
    (map_native_clock_crop has hst le_rfl).symm.trans (map_native_clock_crop has hst t.property.2)
  have hFin (b : Level) : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (elapsedMeasure a t) := hFin t
  let : IsFiniteMeasure (elapsedMeasure a 1) := hFin 1
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, hc]

theorem restartConstantEvent_terminalMixed_of_coefficient_agreement {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hρ : 0 < D.ρ) {k : ℕ} (scheme : RSBScheme k)
    (hν : Paper.parisiSchemeMeasure scheme = D.profile.val)
    (selected : Configuration D.N → Bool)
    {F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))}
    {p : Level → Ω → ℝ} {ζ : Level → Ω → Field D.N}
    (hBrown : RestartConstantEventBrownianOn X a F)
    (hc : RestartConstantEventCandidateOn X a (fun _ => selected) F p ζ)
    (hζ : ∀ᵐ u : Level × NullMeasurableSpace Ω (X.law : Measure Ω)
      ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion,
        ζ u.1 u.2 = (@finiteSquareActualCoefficient D Ω m X a k scheme selected) u.1 u.2)
    (s t : Level) (has : a ≤ s) (hst : s ≤ t) (A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)))
    (hA : MeasurableSet[F s] A) (i : Fin D.N) :
    (∫ ω in A, (X.innovation a t ω i - X.innovation a s ω i) *
      X.eventIndicator (fun _ => selected) ω ∂(X.law : Measure Ω).completion) =
    ∫ z in Ioc s t ×ˢ A, ζ z.1 z.2 i ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion := by
  let P : Measure Ω := X.law
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  let ζ₀ := finiteSquareActualCoefficient X a scheme selected
  let f (u : Level × Ω) := ζ₀ u.1 u.2 i
  let E : Ω → Configuration D.N → Bool := fun _ => selected
  let Y (q : Level) (ω : Ω) := vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) ((max a q : Level):ℝ).toNNReal (X.sample ω).1
  let g (ω : Ω) := (X.sample ω).1.1
  obtain ⟨hY, hYC⟩ := finiteMixed_actual_state_data X a hX
  obtain ⟨hf, hfi⟩ := finiteSchemeCoordinate_data P scheme D.β (oldTime D) g
    hX.1.fst.fst selected Y hY hYC a t i
  have hId : @Measurable Ωc Ω
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) m (fun ω => ω) :=
    fun _ hU => hU.nullMeasurableSet
  obtain ⟨_, hfic⟩ := finiteSchemeCoordinate_data Q scheme D.β (oldTime D)
    (fun ω : Ωc => g ω) (hX.1.fst.fst.comp hId) selected
    (fun q => fun ω : Ωc => Y q ω) (fun q => (hY q).comp hId) (fun ω => hYC ω) a t i
  have hW (q r : Level) (haq : a ≤ q) (hqr : q ≤ r) :=
    (hBrown.increments q r haq hqr).1
  have hA' : MeasurableSet[X.past a s] A := by
    have hAs := hA
    rw [hBrown.filtration_eq s, max_eq_right has] at hAs
    exact hAs
  have hTest (q : Level) (haq : a ≤ q) (hqt : q ≤ t) (B : Set Ω)
      (hB : MeasurableSet[restartRawPast X a q] B) :
      (∫ ω in B, (X.innovation a t ω i - X.innovation a q ω i) * X.eventIndicator E ω ∂P) =
        ∫ u in Ioc q t ×ˢ B, f u ∂((elapsedMeasure a t).prod P) := by
    have h := actual_terminal_mixed_eq_physical_prediction X a hX hρ selected hBrown hc
      haq hqt hB i
    have h₂ := finiteRestartMixed_actual_raw_rectangle X a hX hρ scheme hν selected q t
      haq hqt hW hB i
    refine h.trans (h₂.trans ?_)
    exact congrArg (fun μ : Measure (Level × Ω) => ∫ u, f u ∂μ)
      (elapsed_rectangle_clock_eq P haq hqt B).symm
  have he : X.Event E := fun _ => measurable_const
  have h := restart_physical_rectangle_of_raw X a t hX E he i hW f hf hfi hfic hTest has hst hA'
  have heq :
      (∫ u in Ioc s t ×ˢ A, f (u.1,u.2) ∂((elapsedMeasure a t).prod Q)) =
        ∫ u in Ioc s t ×ˢ A, f (u.1,u.2) ∂((elapsedMeasure a 1).prod Q) :=
    congrArg (fun μ : Measure (Level × Ωc) => ∫ u, f (u.1,u.2) ∂μ)
      (elapsed_rectangle_clock_eq Q has hst A)
  refine h.trans (heq.trans ?_)
  exact integral_congr_ae (ae_restrict_of_ae
    (hζ.mono fun u hu => congrArg (fun y : Field D.N => y i) hu.symm))

end SKUpper
