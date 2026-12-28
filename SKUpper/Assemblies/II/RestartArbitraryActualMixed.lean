module
public import SKUpper.Assemblies.II.RestartNativeSchemeMixed
public import SKUpper.Assemblies.II.RestartArbitrarySquareFiber
public import SKUpper.Assemblies.II.RestartFiberInnovation
public import SKUpper.Assemblies.II.RestartActualFiberTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal BigOperators Topology

namespace SKUpper

set_option maxHeartbeats 1400000

theorem finiteSchemeCoordinate_data {Ω : Type} {n k : ℕ} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (s : RSBScheme k) (β t : ℝ)
    (g : Ω → Couplings n × ℝ) (hg : Measurable g) (selected : Configuration n → Bool)
    (Y : Level → Ω → Field n) (hY : ∀ q, Measurable (Y q))
    (hC : ∀ ω, Continuous (fun q => Y q ω)) (a b : Level) (i : Fin n) :
    let f (z : Level × Ω) := finiteSchemeRestartPredictableCoefficient s β t g selected Y z.1 z.2 i
    Measurable f ∧ Integrable f ((elapsedMeasure a b).prod P) := by
  intro f
  let F := Filtration.const Level m le_rfl
  have hYA : StronglyAdapted F Y := fun q => (hY q).stronglyMeasurable
  have hPred := stronglyPredictable_finiteSchemeRestartPredictableCoefficient
    F s β t g selected hg Y hYA hC
  have hle : F.predictable ≤ (inferInstance : MeasurableSpace (Level × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun _ hA => (measurableSet_singleton _).prod (F.le ⊥ _ hA))
      (fun q _ hA => measurableSet_Ioi.prod (F.le q _ hA))
  have hLp := memLp_finiteSchemeRestartPredictableCoefficient F P s β t g selected hg Y hYA hC a b
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  let L : Field n →L[ℝ] ℝ := PiLp.proj _ _ i
  exact ⟨L.continuous.measurable.comp (hPred.measurable.mono hle le_rfl),
    (L.comp_memLp' hLp).integrable (by norm_num)⟩

theorem finiteMixed_actual_state_data {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) :
    let Y := fun (q : Level) (ω : Ω) =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        ((max a q : Level):ℝ).toNNReal (X.sample ω).1
    (∀ q, Measurable (Y q)) ∧ (∀ ω, Continuous (fun q => Y q ω)) := by
  intro Y
  refine ⟨fun q => ?_, fun ω => ?_⟩
  · let r := ((max a q : Level):ℝ).toNNReal
    exact (((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) r).measurable).mono
      ((vectorBrownianFiltration D.N).le r) le_rfl).comp hX.1.fst
  · exact (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (X.sample ω).1).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.comp (continuous_const.max continuous_id)))

theorem finiteRestartMixed_actual_raw_rectangle {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hρ : 0 < D.ρ) {k : ℕ} (scheme : RSBScheme k)
    (hν : Paper.parisiSchemeMeasure scheme = D.profile.val)
    (selected : Configuration D.N → Bool) (s t : Level) (has : a ≤ s) (hst : s ≤ t)
    (hW : ∀ q r : Level, a ≤ q → q ≤ r →
      HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
        (X.law : Measure Ω).completion)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a s] A) (i : Fin D.N) :
    let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
    let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d q (X.sample ω)
    let ζ₀ := finiteSquareActualCoefficient X a scheme selected
    (∫ ω in A, (X.innovation a t ω i - X.innovation a s ω i) * p₀ t ω
      ∂(X.law : Measure Ω)) =
      ∫ z in Ioc s t ×ˢ A, ζ₀ z.1 z.2 i ∂(elapsedMeasure a 1).prod (X.law : Measure Ω) := by
  intro d p₀ ζ₀
  let P : Measure Ω := X.law
  let W := VectorWienerPath D.N
  let S := Ω × W
  let mW : MeasurableSpace W := inferInstance
  let mS := X.entry.prod mW
  let : MeasurableSpace S := mS
  let clock := elapsedMeasure a 1
  let : IsFiniteMeasure clock := by
    unfold clock elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a:ℝ) ((1 : Level):ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (elapsedMeasure a t) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (t : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  let g (z : S) := (X.restartEnteringState a z.1).1
  let Y := finiteSquareFiberState X a
  let V := X.stoppedWiener a
  let M (q : Level) (z : S) := ∫ σ, d σ ∂pinRestartSpin D (g z) q (Y q z)
  let B (q : Level) (z : S) := vectorContinuousNoise z.2 ((q : ℝ) - (a : ℝ)) i
  let e (u : Level × S) := finiteSchemeRestartPredictableCoefficient scheme
    D.β (oldTime D) g selected Y u.1 u.2 i
  let f (z : S) := (B t z - B s z) * M t z
  let h (z : S) := ∫ r in Ioc s t, e (r,z) ∂clock
  let C (u : Level × Ω) := ζ₀ u.1 u.2 i
  have hat := has.trans hst
  have hd (σ : Configuration D.N) : ‖d σ‖ ≤ 1 := by dsimp [d]; split <;> norm_num
  have hV : Measurable V := (measurable_stopRestartWienerPath (elapsedWienerHorizon a)).comp
    ((measurable_vectorFutureBrownianPath _).comp hX.1.fst)
  have hpair : Measurable[m, mS] (fun ω => (ω,V ω)) :=
    ((@measurable_id Ω X.entry).mono hX.2.2.2.1 le_rfl).prodMk hV
  have hg : Measurable g := (measurable_restartEnteringState X a hX).fst.comp
    (@measurable_fst Ω W X.entry mW)
  have hY (q : Level) : Measurable (Y q) := finiteSquareFiberState_measurable X a hX q
  have hYc (z : S) : Continuous (fun q => Y q z) := finiteSquareFiberState_path_continuous X a z
  have he : Measurable e :=
    (finiteSchemeCoordinate_data (0 : Measure S) scheme D.β (oldTime D) g hg
      selected Y hY hYc a 1 i).1
  have hM (q : Level) : Measurable (M q) := by
    let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
    exact ((measurable_of_finite d).stronglyMeasurable.integral_kernel (κ := K)).measurable.comp
      (hg.prodMk (hY q))
  let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
  have hB (q : Level) : Measurable (B q) := L.continuous.measurable.comp
    (continuous_vectorContinuousNoise.measurable.comp (measurable_const.prodMk measurable_snd))
  have hf : Measurable f := ((hB t).sub (hB s)).mul (hM t)
  have hh : Measurable h :=
    ((he.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := clock.restrict (Ioc s t))).measurable
  have hMB (q : Level) (z : S) : ‖M q z‖ ≤ 1 := by
    let K := pinRestartSpin D (g z) q (Y q z)
    have : IsProbabilityMeasure K := by unfold K pinRestartSpin; infer_instance
    simpa only [M, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K) (.of_forall hd)
  have hfI : Integrable (fun ω => f (ω,V ω)) P := by
    have hmW (q : Level) : Measurable (fun ω => X.innovation a q ω i) :=
      L.continuous.measurable.comp
        (((measurable_disorderVectorBrownian _).comp hX.1.fst).sub
          ((measurable_disorderVectorBrownian _).comp hX.1.fst))
    have hL₂ (q : Level) : MemLp (fun ω => X.innovation a q ω i) 2 P :=
      memLp_raw_of_completion P _ (hmW q) (innovation_coord_memLp_two X a hW q i)
    have hp₂ : MemLp (fun ω => M t (ω,V ω)) 2 P :=
      MemLp.of_bound ((hM t).comp hpair).aestronglyMeasurable 1
        (.of_forall fun ω => hMB t (ω,V ω))
    have hz := ((hL₂ t).sub (hL₂ s)).integrable_mul hp₂
    simpa only [f, B, V, Pi.mul_def, Pi.sub_def, fiberInnovation_eq_actual X has,
      fiberInnovation_eq_actual X hat] using hz
  obtain ⟨hYA, hYCA⟩ := finiteMixed_actual_state_data X a hX
  have hCi : Integrable C (clock.prod P) :=
    (finiteSchemeCoordinate_data P scheme D.β (oldTime D) _
      (hX.1.fst.fst) selected _ hYA hYCA a 1 i).2
  have heq (q : Level) (haq : a ≤ q) (ω : Ω) : e (q,(ω,V ω)) = C (q,ω) := by
    unfold e C ζ₀ finiteSquareActualCoefficient
    let Y₀ (r : Level) (z : S) := vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) ((max a r : Level):ℝ).toNNReal (X.sample z.1).1
    have hv : Y q (ω,V ω) = Y₀ q (ω,V ω) := by
      dsimp only [Y, V, Y₀]
      rw [max_eq_right haq]
      exact finiteSquareFiberState_eq_actual X haq ω
    rw [finiteSchemeCoefficient_congr_state scheme D.β (oldTime D) g selected Y Y₀ q (ω,V ω) hv]
    rfl
  have heqH (ω : Ω) : h (ω,V ω) = ∫ r in Ioc s t, C (r,ω) ∂clock :=
    setIntegral_congr_fun measurableSet_Ioc
      (fun r hr => heq r (has.trans (show s < r from hr.1).le) ω)
  have hhI : Integrable (fun ω => h (ω,V ω)) P := by
    simp_rw [heqH]
    exact (hCi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integral_prod_right
  have hNative (z : Ω) (A₀ : Set (VectorDisorderBrownianSample D.N))
      (hA₀ : MeasurableSet[vectorBrownianFiltration D.N (((s:ℝ)-(a:ℝ)).toNNReal)] A₀) :
      let V₀ (w : VectorDisorderBrownianSample D.N) :=
        stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2)
      (∫ w in A₀, f (z,V₀ w) ∂vectorDisorderBrownianMeasure D.N) =
        ∫ w in A₀, h (z,V₀ w) ∂vectorDisorderBrownianMeasure D.N := by
    intro V₀
    let p := (X.restartEnteringState a z).1
    let x := (X.restartEnteringState a z).2
    let P₀ := vectorDisorderBrownianMeasure D.N
    let Y₀ (q : Level) := vectorRestartState (Paper.parisiSchemeMeasure scheme) D.β
      (oldTime D) (oldTimeBound D) a p x ((q : ℝ) - (a : ℝ)).toNNReal
    let F₀ := nativeSchemePhysicalMixedScore scheme D.β (oldTime D) (oldTimeBound D) a p x selected i
    let M₀ := nativeRestartSpinPrediction (Paper.parisiSchemeMeasure scheme) D.β
      (oldTime D) (oldTimeBound D) a p x d
    have hY₀ (q : Level) : Measurable (Y₀ q) :=
      (((stronglyAdapted_vectorRestartState _ _ _ _ a p x) _).mono
        ((vectorBrownianFiltration D.N).le _)).measurable
    have hCY₀ (w : VectorDisorderBrownianSample D.N) : Continuous (fun q => Y₀ q w) :=
      (continuous_vectorRestartState _ _ _ _ a p x w).comp
        (continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const))
    obtain ⟨hF₀, hF₀i⟩ := finiteSchemeCoordinate_data P₀ scheme D.β (oldTime D)
      (fun _ => p) measurable_const selected Y₀ hY₀ hCY₀ a t i
    have hM₀ (q : Level) (haq : a ≤ q) (w : VectorDisorderBrownianSample D.N) :
        M q (z,V₀ w) = M₀ q w := by
      dsimp only [M, g, Y, V₀, M₀, nativeRestartSpinPrediction]
      rw [finiteSquareFiberState_eq_native X haq z w]
      simp only [finiteRestartSquareState, hν, p, x, pinRestartSpin]
    have heN (q : Level) (haq : a ≤ q) (w : VectorDisorderBrownianSample D.N) :
        e (q,(z,V₀ w)) = F₀ (q,w) := by
      let Y₁ (r : Level) (_ : S) := Y₀ r w
      have hv : Y q (z,V₀ w) = Y₁ q (z,V₀ w) := by
        change finiteSquareFiberState X a q (z,V₀ w) = Y₀ q w
        rw [finiteSquareFiberState_eq_native X haq z w]
        simp only [Y₀, finiteRestartSquareState, hν, p, x]
      unfold e
      rw [finiteSchemeCoefficient_congr_state scheme D.β (oldTime D) g selected Y Y₁ q (z,V₀ w) hv]
      rfl
    have heR (w : VectorDisorderBrownianSample D.N) :
        h (z,V₀ w) = ∫ r in Ioc s t, F₀ (r,w) ∂clock :=
      setIntegral_congr_fun measurableSet_Ioc
        (fun r hr => heN r (has.trans (show s < r from hr.1).le) w)
    have hT : oldTime D < 1 := by unfold oldTime; linarith
    have hn := nativeScheme_terminal_pairing_exact D.positiveSize scheme D.β (oldTime D)
      D.positiveBeta.ne' hT a p x selected i s t has hst hA₀ hF₀ hF₀i
    have hc : (elapsedMeasure a t).restrict (Ioc s t) = clock.restrict (Ioc s t) :=
      (map_native_clock_crop has hst (le_refl t)).symm.trans (map_native_clock_crop has hst t.property.2)
    have hhn :
        (∫ w in A₀, M₀ t w * (disorderVectorBrownian (((t : ℝ)-(a:ℝ)).toNNReal) w i -
          disorderVectorBrownian (((s : ℝ)-(a:ℝ)).toNNReal) w i) ∂P₀) =
        ∫ w in A₀, ∫ r in Ioc s t, F₀ (r,w) ∂clock ∂P₀ := by
      refine hn.trans ?_
      rw [← Measure.prod_restrict]
      change (∫ z, F₀ z ∂(((elapsedMeasure a t).restrict (Ioc s t)).prod (P₀.restrict A₀))) = _
      have hi : Integrable F₀ (((elapsedMeasure a t).restrict (Ioc s t)).prod (P₀.restrict A₀)) :=
        hF₀i.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      exact (integral_prod_symm F₀ hi).trans (by rw [hc])
    refine Eq.trans ?_ (hhn.trans (integral_congr_ae (.of_forall fun w => (heR w).symm)))
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    change (vectorContinuousNoise (V₀ w) ((t : ℝ)-(a:ℝ)) i -
      vectorContinuousNoise (V₀ w) ((s : ℝ)-(a:ℝ)) i) * M t (z,V₀ w) = _
    rw [hM₀ t hat, fiberInnovation_eq_native hat, fiberInnovation_eq_native has, mul_comm]
  have hI := elapsedInnovation_indep_entry X a hρ hX
  have hraw := setIntegral_actual_rawPast_eq_of_integrable_native_fiber X a s has
    hX hI f h hf hh hfI hhI hNative hA
  refine Eq.trans ?_ (hraw.trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun ω => ?_
    change (_ - _) * p₀ t ω = (B t (ω,V ω) - B s (ω,V ω)) * M t (ω,V ω)
    dsimp only [B, M, V, Y, g]
    rw [fiberInnovation_eq_actual X hat, fiberInnovation_eq_actual X has,
      finiteSquareFiberState_eq_actual X hat ω]
    rfl
  · change (∫ ω in A, h (ω,V ω) ∂P) = ∫ z in Ioc s t ×ˢ A, C z ∂(clock.prod P)
    simp_rw [heqH]
    rw [← Measure.prod_restrict]
    exact (integral_prod_symm _ (hCi.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm

end SKUpper
