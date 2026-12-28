module
public import SKUpper.Assemblies.II.RestartCompletedPastIndependence
public import SKUpper.Assemblies.II.RestartCompletedIntervalTests
public import SKUpper.Assemblies.II.RestartIntervalPairingContinuity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem restartRawPast_le_ambient {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a t : Level) (hX : X.IsCompatible a) :
    restartRawPast X a t ≤ m := by
  refine sup_le hX.2.2.2.1 (iSup_le fun u => ?_)
  exact ((measurable_pi_apply (⟨u.val, u.property.1⟩ : {q : Level // a ≤ q})).comp
    hX.2.2.2.2.1.fst).comap_le

theorem innovation_coord_memLp_two {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level)
    (hW : ∀ q r : Level, a ≤ q → q ≤ r →
      HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
        (X.law : Measure Ω).completion) (q : Level) (i : Fin D.N) :
    MemLp (fun ω => X.innovation a q ω i) 2 (X.law : Measure Ω).completion := by
  by_cases h : a ≤ q
  · have hL := (hasLaw_fieldIncrementLaw_coordinate _ _ i).comp (hW a q le_rfl h)
    have hmem := hL.hasGaussianLaw.memLp_two
    simpa [Function.comp_def, ElapsedExperiment.innovation, max_self] using hmem
  · have hEq : ∀ ω, X.innovation a q ω i = 0 := fun ω => by
      simp [ElapsedExperiment.innovation, max_eq_left (le_of_not_ge h)]
    rw [funext hEq]
    exact MemLp.zero'

theorem restart_physical_rectangle_of_raw {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) (i : Fin D.N)
    (hW : ∀ q r : Level, a ≤ q → q ≤ r →
      HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
        (X.law : Measure Ω).completion)
    (f : Level × Ω → ℝ) (hf : Measurable f)
    (hfi : Integrable f ((elapsedMeasure a b).prod (X.law : Measure Ω)))
    (hfic : Integrable (fun u : Level × NullMeasurableSpace Ω (X.law : Measure Ω) =>
      f (u.1, u.2)) ((elapsedMeasure a b).prod (X.law : Measure Ω).completion))
    (hraw : ∀ t, a ≤ t → t ≤ b → ∀ B, MeasurableSet[restartRawPast X a t] B →
      (∫ ω in B, (X.innovation a b ω i - X.innovation a t ω i) * X.eventIndicator E ω
        ∂(X.law : Measure Ω)) =
      ∫ u in Ioc t b ×ˢ B, f u ∂((elapsedMeasure a b).prod (X.law : Measure Ω)))
    {s : Level} (has : a ≤ s) (hsb : s ≤ b) {A : Set Ω} (hA : MeasurableSet[X.past a s] A) :
    (∫ ω in A, (X.innovation a b ω i - X.innovation a s ω i) * X.eventIndicator E ω
      ∂(X.law : Measure Ω).completion) =
    ∫ u in Ioc s b ×ˢ A, f (u.1, u.2)
      ∂((elapsedMeasure a b).prod (X.law : Measure Ω).completion) := by
  rcases hsb.lt_or_eq with hsb | rfl
  · let P : Measure Ω := X.law
    let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
    let p := X.eventIndicator E
    let W (t : Level) (ω : Ω) := X.innovation a t ω i
    have hpm : Measurable p := by
      have hm : Measurable (fun ω σ => E ω σ) := Measurable.of_eval
        fun σ => (hE σ).mono hX.2.2.2.1 le_rfl
      let g : ((Configuration D.N → Bool) × Configuration D.N) → ℝ :=
        fun u => if u.1 u.2 then 1 else 0
      exact (measurable_of_finite g).comp (hm.prodMk (measurable_snd.comp hX.1))
    have hWm (t : Level) : Measurable (W t) :=
      L.continuous.measurable.comp
        (((measurable_disorderVectorBrownian _).comp hX.1.fst).sub
          ((measurable_disorderVectorBrownian _).comp hX.1.fst))
    have hL (t : Level) : Measurable (fun ω => (W b ω - W t ω) * p ω) :=
      ((hWm b).sub (hWm t)).mul hpm
    let : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
    have hp0 : MemLp (fun _ : NullMeasurableSpace Ω P => (1 : ℝ)) 2 P.completion :=
      memLp_const (μ := P.completion) (1 : ℝ)
    have hp₂ : MemLp p 2 P.completion :=
      hp0.mono'
        (hpm.mono le_eventuallyMeasurableSpace le_rfl).aestronglyMeasurable
        (.of_forall fun ω => by dsimp [p, ElapsedExperiment.eventIndicator]; split <;> norm_num)
    have hvar : Tendsto (fun t => ∫ ω, (W t ω - W s ω)^2 ∂P.completion) (𝓝[>] s) (𝓝 0) := by
      have h := ((continuous_subtype_val.tendsto s).sub
        (tendsto_const_nhds (x := (s : ℝ)))).mono_left
          (show 𝓝[>] s ≤ 𝓝 s from nhdsWithin_le_nhds)
      simp only [sub_self] at h
      apply h.congr'
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi s) (a := s)] with t ht
      exact (innovation_coord_increment_square X a hW has (show s < t from ht).le i).symm
    have hTend :
        Tendsto (fun t => ∫ ω in A, (W b ω - W t ω) * p ω ∂P.completion) (𝓝[>] s)
          (𝓝 (∫ ω in A, (W b ω - W s ω) * p ω ∂P.completion)) := by
      simpa only [mul_comm] using tendsto_setIntegral_mul_wiener_increment P.completion
        A p W hp₂ (fun t => innovation_coord_memLp_two X a hW t i) (𝓝[>] s) s b hvar
    let : IsFiniteMeasure (elapsedMeasure a b) := by
      unfold elapsedMeasure
      let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
        isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
      exact Measure.isFiniteMeasure_map _ _
    exact augmented_rectangle_test_of_raw P (restartRawPast X a)
      (fun t => restartRawPast_le_ambient X a t hX) (elapsedMeasure a b)
      (fun t ω => (W b ω - W t ω) * p ω) hL f hf hfi hfic hsb hA
      (fun t hst htb => hraw t (has.trans hst.le) htb) hTend
  · simp
    exact setIntegral_empty.symm

end SKUpper
