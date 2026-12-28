module
public import SKUpper.Assemblies.II.RestartFinitePredictableMemLp
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal Topology

namespace SKUpper

@[instance_reducible] private def constantRestartRawPast {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  X.entry ⊔ ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance

private theorem constantRestart_rawPast_le_augmented {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : constantRestartRawPast X a q ≤ X.past a q := by
  unfold ElapsedExperiment.past augmentedPast
  split
  · exact le_sup_left
  · refine le_iInf fun r => ?_
    refine (sup_le_sup_left (iSup_le fun u => ?_) _).trans le_sup_left
    exact le_iSup_of_le ⟨u.val,u.property.1,u.property.2.trans r.property.le⟩ le_rfl

theorem compatibleFiniteScheme_coefficient_predictable_memLp {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q))
    {k : ℕ} (s : RSBScheme k) (selected : QuantitativePaper.Configuration D.N → Bool) :
    let old (ω : Ω) := (X.sample ω).1.1
    let Y (q : Level) (ω : Ω) := vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      ((max a q : Level):ℝ).toNNReal (X.sample ω).1
    let ζ := finiteSchemeRestartPredictableCoefficient s D.β (oldTime D) old selected Y
    IsStronglyPredictable F ζ ∧
      MemLp (α := Level × NullMeasurableSpace Ω (X.law : Measure Ω))
        (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod (X.law : Measure Ω).completion) := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  let : IsProbabilityMeasure μ := ⟨X.law.prop.measure_univ⟩
  let old (ω : Ωc) := (X.sample ω).1.1
  let Y (q : Level) (ω : Ωc) := vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    ((max a q : Level):ℝ).toNNReal (X.sample ω).1
  have hEntry (q : Level) : X.entry ≤ F q := by
    rw [hF]
    exact le_sup_left.trans (constantRestart_rawPast_le_augmented X a (max a q))
  have hOld : Measurable[F ⊥] old := by
    have hOldRaw : Measurable[X.entry] old := by
      apply measurable_iff_comap_le.mpr
      refine le_trans ?_ hX.2.2.1
      unfold ElapsedExperiment.entryPast observedPast
      rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp]
      exact le_sup_left
    exact hOldRaw.mono (hEntry ⊥) le_rfl
  have hY : StronglyAdapted F Y := by
    intro q
    let r := max a q
    let k : {u : Level // a ≤ u ∧ u ≤ r} := ⟨r,le_max_left _ _,le_rfl⟩
    have hMeas : Measurable[constantRestartRawPast X a r]
        (fun ω => elapsedField D r (X.sample ω)) :=
      measurable_iff_comap_le.mpr ((le_iSup (fun u : {u : Level // a ≤ u ∧ u ≤ r} =>
        MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance) k).trans le_sup_right)
    have hKnown : Measurable[F q] (Y q) := (WithLp.measurable_toLp 2 _).comp (hMeas.mono
      ((constantRestart_rawPast_le_augmented X a r).trans (hF q).ge) le_rfl)
    exact hKnown.stronglyMeasurable
  have hYc (ω : Ωc) : Continuous (fun q => Y q ω) :=
    (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (X.sample ω).1).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.comp (continuous_const.max continuous_id)))
  exact ⟨stronglyPredictable_finiteSchemeRestartPredictableCoefficient F s D.β (oldTime D)
      old selected hOld Y hY hYc,
    memLp_finiteSchemeRestartPredictableCoefficient F μ s D.β (oldTime D) old selected hOld
      Y hY hYc a 1⟩

theorem memLp_constantRestartEvent {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (selected : QuantitativePaper.Configuration D.N → Bool) :
    MemLp (X.eventIndicator (fun _ => selected)) 2 (X.law : Measure Ω).completion := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  let : IsProbabilityMeasure μ := ⟨X.law.prop.measure_univ⟩
  let g : Ωc → ℝ := X.eventIndicator (fun _ => selected)
  have h : Measurable (X.eventIndicator (fun _ => selected)) :=
    (measurable_of_finite (fun σ : QuantitativePaper.Configuration D.N => if selected σ then (1:ℝ) else 0)).comp hX.1.snd
  have h' : Measurable g := fun A hA => (h hA).nullMeasurableSet
  change MemLp g 2 μ
  refine MemLp.of_bound h'.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  change ‖X.eventIndicator (fun _ => selected) ω‖ ≤ 1
  unfold ElapsedExperiment.eventIndicator
  split <;> norm_num

end SKUpper
