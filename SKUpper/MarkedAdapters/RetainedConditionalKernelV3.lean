module
public import SKUpper.Marked.EndpointCompatibility

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace SKUpper.Marked

theorem compatibleContinuation_of_retainedKernelV3 {Ω X Y : Type}
    [full : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (Q : ProbabilityMeasure Ω) (kept : Ω → X) (draw : Ω → Y)
    (hKept : Measurable kept) (hDraw : Measurable draw) (κ : Kernel X Y) [IsMarkovKernel κ]
    (hJoint : (Q : Measure Ω).map (fun z => (kept z,draw z)) = (Q : Measure Ω).map kept ⊗ₘ κ)
    (entering observed : MeasurableSpace Ω) (hSub : entering ≤ observed)
    (hObs : observed ≤ MeasurableSpace.comap kept inferInstance)
    (hEntry : Measurable[entering] (fun z => κ (kept z))) :
    @CompatibleContinuation Ω Y full _ Q entering observed draw (fun z => κ (kept z)) := by
  let μ : Measure[full] Ω := @ProbabilityMeasure.toMeasure Ω full Q
  have hCompatible : @CompatibleContinuation Ω Y full _ Q (MeasurableSpace.comap kept inferInstance)
      (MeasurableSpace.comap kept inferInstance) draw (fun z => κ (kept z)) := by
    refine ⟨le_rfl,hKept.comap_le,hDraw,κ.measurable.comp (comap_measurable _),fun _ => inferInstance,?_⟩
    intro S hS
    let φ := S.indicator (fun _ : Y => (1 : ℝ))
    have hφ : Measurable φ := measurable_const.indicator hS
    have hY : Integrable (φ ∘ draw) μ :=
      (integrable_const 1).mono' (hφ.comp hDraw).aestronglyMeasurable <|
        Filter.Eventually.of_forall fun w => by
          by_cases hw : draw w ∈ S <;> simp [φ, hw]
    let κS := κ.map φ
    let _ : IsMarkovKernel κS := Kernel.IsMarkovKernel.map κ hφ
    have hJS : @JointTerminalLaw Ω X full _ μ kept (φ ∘ draw) κS := by
      unfold JointTerminalLaw
      change @Measure.map Ω (X × ℝ) full _ (Prod.map id φ ∘ (fun z => (kept z,draw z))) μ =
        (@Measure.map Ω X full _ kept μ) ⊗ₘ κS
      rw [← Measure.map_map (measurable_id.prodMap hφ) (hKept.prodMk hDraw), hJoint, Measure.compProd_map hφ]
    have hConditional := @condExp_of_jointTerminalLaw Ω X full _ μ inferInstance kept hKept _ hY κS inferInstance hJS
    have hMean (z : Ω) : (∫ v, v ∂κS (kept z)) = (κ (kept z)).real S := by
      rw [Kernel.map_apply _ hφ,
        integral_map (f := fun v : ℝ => v) hφ.aemeasurable measurable_id.aestronglyMeasurable]
      exact integral_indicator_one hS
    have hConclusion : μ[φ ∘ draw | MeasurableSpace.comap kept inferInstance] =ᵐ[μ] fun z => (κ (kept z)).real S :=
      hConditional.trans (Filter.Eventually.of_forall hMean)
    simpa only [μ, φ, Function.comp_def, Set.indicator] using And.intro hConclusion hConclusion
  exact @compatibleContinuation_of_subfields Ω Y full _ Q _ _ _ _ _ _ hCompatible hSub hObs hEntry

end SKUpper.Marked
