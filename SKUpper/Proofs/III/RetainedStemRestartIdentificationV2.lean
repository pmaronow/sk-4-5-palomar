module
public import SKUpper.Statements.III.RetainedStemLawV2
public import SKUpper.MarkedAdapters.NativePhysicalTerminalV3

public section
open MeasureTheory ProbabilityTheory QuantitativePaper

namespace SKUpper

theorem retainedStemRowSpin_eq_endpoint_bind (D : Trial) (q : Level)
    (g : Couplings D.N) (x : Fin D.N → ℝ) :
    retainedStemRowSpin D q g x =
      (edgeEndpoint (physicalRow D) g q 1 x).bind (rowGibbs (physicalRow D) g) := by
  have hRead : Measurable (fun w => edgeField (physicalRow D) q x w 1) :=
    (measurable_edgeField_fixed (physicalRow D) q 1).comp
      (measurable_const.prodMk measurable_id)
  have hGibbs : Measurable (rowGibbs (physicalRow D) g) := by
    have hTag : Measurable (fun y : Fin D.N → ℝ => (g, y)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def, rowGibbsKernel_apply] using
      (rowGibbsKernel (physicalRow D)).measurable.comp hTag
  unfold retainedStemRowSpin edgeEndpoint Measure.bind
  rw [Measure.map_map hGibbs hRead]
  rfl

theorem retainedStemRestartIdentificationV2_of_deps :
    RowLimitStatement → RowKernelStatement → RetainedStemRestartIdentificationV2Statement := by
  intro _ _ D hρ q _ g x
  rw [retainedStemRowSpin_eq_endpoint_bind]
  exact Marked.physicalRowEndpoint_bind_gibbs_eq_receivingSpinKernel D hρ
    (physicalSourceRow_admissible D) q g x

end SKUpper
