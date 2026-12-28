module
public import SKUpper.MarkedAdapters.Blocks
public import SKUpper.Marked.PotentialComparisonLimit
public import SKUpper.Assemblies.Infrastructure.RowPathComposition
public import SKUpper.Proofs.RetimedCylinderDisintegration
public import SKUpper.Leaves.Infrastructure.RetainedSegmentConcatenation

public section
noncomputable section
namespace SKUpper.Marked
open MeasureTheory Set FourPapersCommon

theorem normalizedRowLawsV3 : RowKernelStatement ∧ PruningStatement ∧ RestartKernelStatement :=
  normalizedLibrary retainedDyadicPotentialLocalUniform rowPotentialJointContinuity

theorem retainedSegmentConcatenationV3 : RetainedSegmentConcatenationStatement := by
  intro m R hR g
  refine ⟨fun a b => measurable_retainedPathDensity R g a b (measurable_rowPotential R
    (fun i => (hR.2.2.2 i).2.2.choose_spec.continuous.measurable)),?_⟩
  intro a b c x hab hbc u v
  let y := edgeField R a x u b
  let X := gluedRowPath R hR a b c hab hbc x (u,v)
  have hu : EqOn X (observedRowPath R hR a b x u) (Icc a b) := gluedRowPath_eqOn_left R hR a b c hab hbc x _
  have hv : EqOn X (observedRowPath R hR b c y v) (Icc b c) := gluedRowPath_eqOn_right R hR a b c hab hbc x _
  have hcont : Continuous (fun r => rowPotential R g r (X r)) :=
    (rowPotentialJointContinuity m R hR g).comp (continuous_id.prodMk X.continuous)
  have hin : IntegrableOn (fun r => rowPotential R g r (X r)) (Ioo a c) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) :=
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  change retainedPathDensity R g a c X = _
  rw [retainedPathDensity_mul R hR g a b c X hab hbc hin,
    retainedPathDensity_congr R g a b X (observedRowPath R hR a b x u) hab hu,
    retainedPathDensity_congr R g b c X (observedRowPath R hR b c y v) hbc hv]

theorem rowPathCompositionV3 : RowPathCompositionStatement :=
  rowPathComposition_of_deps retimedCylinderDisintegration retainedSegmentConcatenationV3

theorem rowSemigroupV3 : RowSemigroupStatement := rowSemigroup_of_rowPathComposition rowPathCompositionV3

theorem physicalNormalizationV3 (clock : VarianceMapTransportStatement) : RowLimitStatement ∧ RawNormalizationStatement :=
  physicalNormalization retainedDyadicPotentialLocalUniform rowPotentialJointContinuity (trialClockData_of_frozen clock)

theorem protectedComparisonV3 (clock : VarianceMapTransportStatement)
    (realize : SourceRealizationStatement) (heat : CompensatedSourceRepeatedSourceJetStatement) :
    ProtectedMixedComparisonStatement :=
  protectedComparison_from_frozen retainedDyadicPotentialLocalUniform rowPotentialJointContinuity clock realize heat

end SKUpper.Marked
