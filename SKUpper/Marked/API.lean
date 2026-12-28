module
public import SKUpper.Marked.AtomicTrial
public import SKUpper.Marked.BindingV2
public import SKUpper.Marked.ClusterExitCount
public import SKUpper.Marked.ComparisonCoefficients
public import SKUpper.Marked.ComparisonFuture
public import SKUpper.Marked.ComparisonGrid
public import SKUpper.Marked.ComparisonMixed
public import SKUpper.Marked.ComparisonReuse
public import SKUpper.Marked.ComparisonRootConvergence
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Marked.ContinuationMoments
public import SKUpper.Marked.ContinuationProtected
public import SKUpper.Marked.EndpointNative
public import SKUpper.Marked.EndpointSemigroup
public import SKUpper.Marked.FixedBindingV3
public import SKUpper.Marked.MovingBindingV3
public import SKUpper.Marked.Fusion
public import SKUpper.Marked.GenealogyHistoryAppend
public import SKUpper.Marked.GenealogyIndependent
public import SKUpper.Marked.GenealogySourceAssembly
public import SKUpper.Marked.ActualProtected
public import SKUpper.Marked.IntegratedAppends
public import SKUpper.Marked.Partition
public import SKUpper.Marked.RetainedRecord
public import SKUpper.Marked.SourceChargeFuture
public import SKUpper.Marked.SourceChargeVertex
public import SKUpper.Marked.TrialClocks

@[expose] public section
noncomputable section
namespace SKUpper.Marked

theorem finiteGeometry :
    AddressMassStatement ∧ AddressRankMeasureStatement ∧ ProtectedCollapseExistenceStatement ∧
    CollapseDegreeStatement ∧ FusedStructuralWeightStatement ∧ RetainedMeshExistenceStatement ∧
    RetainedGridRankFiberStatement ∧ FieldClusterDegreeStatement :=
  ⟨addressMass, addressRankMeasureLaw, protectedCollapseExistence, collapseDegree,
    fusedStructuralWeight, retainedMeshExistence, retainedGridRankFiber,fieldClusterDegree_closed⟩

theorem normalizedLibrary (grid : RetainedDyadicPotentialLocalUniformStatement)
    (cont : RowPotentialJointContinuityStatement) :
    RowKernelStatement ∧ PruningStatement ∧ RestartKernelStatement :=
  let ker := rowKernel (freshEdgeNormalization_of_retainedPotentials grid cont)
  ⟨ker,pruning_of_rowKernel ker,restartKernel_of_rowKernel ker⟩

theorem physicalNormalization (grid : RetainedDyadicPotentialLocalUniformStatement)
    (cont : RowPotentialJointContinuityStatement) (clock : TrialClockDataStatement) :
    RowLimitStatement ∧ RawNormalizationStatement :=
  let lim := rowLimit grid (rows_of_clockData clock)
  ⟨lim,rawNormalization_of_rowKernel lim (normalizedLibrary grid cont).1⟩

theorem mixedCorner_of_physicalSlopes (norm : RawNormalizationStatement) (h : SourceSlopesStatement)
    (d : SourceThirdSlopesStatement) : MixedSourceCornerStatement :=
  mixedSourceCorner h (cornerContinuity_of_sourceThirdSlopes norm d)

abbrev atomicPairedLaw {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (D : Trial) (ζ : SourceParameters) :=
  pairedLaw (A := A) (B := B) (rootAtomTrial D) ζ (rootAtomTrial_admissible D ζ) (rootAtomTrial_edges D ζ)

end SKUpper.Marked
