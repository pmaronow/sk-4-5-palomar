module
public import SKUpper.Geometry.CutCounts
public import SKUpper.Geometry.Disconnected
public import SKUpper.Geometry.OverlayAssembly
public import SKUpper.Geometry.HardReceiving
public import SKUpper.Geometry.ReserveV2

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace SKUpper.Geometry

theorem buildHardHierarchyV2_on_of_deps (addresses : HardHierarchyAddressesV2Statement)
    (meshes : HardHierarchyMeshesV2Statement)
    (cutter : SKPortable.EndWindowCutterStatement)
    (windows : SKPortable.RankWindowLawStatement) (D : Trial) (μ : Profile D.s)
    (K : Constants D.β) (i : ℕ) (analytic : BandCutAnalyticInput D K i)
    (hρ : 0 < D.ρ) [NullSingletonClass (freeMeasure D)]
    (hRoot : retainedIncreasing D μ (buildTrialBandCuts D K i false analytic) ≠ 0 →
      0 < rootDepth (bottomWidth D.N D.ρ) K.rootFactor (bandValue D.s i)) :
    let C := buildTrialBandCuts D K i false analytic
    HierarchyOn D μ (buildHardHierarchyV2 cutter windows D μ K i analytic hρ) C := by
  let C := buildTrialBandCuts D K i false analytic
  let _ := retainedIncreasing_finite D μ C
  exact hardHierarchyTraversalV2_of_deps addresses meshes hardHierarchyBottomCompleteV2 cutter
    windows D μ K i C (hardFirstParentIndices D μ C) (retainedIncreasing_atomless D μ C)
    (bottomWidth_pos D hρ) (bandScale_pos D hρ) (bandValue_pos D i) hRoot

theorem integratedVariance_complement (D : Trial) {base charged kept : Measure Level}
    (addBack : charged + kept = base) (h : Integrable (varianceIntegrand D) base) :
    integratedVariance D charged = integratedVariance D base - integratedVariance D kept := by
  have hi : Integrable (varianceIntegrand D) (charged + kept) := addBack.symm ▸ h
  obtain ⟨hl, hr⟩ := integrable_add_measure.mp hi
  change (∫ q, varianceIntegrand D q ∂charged) =
    (∫ q, varianceIntegrand D q ∂base) - ∫ q, varianceIntegrand D q ∂kept
  rw [← addBack, integral_add_measure hl hr, add_sub_cancel_right]

theorem PaidOn.integratedVariance_complement (D : Trial) {base charged : Measure Level}
    {kept : Set Level} {pieces : List OwnedInterval} (pay : PaidOn base kept pieces charged)
    (h : Integrable (varianceIntegrand D) base) :
    integratedVariance D charged =
      integratedVariance D base - integratedVariance D (base.restrict kept) :=
  SKUpper.Geometry.integratedVariance_complement D pay.2.2.2.2 h

end SKUpper.Geometry
