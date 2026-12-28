module
public import SX.Short.Statements.TiesExterior
public import UQExteriorFrozen
public import KSitesLinearRows

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Scalar SKSharp.UpperFlank CompactShape

public theorem ShortTieScalarBorel : SKSharp.ShortTieScalarBorelStatement := by
  intro X D clock q keep z
  dsimp only
  refine ⟨?_, ?_⟩
  · have h := maskedScalarTree_borel (siteScalarBeta D) (imageProfile D) (varianceMap D q) keep (X := X)
    have hφ := (CompactRow.trialVarianceClock_properties D clock).1
    intro T
    let _ : BorelSpace (clocks T) := clockBorel T
    have hz : Measurable (fun r : Unit × clocks T => (z, mapClocks (varianceMap D) T r.2)) :=
      measurable_const.prodMk ((continuous_mapClocks hφ T).measurable.comp measurable_snd)
    simpa only [Function.comp_def, realize_mapClocks_retime] using (h T).comp hz
  · intro U
    have h : ‖maskedScalarTree (siteScalarBeta D) (imageProfile D) (varianceMap D q) keep
        (U.retimeClocks (varianceMap D)) z‖ ≤ 1 :=
      (scalarTreeValue_control (siteScalarBeta D) (imageProfile D)
        (selectTreeMarks keep (U.retimeClocks (varianceMap D))) (varianceMap D q)).2 z
    simpa only [Real.norm_eq_abs] using h

end SKSharp.Short.Proofs
