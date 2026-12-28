module
public import SKUpper.Statements.III.PhysicalSourceNativeEdgeV3

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

theorem physicalSourceNativeEdgeV3_of_deps
    (hU : PhysicalSourceNativeTailV3Statement)
    (hA : PhysicalSourceNativeActionV3Statement) : PhysicalSourceNativeEdgeV3Statement := by
  intro D K tag hD g a b x hab
  have he : rowPotential (physicalRow D) g = physicalNativeTail D g := by
    funext q y
    exact hU D K tag hD g q y
  unfold edgeEndpoint freshEdge
  rw [he]
  exact hA D K tag hD g a b x hab

end SKUpper
