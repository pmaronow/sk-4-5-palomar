module
public import SX.Short.Statements.Mask
import UActualNearGeometry
import UReleaseCurvature

namespace SKSharp.Short.Proofs

public theorem ShortMaskGeometry : SKSharp.ShortMaskGeometryStatement := by
  intro s
  obtain ⟨C, hC, geom⟩ :=
    SKSharp.actualNearGeometry SKSharp.actualCurvature s.beta s.K
  refine ⟨C, hC, Filter.Eventually.of_forall ?_⟩
  intro n x
  have hβ : x.D.β = s.β := x.time.2.1
  have hN : 2 ≤ x.D.N := by
    have hNn : x.D.N = n := x.time.1
    rw [hNn]
    exact x.size
  have hAtom : ∀ q : SKUpper.Level, SKUpper.freeMeasure x.D {q} = 0 :=
    x.near.2.2.2.1
  obtain ⟨hNear, hGeo⟩ :=
    geom x.D hβ hN x.geometry.2.1 x.geometry.2.2.1 hAtom x.i
  exact ⟨hNear, hGeo⟩

end SKSharp.Short.Proofs
