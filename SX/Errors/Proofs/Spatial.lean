module
public import SX.Errors.Statements.Scalar

namespace SKSharp.Errors.Proofs

public theorem Spatial : SKSharp.ErrSpatialStatement := by
  unfold SKSharp.ErrSpatialStatement
  intro β hβ μ q X n T hT keep h0 y
  unfold SKSharp.Scalar.maskedScalarTree at h0 ⊢
  let J := SKSharp.Scalar.scalarTreePayoffJet β hβ μ q (SKSharp.Scalar.selectTreeMarks keep T)
  have hbound : ∀ x, ‖J.first x‖ ≤ SKSharp.Scalar.scalarTreeSlopeCap β n := fun x =>
    (SKSharp.Scalar.scalarTree_spatialSlope_bound β hβ μ q _ x).trans <| by
      rw [SKSharp.Scalar.selectTreeMarks_size]
      exact SKSharp.Scalar.scalarTreeSlopeCap_mono β hT
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (x := 0) (y := y) (C := SKSharp.Scalar.scalarTreeSlopeCap β n)
    (fun x _ => (J.hasFirst x).differentiableAt)
    (fun x _ => by
      rw [(J.hasFirst x).deriv]
      exact hbound x)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simp only [sub_zero, h0, Real.norm_eq_abs] at hlip
  exact hlip

end SKSharp.Errors.Proofs
