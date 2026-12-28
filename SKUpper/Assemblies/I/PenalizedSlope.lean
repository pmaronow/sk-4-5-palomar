module
public import SKUpper.Statements.I.PenalizedSlope
public import QuantitativeFollowup.VectorMeanIncrementEndpoints

@[expose] public section
noncomputable section
open Set
namespace SKUpper

theorem ordinarySupportSlope_of_deps : OrdinarySupportSlopeStatement := by
  intro D _ htime hmin q hq z
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  exact QuantitativeFollowup.vector_mean_increment_towards_support_full D.positiveSize
    D.profile.val D.s hs D.profile.property D.β (oldTime D) D.s D.positiveBeta.ne'
    ht D.floorRange.1.le (fun ν hν => hmin ⟨ν, hν⟩) q hq z

theorem penalizedSlope_of_deps :
    PenalizedSlopeSupportSlopeStatement →
    PenalizedSlopeInteriorToTerminalStatement →
    PenalizedSlopeStatement :=
  fun support terminal => ⟨support, terminal, ordinarySupportSlope_of_deps⟩

end SKUpper
