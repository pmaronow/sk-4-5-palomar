module
public import SKUpper.Route.Marked.CubicRestorationOriginalSplit
public import SKUpper.Route.Marked.CubicRestorationOriginalQuadratic
public import SKUpper.Route.Marked.CubicRestorationCells
import all SKUpper.Route.Marked.CubicRestorationOriginalSplit
import all SKUpper.Route.Marked.CubicRestorationOriginalQuadratic
import all SKUpper.Route.Marked.QuadraticRestorationPacketBound
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private originalSplit_derivative_price from SKUpper.Route.Marked.CubicRestorationOriginalSplit
open private originalQuadraticSlope_derivative_price from SKUpper.Route.Marked.CubicRestorationOriginalQuadratic
open private QuadraticRestoration.quadraticPacketConstant from SKUpper.Route.Marked.QuadraticRestorationPacketBound
open private jetConstant jetConstant_pos from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem cubicRestorationNativeCells
    (attachments : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (_corners : ActiveRowCornersRestoreCoefficientsStatement)
    (raw : RawPositiveComparisonV2Statement) (normal : RawNormalizationStatement) :
    TaylorFourthCubicRestorationNativeCellsV2Statement := by
  apply cubicRestorationCells_of_kernel_bound
  intro β hβ
  obtain ⟨C,hC,hMoment⟩ := exists_fourthRestMomentBound raw β hβ
  let G := 4 * (jetConstant β ^ 4 * C)
  let Q := QuadraticRestoration.quadraticPacketConstant β C
  have hG : 0 < G := by dsimp [G]; positivity [jetConstant_pos β]
  have hQ : 0 < Q := by dsimp [Q,QuadraticRestoration.quadraticPacketConstant]; positivity [jetConstant_pos β]
  refine ⟨G/6 + G/2 + Q, by positivity, ?_⟩
  intro D K trial hDb dom test p q original t ht
  let R := taylorProtectedRate D test
  let W := restorationCharge D p + restorationCharge D q + ∫ z, restorationCharge D z ∂freeMeasure D
  have hm := hMoment D K trial hDb dom t
  obtain ⟨a,ha,h₁⟩ := originalSplit_derivative_price attachments jets normal dom β hDb hC.le test
    p q original [0,0,0] (by decide) ht hm
  obtain ⟨b,hb,h₂⟩ := originalSplit_derivative_price attachments jets normal dom β hDb hC.le test
    p q original [0,1,1] (by decide) ht hm
  obtain ⟨c,hc,h₃⟩ := originalQuadraticSlope_derivative_price attachments jets normal dom β hDb hC.le test
    p q original ht hm
  change |derivWithin (fun x => activeCubic D test p q x false) (Icc 0 1) t| ≤ _
  calc
    _ ≤ (G*R*W)/6 + (G*R*W)/2 + Q*R*W :=
      activeCubic_derivWithin_bound_of_slots D test p q ht ha hb hc h₁ h₂ h₃
    _ = _ := by dsimp only [R,W]; ring

end SKUpper.Route.MarkedHeat.CubicRestoration
