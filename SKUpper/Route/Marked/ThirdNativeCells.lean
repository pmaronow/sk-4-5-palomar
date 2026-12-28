module
public import SKUpper.Route.Marked.ThirdNativeActiveOriginal
public import SKUpper.Route.Marked.ThirdNativeFactorPrice
public import SKUpper.Route.Marked.ThirdNativeSourceDomainBounds
public import SKUpper.Route.Marked.ThirdNativeQuadraticFinal
public import SKUpper.Route.Marked.ThirdNativeFinitePrice
public import SKUpper.Statements.III.ActiveRowCorners
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private SKUpper.no_terminal_atom from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private cube_nonneg from SKUpper.Route.Marked.ThirdNativeRankPrice

private def signedThirdConstant (β : ℝ) :=
  4 * splitThirdConstant β / 6 + 4 * splitThirdConstant β / 2 + quadraticThirdConstant β

private theorem splitThird_nonneg (β : ℝ) : 0 ≤ splitThirdConstant β := by
  unfold splitThirdConstant terminalEnvelopeConstant thirdStepConstant
  positivity

theorem signedNativeCells (raw : RawPositiveComparisonV2Statement)
    (_attachments : CompensatedSourceOldAndFreshAttachmentsStatement)
    (_jets : CompensatedSourceRepeatedSourceJetStatement) (_corners : ActiveRowCornersStatement)
    (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) : TaylorThirdNativeCellsV2Statement := by
  apply thirdNativeCells_of_integrated_price root cubes fourths signedThirdConstant
    (fun β => by unfold signedThirdConstant; positivity [splitThird_nonneg β,quadraticThirdConstant_pos β])
  intro D K trial dom Δ v a budget ha tag p q orig hp hq
  let W := cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a
  let rate := taylorProtectedRate D tag
  have hW : 0 ≤ W := add_nonneg (add_nonneg (cube_nonneg D p) (cube_nonneg D q)) (budget.scale_nonneg ha)
  have cut : FactorEndpointOn D := factorEndpointOn_of_sourceDomain dom raw.2
  have hmap := (scalarCutDomain dom).mono.measurable
  have bound (color : Fin 3 → Fin 2) := activeSplitCorner_third_price_of_initial dom tag p q orig color
    (splitThird_nonneg D.β) hW (splitThird_price budget ha (SKUpper.no_terminal_atom dom) hmap cut hp hq color)
  have h₁ : |activeSplitCorner D tag p q [0,0,0] 1 true| ≤ 4 * splitThirdConstant D.β * rate * W :=
    bound (fun _ => 0)
  have h₂ : |activeSplitCorner D tag p q [0,1,1] 1 true| ≤ 4 * splitThirdConstant D.β * rate * W :=
    bound ![0,1,1]
  have h₃ : |quadraticRestorationSlope D tag p q 1 true| ≤ quadraticThirdConstant D.β * rate * W :=
    quadraticRestorationSlope_third_price dom budget ha tag p q orig
  apply (signedEndpoint_sum tag p q h₁ h₂ h₃).trans_eq
  change _ = signedThirdConstant D.β * rate * W
  unfold signedThirdConstant
  ring

end SKUpper.Route.MarkedHeat.ThirdNative
