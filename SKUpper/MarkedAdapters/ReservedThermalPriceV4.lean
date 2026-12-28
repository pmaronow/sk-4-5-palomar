module
public import SKUpper.MarkedAdapters.ReservedThermalKernelV3
public import SKUpper.Assemblies.II.SpinCovarianceProcess
public import SKUpper.W.K_S_SpinCovarianceProcessStatement_1_fe0c2b5bdc95.Main
public import SKUpper.W.K_II_rule_1a_5867905645ea.Main
public import SKUpper.W.K_II_rule_1b_a945efff80a5.Main
public import SKUpper.W.K_III_4_1_3e85a265bada.Main
import all SKUpper.Assemblies.VI.ReservedPairedSlotBoundsV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked

theorem actualUnaryReceiverV4 : ReceiveProjectionEstimatesActualUnaryReceiverStatement :=
  receiveProjectionEstimatesActualUnaryReceiver_of_deps normalizedRowLawsV3.1
    (jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps)
    W.K_II_rule_1b_a945efff80a5.main W.K_II_rule_1a_5867905645ea.main

end SKUpper.Marked

namespace SKUpper.ReservedPairedNativePieceV3
open Marked

variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
  {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
  {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a false paired key)
  (y : P.native.occupied)

theorem thermalTest_abs_le_eight (ha : 0 ≤ a) (z : P.ThermalSample y) : |P.thermalTest y z| ≤ 8 := by
  let X := (P.native.source y).reservedSummand
  let G := X.history.original
  let F := reservedWholeSlot (D := D) a y.val.1.2 X key.originalFirst
  have hraw := (normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure (physicalSummandLaw D X 2 3) :=
    observedTreeLaw_probability (physicalRow D) G _ _ hraw
  have hF (s) : |F s| ≤ 4 := SKUpper.reservedWholeSlot_abs_leV4 a ha _ X _ _
  have hm : |∫ s, F s ∂physicalSummandLaw D X 2 3| ≤ 4 :=
    SKUpper.realIntegral_abs_le_of_prob hF
  have ht := congrArg Prod.fst (P.tests y y.property (P.native.nativeRead y z))
  change P.thermalTest y z = F (P.native.nativeRead y z) - ∫ s, F s ∂physicalSummandLaw D X 2 3 at ht
  rw [ht]
  exact (abs_sub _ _).trans (by linarith [hF (P.native.nativeRead y z)])

theorem unusedThermal_price_zero_of_departureV4 (ha : 0 ≤ a) (hρ : 0 < D.ρ)
    (hpart : key.freshPart = .thermal) (stem : Bool) (sep : P.thermalDeparture y stem) :
    (P.thermalLaw y)[(fun z =>
        (P.native.test y (P.native.finiteRead y z)).2.1 *
        (P.native.test y (P.native.finiteRead y z)).2.2) |
      (P.thermalSubfields y stem).early] =ᵐ[P.thermalLaw y] 0 :=
  P.unusedThermal_paidProduct_zero y actualUnaryReceiverV4 hρ hpart stem
    (P.unusedThermalKernel_of_departureV3 y hρ stem sep) (P.thermalTest_abs_le_eight y ha)

set_option backward.isDefEq.respectTransparency false in

theorem unusedThermal_paying_product_zeroV4 (ha : 0 ≤ a) (hρ : 0 < D.ρ)
    (hpart : key.freshPart = .thermal) (stem : Bool) (sep : P.thermalDeparture y stem) :
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) = 0 := by
  let G := P.native.rawTree y
  let _ : IsProbabilityMeasure (P.thermalLaw y) :=
    (normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let F := fun z : P.ThermalSample y =>
    (P.native.test y (P.native.finiteRead y z)).2.1 * (P.native.test y (P.native.finiteRead y z)).2.2
  let E := (P.thermalSubfields y stem).early
  have hE : (P.thermalSubfields y stem).early ≤ Prod.instMeasurableSpace :=
    (show E ≤ (P.thermalSubfields y stem).entering from le_sup_left) |>.trans
      ((show (P.thermalSubfields y stem).entering ≤ (P.thermalSubfields y stem).kept from
          le_sup_left.trans le_sup_left).trans ((P.thermalSubfields_kept_le_retainedV3 y stem sep).trans
            (P.measurable_thermalRetainedSampleV3 y).comap_le))
  have ze := P.unusedThermal_price_zero_of_departureV4 y ha hρ hpart stem sep
  have hi : (∫ z, F z ∂P.thermalLaw y) = 0 :=
    (integral_condExp (μ := P.thermalLaw y) (f := F) hE).symm.trans
      ((integral_congr_ae ze).trans (by simp))
  have hread := (P.native.testMeasurable y y.property).comp (P.native.measurable_finiteRead y)
  have hp : Measurable (fun z : PUnit × ℝ × ℝ => z.2.1 * z.2.2) := measurable_snd.fst.mul measurable_snd.snd
  rw [← P.native.finiteTest_law y.property,integral_map hread.aemeasurable hp.aestronglyMeasurable]
  exact hi

end SKUpper.ReservedPairedNativePieceV3

namespace SKUpper

set_option backward.isDefEq.respectTransparency false in

theorem reservedCover_unusedThermal_integrand_zeroV4 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a)
    (ha : 0 ≤ a) (rawError : Bool) (K : ℕ) (j : Fin (cover.count rawError K))
    (nonzero : (cover.pieces rawError K j).term.native.paying.law ≠ 0)
    (unused : (cover.pieces rawError K j).route = .unusedThermal) :
    reservedPairedPieceIntegrandV3 (cover.nativePieces rawError K j) = 0 := by
  let P := cover.pieces rawError K j
  change P.term.native.paying.law ≠ 0 at nonzero
  change P.route = .unusedThermal at unused
  change reservedPairedPieceIntegrandV3 P.toReservedPairedNativeCoverPieceV3 = 0
  rcases P with ⟨key,term,bands,occurs,route,tiny,selected,parent,receives⟩
  change route = .unusedThermal at unused
  subst route
  change term.native.paying.law ≠ 0 at nonzero
  simp only [ite_eq_right nonzero] at receives
  obtain ⟨hRaw,hpart,_,hsep⟩ := receives
  subst rawError
  funext y
  change term.native.occupied.indicator (fun z => term.native.paying.coefficient z *
      ∫ x, x.2.1 * x.2.2 ∂term.native.paying.testLaw z) y = 0
  by_cases hy : y ∈ term.native.occupied
  · refine (Set.indicator_of_mem hy _).trans ?_
    obtain ⟨stem,hstem⟩ := hsep ⟨y,hy⟩
    exact (congrArg (term.native.paying.coefficient y * ·)
      (term.unusedThermal_paying_product_zeroV4 ⟨y,hy⟩ ha cover.moment.2.2.1 hpart stem hstem)).trans (mul_zero _)
  · exact Set.indicator_of_notMem hy _

end SKUpper
