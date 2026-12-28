module
public import SKUpper.Statements.III.PrivateColumnEndpoint
public import SKUpper.Statements.I.OrdinaryContact
public import SKUpper.Statements.I.PenalizedSlope

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

theorem privateColumnEndpoint_of_deps :
    OrdinaryContactStatement → PenalizedSlopeInteriorToTerminalStatement → PrivateColumnEndpointStatement := by
  intro contact slope D K tag h
  have excluded : (1 : Level) ∉ freeSupport D := by
    rcases h with ⟨hβ, hN, h⟩
    cases tag with
    | ordinary => exact (contact D hN hβ h.2.1 h.1).2
    | hard =>
      obtain ⟨μ, hμ⟩ := h.2.2
      exact (slope D (hardCenter (atProfile D μ)) hμ.2.2).2.2.2
    | middle =>
      obtain ⟨_, μ, _, hμ⟩ := h.2.2
      exact (slope D (middleCenter (atProfile D μ)) hμ).2.2.2
  have freeZero : (freeMeasure D) {(1 : Level)} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr excluded) Measure.measure_compl_support
  have floor : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have oneNeRoot : QuantitativePaper.zeroOverlap ≠ (1 : Level) := by
    intro hq
    have hv := congrArg Subtype.val hq
    norm_num [QuantitativePaper.zeroOverlap] at hv
  refine ⟨excluded, ?_⟩
  rw [← QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s floor D.profile.property,
    Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have rootOutside : QuantitativePaper.zeroOverlap ∉ ({1} : Set Level) := by
    simpa only [mem_singleton_iff] using oneNeRoot
  rw [indicator_of_notMem rootOutside, smul_zero, zero_add]
  exact freeZero

end SKUpper
