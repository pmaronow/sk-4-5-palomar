module
public import SX.Expand.Statements.Stamps

namespace SKSharp.Expand.Proofs

open MeasureTheory Set SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites

private theorem expMerge_measurable (I : List ClockLevel) (σ : Times) :
    Measurable (fun τ : Times => SKSharp.expMerge I σ τ) := by
  apply measurable_pi_iff.mpr
  intro p
  change Measurable (fun τ : Times => if p ∈ I then τ p else σ p)
  by_cases hp : p ∈ I
  · simp only [ite_eq_left hp]
    exact measurable_pi_apply p
  · simp only [ite_eq_right hp]
    exact measurable_const

private theorem panel_pointwise_bound {X : Type} (s : ℝ) (ν : Measure ClockLevel)
    [IsFiniteMeasure ν] {a : ClockLevel} {T : CompactTree X} {xs : List (X × ClockLevel)}
    {R : Route X} (hR : R ∈ routes a xs T) {F : CompactTree X → ℝ} {C : ℝ}
    (hC : ∀ U, ‖F U‖ ≤ C) (σ : Times) :
    ‖R.panel (CompactWeights.ofFree s ν) F σ‖ ≤
      (1 + (1 + ((T.size + 2 * xs.length : ℕ) : ℝ)) * (‖s‖ + ν.real univ)) ^ xs.length * C := by
  have hK : 0 ≤
      (1 + (1 + ((T.size + 2 * xs.length : ℕ) : ℝ)) * (‖s‖ + ν.real univ)) ^ xs.length := by
    positivity
  rw [Route.panel, norm_mul]
  refine mul_le_mul ?_ (hC _) (norm_nonneg _) hK
  rw [Route.factor_eq]
  split
  · exact route_coeff_bound (CompactWeights.ofFree_bounded s ν) hR σ
  · rw [norm_zero]
    exact hK

public theorem PanelBound : SKSharp.ExpPanelBoundStatement := by
  intro X s ν hfin hν a T xs R hR F hF C hC0 hC w
  have hW := ofFree_continuous s hν
  have hreg : Regular (R.panel (CompactWeights.ofFree s ν) F) :=
    Route.regular_panel (CompactWeights.ofFree_bounded s ν) hW.1.measurable hW.2.measurable
      hF.scalar_treeMeasurable hC0 hC hR
  refine ⟨hreg, fun σ => ⟨?_, fun τ => ?_⟩⟩
  · exact hreg.meas.comp (expMerge_measurable R.freeSlots σ)
  · exact panel_pointwise_bound s ν hR hC _

end SKSharp.Expand.Proofs
