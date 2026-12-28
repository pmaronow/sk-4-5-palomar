module
public import UpperLagDirection
public import LowerWindowRough
public import LowerWindowProjection

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerDensity

def meshScorePrice (T u K a : ℝ) (k : ℕ) : ℝ :=
  2^(2*(k+2))*((4*K*(1+((k:ℝ)+2)^2))^(k+2)+2^(2*(k+2)))*
    meshDirectionBudget T u k / a^(2*(k+2))

theorem mesh_score_tail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {d h B T u K : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hMass : 0 < tentMass (freeMeasure D) d h)
    (hκb : ∀ q, tentWeight (freeMeasure D) d h q ≤ K)
    (hπ : LowerDensity.windowLaw (freeMeasure D) d h ≤ ENNReal.ofReal B • levelLength)
    (hu : 0 < u) (hT : 0 < T)
    (hgap : ∀ᵐ q ∂LowerDensity.windowLaw (freeMeasure D) d h, ∃ p : Level, p < q ∧
      (LowerDensity.windowLaw (freeMeasure D) d h).real (Ioc p q) ≤ u ∧ T ≤ elapsedClock D p q)
    (k : ℕ) (q : Level) :
    (law D) {ω | h < |physicalProjection D q
      (windowScore D (LowerDensity.windowLaw (freeMeasure D) d h)) ω|} ≤
        ENNReal.ofReal (meshScorePrice T u K h k) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let π := windowProb (freeMeasure D) hh hMass
  have hDir := mesh_direction (π := π) hN hρ hB hπ hu hT hgap k
  have hSelf := windowSelf_moment hN hρ hh hK hMass hκb (k+1)
  have hSelf' := hSelf.trans (mul_le_mul_of_nonneg_left (hDir true) (by positivity))
  have hS := windowScore_evenMoment D hN hρ π (k+2) hSelf' (hDir false)
  have h := windowScore_projection_tail D hN hρ π q hh (2*(k+2)) (by omega) hS
  simp only [Nat.cast_add,Nat.cast_one] at h
  rw [show (k:ℝ)+1+1 = (k:ℝ)+2 by ring, show k+1+1=k+2 by omega,← add_mul,← mul_assoc] at h
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  exact (ENNReal.ofReal_toReal (measure_ne_top (law D) _)).symm.trans_le (ENNReal.ofReal_le_ofReal h)

end
end SKSharp.Path
