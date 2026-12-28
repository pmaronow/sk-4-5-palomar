module
public import SitesThermalFour
import all SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open private projection_eq_raw from SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
open SKSharp.Path SKSharp.Energy

set_option backward.isDefEq.respectTransparency false in
theorem shared_path (hN : 2 ≤ D.N) (ht : 0<D.ρ) (p : Level) :
    conditionalFour D p (sharedProduct D) =ᵐ[law D]
      fun z => covarianceForm D p (x D p z) z := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (SKUpper.oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let F (z : Sample D) := centeredScore D p z ^ 2
  have hm : Measurable F := by
    have h := measurable_vectorMeasureOverlapScore (n := D.N) D.profile.val D.β (SKUpper.oldTime D)
      (oldTimeBound D) p
    have k := measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
      (SKUpper.oldTime D) (oldTimeBound D) p
    exact (h.sub (k.div_const 2)).pow_const 2
  have hi : Integrable F (physicalLaw D) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (.of_forall fun z => ?_)
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : |centeredScore D p z| ≤ 2 :=
      longitudinalResidual_eq_native D p z ▸ directionBound D p p z
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by norm_num)
  have h₁ := (shared_projected D ht p).trans (projection_eq_raw D p (native.spin.1 D hN ht).1 hm hi)
  have h₂ := Path.condExp_projected_square (q:=p) hN ht (x_past D hN ht p) (Path.meanNorm D p)
  change (law D)[(fun z => (longitudinalResidual D p z)^2)|past D p] =ᵐ[law D] _ at h₂
  simp_rw [longitudinalResidual_eq_native] at h₂
  exact EventuallyEq.trans (show conditionalFour D p (sharedProduct D) =ᵐ[law D]
    (law D)[F|past D p] from h₁) h₂

theorem shared_weighted (hN : 2 ≤ D.N) (ht : 0<D.ρ) (p q : Level) (H : PairSpin D → ℝ) :
    (∫ z, rawSidePair D p q H z * conditionalFour D p (sharedProduct D) z ∂physicalLaw D) =
      ∫ z, projectedSidePair D p q H z * covarianceForm D p (x D p z) z ∂law D := by
  refine (integral_measure_completion (physicalLaw D) _
    ((rawSidePair_measurable D p q H).mul (conditionalFour_measurable D p (sharedProduct D)))).symm.trans ?_
  exact integral_congr_ae (EventuallyEq.mul
    (show rawSidePair D p q H =ᵐ[law D] projectedSidePair D p q H from rawSidePair_projected D hN ht p q H)
    (shared_path D hN ht p))

end
end SKSharp.Heat.Sites
