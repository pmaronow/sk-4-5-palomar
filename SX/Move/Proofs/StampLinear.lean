module
public import SX.Move.Statements.Stamps

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

private theorem stampedRun_const_mul_aux {X : Type} (w : CompactWeights)
    (a : ClockLevel) (xs : List (X × ClockLevel)) (T : CompactTree X) (σ : Times) (u : ClockLevel)
    (gs : List (ClockGate X)) (r : ℝ) (f : CompactTree X → ℝ) :
    stampedRun w a xs T σ u gs (fun U => r * f U) = r * stampedRun w a xs T σ u gs f := by
  have hT (R : Route X) :
      integrateSlots w.free (R.panel w (fun U => r * f U)) R.freeSlots σ =
        r * integrateSlots w.free (R.panel w f) R.freeSlots σ := by
    have hp : R.panel w (fun U => r * f U) = fun τ => (fun _ : Times => r) τ * R.panel w f τ := by
      funext τ
      simp only [Route.panel]
      ring
    rw [hp]
    exact integrateSlots_factor w.free R.freeSlots (fun _ => r) (R.panel w f)
      (fun _ _ _ _ => rfl) σ
  unfold stampedRun
  simp only [hT]
  generalize routes a xs T = l
  induction l with
  | nil => simp
  | cons R l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

private theorem stampedRun_linear_aux {X B : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (a : ClockLevel) (xs : List (X × ClockLevel)) (T : CompactTree X) (σ : Times) (u : ClockLevel)
    (gs : List (ClockGate X)) (F : (B → ℝ) → CompactTree X → ℝ)
    (hA : ∀ G, Admissible (F G)) (hF : IsLinearMap ℝ F) :
    IsLinearMap ℝ (fun G => stampedRun w a xs T σ u gs (F G)) := by
  refine ⟨fun G H => ?_, fun r G => ?_⟩
  · show stampedRun w a xs T σ u gs (F (G + H)) =
      stampedRun w a xs T σ u gs (F G) + stampedRun w a xs T σ u gs (F H)
    have hsum : F (G + H) = F G + F H := hF.map_add G H
    have hfun : (fun U => F (G + H) U - F H U) = F G := by
      funext U
      have hU := congrFun hsum U
      rw [Pi.add_apply] at hU
      rw [hU]
      ring
    have key : stampedRun w a xs T σ u gs (F G) =
        stampedRun w a xs T σ u gs (F (G + H)) - stampedRun w a xs T σ u gs (F H) := by
      rw [← hfun]
      exact stampedRun_sub w hw hL hR a xs T σ u gs (F (G + H)) (F H) (hA (G + H)) (hA H)
    linarith
  · show stampedRun w a xs T σ u gs (F (r • G)) = r • stampedRun w a xs T σ u gs (F G)
    have hs : F (r • G) = fun U => r * F G U := by
      rw [hF.map_smul r G]
      funext U
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [hs, smul_eq_mul]
    exact stampedRun_const_mul_aux w a xs T σ u gs r (F G)

public theorem StampLinear : SKSharp.MoveStampLinearStatement := by
  intro D X B T xs u gs σ F hA hF
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have : IsFiniteMeasure (CompactWeights.ofFree D.s (freeMeasure D)).free :=
    inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  exact stampedRun_linear_aux (CompactWeights.ofFree D.s (freeMeasure D))
    (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    (CompactWeights.ofFree_left_measurable D.s (freeMeasure D))
    (CompactWeights.ofFree_right_measurable D.s (freeMeasure D))
    0 xs T σ u gs F hA hF

end SKSharp.Move.Proofs
