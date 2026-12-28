module
public import SX.Move.Statements.Continuation

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

private theorem pass_curve_continuous {j : ℕ} (D : Trial) (hc : WeakClock D)
    (Z : MoveTrace j D.N) (hZ : Continuous Z)
    (hstage : Continuous (fun z : JointTimes j × Level => moveStage z.1 z.2))
    (G : JointTest (j+1) D.N) :
    Continuous (fun p : JointTimes j × ℝ => moveCurve D hc Z p.1 G p.2) := by
  have hφ : Continuous (fun u : ℝ => (trialClockEquiv D hc).symm (kernelLevel u)) :=
    (trialClockEquiv D hc).symm.continuous.comp continuous_projIcc
  have hg : Continuous (fun p : JointTimes j × ℝ =>
      ((p.1, (trialClockEquiv D hc).symm (kernelLevel p.2)) : JointTimes j × Level)) :=
    continuous_fst.prodMk (hφ.comp continuous_snd)
  have hs : Continuous (fun p : JointTimes j × ℝ =>
      moveStage p.1 ((trialClockEquiv D hc).symm (kernelLevel p.2))) :=
    hstage.comp hg
  have hk : Continuous (fun p : JointTimes j × ℝ =>
      (moveStage p.1 ((trialClockEquiv D hc).symm (kernelLevel p.2)), G)) :=
    hs.prodMk continuous_const
  exact hZ.comp hk

private theorem pass_param_continuous {X : Type} [TopologicalSpace X] (F : X → ℝ → ℝ)
    (hF : Continuous (fun p : X × ℝ => F p.1 p.2))
    (b₁ b₂ : X → ℝ) (h₁ : Continuous b₁) (h₂ : Continuous b₂) :
    Continuous (fun y => ∫ u in b₁ y..b₂ y, F y u) := by
  have hu : ∀ y : X, Continuous (fun u : ℝ => F y u) := fun y =>
    hF.comp ((continuous_const : Continuous fun _ : ℝ => y).prodMk continuous_id)
  have he : (fun y => ∫ u in b₁ y..b₂ y, F y u) =
      fun y => (∫ u in (0:ℝ)..b₂ y, F y u) - ∫ u in (0:ℝ)..b₁ y, F y u := by
    funext y
    exact (intervalIntegral.integral_interval_sub_left
      ((hu y).intervalIntegrable (μ := volume) 0 (b₂ y))
      ((hu y).intervalIntegrable (μ := volume) 0 (b₁ y))).symm
  rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 0) hF h₂).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 0) hF h₁)

private theorem pass_closure_eq {X : Type} [TopologicalSpace X] (I R : X → ℝ)
    (hI : Continuous I) (hR : Continuous R) {S : Set X}
    (hS : ∀ y ∈ S, I y = R y) {x : X} (hx : x ∈ closure S) : I x = R x :=
  closure_minimal (fun y hy => hS y hy) (isClosed_eq hI hR) hx

public theorem Pass : SKSharp.MovePassStatement := by
  intro D hc j A Z hstage hdense hA hZ hstrict x hx v hxv hv1 G hG
  have hF : Continuous (fun p : JointTimes j × ℝ => moveCurve D hc Z p.1 G p.2) :=
    pass_curve_continuous D hc Z hZ hstage G
  have hux : Continuous (fun u : ℝ => moveCurve D hc Z x G u) :=
    hF.comp ((continuous_const : Continuous fun _ : ℝ => x).prodMk continuous_id)
  have hvm : Continuous (varianceMap D) := by
    rw [← trialClockEquiv_eq D hc]
    exact (trialClockEquiv D hc).continuous
  have hr : Continuous (fun y : JointTimes j => (varianceMap D y.2 : ℝ)) :=
    continuous_subtype_val.comp (hvm.comp continuous_snd)
  have hI : Continuous (fun y : JointTimes j =>
      ∫ u in (varianceMap D y.2 : ℝ)..(varianceMap D v : ℝ), moveCurve D hc Z y G u) :=
    pass_param_continuous (fun y u => moveCurve D hc Z y G u) hF
      (fun y => (varianceMap D y.2 : ℝ)) (fun _ => (varianceMap D v : ℝ)) hr continuous_const
  have h1 : Continuous (fun y : JointTimes j => ((y, v) : JointTimes j × Level)) :=
    continuous_id.prodMk continuous_const
  have h1' : Continuous (fun y : JointTimes j => moveStage y v) := hstage.comp h1
  have h2 : Continuous (fun y : JointTimes j => ((y, y.2) : JointTimes j × Level)) :=
    continuous_id.prodMk continuous_snd
  have h2' : Continuous (fun y : JointTimes j => moveStage y y.2) := hstage.comp h2
  have hGc : Continuous (fun _ : JointTimes j => G) := continuous_const
  have hR : Continuous (fun y : JointTimes j => A (moveStage y v, G) - A (moveStage y y.2, G)) :=
    (hA.comp (h1'.prodMk hGc)).sub (hA.comp (h2'.prodMk hGc))
  rcases hxv.eq_or_lt with h | h
  · subst h
    dsimp only [MoveInterval]
    refine ⟨hux.intervalIntegrable _ _, ?_⟩
    rw [intervalIntegral.integral_same, sub_self]
  · have hU : IsOpen {y : JointTimes j | ((y.2 : Level) : ℝ) < (v : ℝ)} :=
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
    have hxU : x ∈ {y : JointTimes j | ((y.2 : Level) : ℝ) < (v : ℝ)} := h
    have hxS : x ∈ closure (jointDomain D j (· < ·)) := hdense hx
    have hS : x ∈ closure ({y : JointTimes j | ((y.2 : Level) : ℝ) < (v : ℝ)} ∩
        jointDomain D j (· < ·)) := hU.inter_closure ⟨hxU, hxS⟩
    have hSI : ∀ y ∈ ({y : JointTimes j | ((y.2 : Level) : ℝ) < (v : ℝ)} ∩
        jointDomain D j (· < ·)),
        (∫ u in (varianceMap D y.2 : ℝ)..(varianceMap D v : ℝ), moveCurve D hc Z y G u) =
          A (moveStage y v, G) - A (moveStage y y.2, G) := by
      intro y hy
      have hyle : y.2 ≤ v := hy.1.le
      have hmi := hstrict y hy.2 v hyle hv1 G hG
      dsimp only [MoveInterval] at hmi
      exact hmi.2
    have hxI := pass_closure_eq _ _ hI hR hSI hS
    dsimp only [MoveInterval]
    exact ⟨hux.intervalIntegrable _ _, hxI⟩

end SKSharp.Move.Proofs
