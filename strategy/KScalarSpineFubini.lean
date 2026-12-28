module
public import KScalarSpineLift
public import KCompactRunDerivative

@[expose] public section

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.run_mulConst (w : CompactWeights) (q : ClockLevel) (xs : List X) (T : CompactTree X)
    (f : CompactTree X → ℝ) (c : ℝ) :
    T.run w q xs (fun U => c*f U) = c*T.run w q xs f := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [CompactTree.run,ih]
    exact T.choose_mulConst w x q c (fun U => U.run w q xs f)

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem measurable_compactTransition_family {Z : Type*} [MeasurableSpace Z] (β : ℝ)
    (μ : Paper.ParisiMeasure) (a q : ClockLevel) (F : Z → ℝ → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : Z×ℝ => compactTransition β μ a q (F p.1) p.2) := by
  let Y (p : ℝ×C(Paper.Overlap,ℝ)) := scalarFutureEndpointExtended β μ a (max a q) p.1 p.2
  have hA : Continuous (fun p : ℝ×C(Paper.Overlap,ℝ) =>
      ((μ,a,max a q,p.1),p.2) : _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_fst))).prodMk continuous_snd
  have hY : Measurable Y := ((continuous_scalarFutureEndpointExtended β).comp hA).measurable
  let G (p : (Z×ℝ)×C(Paper.Overlap,ℝ)) := F p.1.1 (Y (p.1.2,p.2))
  have hG : Measurable G := hF.comp
    ((measurable_fst.comp measurable_fst).prodMk (hY.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h := (hG.stronglyMeasurable.integral_prod_right' (ν := canonicalWienerMeasure)).measurable
  unfold compactTransition scalarTransitionExpectation
  simpa only [G,Y,scalarFutureEndpointExtended_eq β μ a (max a q) (le_max_left _ _)] using h

theorem measurable_scalarSpineLift_family {Z : Type*} [MeasurableSpace Z] (β : ℝ)
    (μ : Paper.ParisiMeasure) (keep : X → Bool) (a : ClockLevel) (S : Spine X) (F : Z → ℝ → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : Z×ℝ => scalarSpineLift β μ keep a S (F p.1) p.2) := by
  induction S generalizing a with
  | hole => exact hF
  | fork q L S R ih =>
    let H (z : Z) (y : ℝ) := maskedScalarForest β μ q keep L y*
      scalarSpineLift β μ keep q S (F z) y*maskedScalarForest β μ q keep R y
    have hL : Measurable (maskedScalarForest β μ q keep L) :=
      (scalarForestValue_control β μ (selectForestMarks keep L) q).1.measurable
    have hR : Measurable (maskedScalarForest β μ q keep R) :=
      (scalarForestValue_control β μ (selectForestMarks keep R) q).1.measurable
    have hH : Measurable (Function.uncurry H) :=
      ((hL.comp measurable_snd).mul (ih q)).mul (hR.comp measurable_snd)
    exact measurable_compactTransition_family β μ a q H hH

theorem scalarSpineLift_treeTest (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (F : ℝ → CompactTree X → ℝ) (hF : TreeTestMeasurable F) :
    TreeTestMeasurable (fun y T => scalarSpineLift β μ keep a S (fun x => F x T) y) := by
  intro shape
  have h : Measurable (Function.uncurry (fun c : CompactShape.clocks shape => fun x => F x (shape.realize c))) :=
    (hF shape).comp measurable_swap
  exact (measurable_scalarSpineLift_family β μ keep a S (fun c x => F x (shape.realize c)) h).comp measurable_swap

set_option maxHeartbeats 1100000 in

theorem scalarSpineLift_run (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m C : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C) (hL : Measurable w.left) (hR : Measurable w.right)
    (lower : ClockLevel) (xs : List X) (T : CompactTree X) (F : ℝ → CompactTree X → ℝ)
    (hF : TreeTestMeasurable F) (hFb : ∀ y U, ‖F y U‖ ≤ C) (x : ℝ) :
    scalarSpineLift β μ keep a S (fun y => T.run w lower xs (F y)) x =
      T.run w lower xs (fun U => scalarSpineLift β μ keep a S (fun y => F y U) x) := by
  induction S generalizing a x with
  | hole => rfl
  | fork q L S R ih =>
    let A := maskedScalarForest β μ q keep L
    let B := maskedScalarForest β μ q keep R
    let Y (W : C(Paper.Overlap,ℝ)) :=
      parisiPhysicalRestartEndpoint β μ a (max a q) (le_max_left _ _) (x,W)
    let G (y : ℝ) (U : CompactTree X) := scalarSpineLift β μ keep q S (fun z => F z U) y
    let E (W : C(Paper.Overlap,ℝ)) (U : CompactTree X) := (A (Y W)*B (Y W))*G (Y W) U
    have hY : Measurable Y :=
      (measurable_parisiPhysicalRestartEndpoint β hβ μ a (max a q) (le_max_left _ _)).comp
        (measurable_const.prodMk measurable_id)
    have hA : Measurable A := (scalarForestValue_control β μ (selectForestMarks keep L) q).1.measurable
    have hB : Measurable B := (scalarForestValue_control β μ (selectForestMarks keep R) q).1.measurable
    have hG : TreeTestMeasurable G := scalarSpineLift_treeTest β μ keep q S F hF
    have hE : TreeTestMeasurable E := by
      intro shape
      exact (((hA.comp hY).mul (hB.comp hY)).comp measurable_fst).mul
        ((hG shape).comp ((hY.comp measurable_fst).prodMk measurable_snd))
    have hEb (W : C(Paper.Overlap,ℝ)) (U : CompactTree X) : ‖E W U‖ ≤ C := by
      simp only [E,norm_mul]
      have hAB : ‖A (Y W)‖*‖B (Y W)‖ ≤ 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) ((scalarForestValue_control β μ (selectForestMarks keep R) q).2 _)).trans
          ((scalarForestValue_control β μ (selectForestMarks keep L) q).2 _)
      exact (mul_le_of_le_one_left (norm_nonneg _) hAB).trans
        (scalarSpineLift_bound β μ keep q S (fun y => hFb y U) (Y W))
    change (∫ W, A (Y W)*scalarSpineLift β μ keep q S (fun y => T.run w lower xs (F y)) (Y W)*
      B (Y W) ∂canonicalWienerMeasure) =
      T.run w lower xs (fun U => ∫ W, A (Y W)*G (Y W) U*B (Y W) ∂canonicalWienerMeasure)
    have h₁ (W : C(Paper.Overlap,ℝ)) :
        A (Y W)*scalarSpineLift β μ keep q S (fun y => T.run w lower xs (F y)) (Y W)*B (Y W) =
          T.run w lower xs (E W) := by
      rw [ih q (Y W)]
      change A (Y W)*T.run w lower xs (G (Y W))*B (Y W) = _
      unfold E
      rw [CompactTree.run_mulConst]
      ring
    have h₂ (U : CompactTree X) :
        (∫ W, A (Y W)*G (Y W) U*B (Y W) ∂canonicalWienerMeasure) = ∫ W, E W U ∂canonicalWienerMeasure := by
      apply integral_congr_ae
      exact .of_forall fun W => by unfold E; ring
    simp_rw [h₁,h₂]
    exact (T.run_integral_bounded canonicalWienerMeasure w hw hC hL hR lower xs E hE hEb).symm

end
end SKSharp.Scalar
