module
public import SKUpper.Statements.Infrastructure.RetimedCylinderDisintegration
import FourPapersCommon.CanonicalBrownianFuture

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper
open QuantitativePaper

private def wienerPast (d : ℝ≥0) (w : Paper.BrownianSample) : Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian (min t d) w

private def wienerFuture (d : ℝ≥0) (w : Paper.BrownianSample) : Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian (d + t) w - Paper.canonicalBrownian d w

private def wienerPath (w : Paper.BrownianSample) : Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian t w

private theorem measurable_wienerPast (d : ℝ≥0) : Measurable (wienerPast d) :=
  Measurable.of_eval (fun _ => Paper.measurable_canonicalBrownian _)

private theorem measurable_wienerFuture (d : ℝ≥0) : Measurable (wienerFuture d) :=
  Measurable.of_eval (fun _ => (Paper.measurable_canonicalBrownian _).sub
    (Paper.measurable_canonicalBrownian d))

private theorem measurable_wienerPath : Measurable wienerPath :=
  Measurable.of_eval Paper.measurable_canonicalBrownian

private theorem wienerSplit (d : ℝ≥0) :
    Paper.canonicalBrownianMeasure.map (fun w => (wienerPast d w, wienerFuture d w)) =
      (Paper.canonicalBrownianMeasure.map (wienerPast d)).prod (Paper.canonicalBrownianMeasure.map wienerPath) := by
  let stop : (Iic d → ℝ) → Paper.BrownianSample := fun u t => u ⟨min t d, min_le_right _ _⟩
  have hstop : Measurable stop := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hix := (Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.indepFun_shift d).comp
    measurable_id hstop
  have h : IndepFun (wienerPast d) (wienerFuture d) Paper.canonicalBrownianMeasure := hix.symm
  exact (h.map_prod_eq_prod_map_map (measurable_wienerPast d).aemeasurable
    (measurable_wienerFuture d).aemeasurable).trans
      (congrArg _ (FourPapersCommon.canonicalFutureBrownian_fullLaw d))

private theorem vectorWienerSplit {m : ℕ} (d : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map (fun w =>
      ((fun i => wienerPast (d i) (w i)), (fun i => wienerFuture (d i) (w i)))) =
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map (fun uv =>
      ((fun i => wienerPast (d i) (uv.1 i)), (fun i => wienerPath (uv.2 i)))) := by
  let P := Paper.canonicalBrownianMeasure
  let F := fun i w => (wienerPast (d i) w, wienerFuture (d i) w)
  let A := fun u : VectorBrownianSample m => fun i => wienerPast (d i) (u i)
  let B := fun v : VectorBrownianSample m => fun i => wienerPath (v i)
  let swap := MeasurableEquiv.arrowProdEquivProdArrow Paper.BrownianSample Paper.BrownianSample (Fin m)
  have hF : ∀ i, Measurable (F i) := fun i =>
    (measurable_wienerPast (d i)).prodMk (measurable_wienerFuture (d i))
  have hFvec : Measurable (fun w : VectorBrownianSample m => fun i => F i (w i)) :=
    Measurable.of_eval fun i => (hF i).comp (measurable_pi_apply i)
  have hA : Measurable A := Measurable.of_eval fun i =>
    (measurable_wienerPast (d i)).comp (measurable_pi_apply i)
  have hB : Measurable B := Measurable.of_eval fun i =>
    measurable_wienerPath.comp (measurable_pi_apply i)
  change (vectorBrownianMeasure m).map (swap ∘ fun w => fun i => F i (w i)) =
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map (Prod.map A B)
  rw [← Measure.map_map swap.measurable hFvec,
    ← Measure.map_prod_map _ _ hA hB]
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable),
    Measure.pi_map_pi (fun i => (measurable_wienerPast (d i)).aemeasurable),
    Measure.pi_map_pi (fun _ => measurable_wienerPath.aemeasurable)]
  change (Measure.pi (fun i => P.map (F i))).map swap =
    (Measure.pi (fun i => P.map (wienerPast (d i)))).prod (Measure.pi (fun _ : Fin m => P.map wienerPath))
  rw [show (fun i => P.map (F i)) = (fun i => (P.map (wienerPast (d i))).prod (P.map wienerPath)) from
    funext (fun i => wienerSplit (d i))]
  exact (measurePreserving_arrowProdEquivProdArrow _ _ _
    (fun i => P.map (wienerPast (d i))) (fun _ => P.map wienerPath)).map_eq

private def clockIncrement {m : ℕ} (R : CascadeRow m) (a r : Level) (i : Fin m) : ℝ≥0 :=
  (R.clock i r - R.clock i a).toNNReal

private def renderSegments {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Fin m → ℝ)
    (p : VectorBrownianSample m × VectorBrownianSample m) (r : Level) (i : Fin m) : ℝ :=
  if r ≤ b then x i + p.1 i (clockIncrement R a (max a (min b r)) i)
  else x i + p.1 i (clockIncrement R a b i) +
    p.2 i (clockIncrement R b (max b (min c r)) i)

private theorem measurable_renderSegments {m : ℕ} (R : CascadeRow m) (a b c : Level)
    (x : Fin m → ℝ) : Measurable (renderSegments R a b c x) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  change Measurable (fun p => renderSegments R a b c x p r i)
  have h₁ : Measurable (fun p : VectorBrownianSample m × VectorBrownianSample m => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (fun p : VectorBrownianSample m × VectorBrownianSample m => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases hr : r ≤ b
  · simp only [renderSegments, ite_eq_left hr]
    exact measurable_const.add ((measurable_pi_apply _).comp h₁)
  · simp only [renderSegments, ite_eq_right hr]
    exact (measurable_const.add ((measurable_pi_apply _).comp h₁)).add
      ((measurable_pi_apply _).comp h₂)

private theorem clockIncrement_stop {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b r : Level) (hab : a ≤ b) (i : Fin m) :
    clockIncrement R a (max a (min b r)) i ≤ clockIncrement R a b i := by
  have h : max a (min b r) ≤ b := max_le hab (min_le_left _ _)
  exact Real.toNNReal_mono (sub_le_sub_right ((hR.2.2.2 i).2.1 h) _)

private theorem render_observedSegment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) :
    renderSegments R a b c x
      ((fun i => wienerPast (clockIncrement R a b i) (w i)),
        (fun i => wienerFuture (clockIncrement R a b i) (w i))) =
      observedSegment R a c x w := by
  funext r i
  by_cases hr : r ≤ b
  · have hStop := clockIncrement_stop R hR a b r hab i
    simp only [renderSegments, ite_eq_left hr, wienerPast]
    rw [min_eq_left hStop]
    simp only [observedSegment, min_eq_right hr, min_eq_right (hr.trans hbc), clockIncrement, edgeField]
  · have hrb : b ≤ r := (lt_of_not_ge hr).le
    have ht : b ≤ min c r := le_min hbc hrb
    have hmono := (hR.2.2.2 i).2.1
    have hsum : clockIncrement R a b i + clockIncrement R b (min c r) i =
        clockIncrement R a (min c r) i := by
      unfold clockIncrement
      rw [← Real.toNNReal_add (sub_nonneg.mpr (hmono hab)) (sub_nonneg.mpr (hmono ht))]
      congr 1
      ring
    simp only [renderSegments, ite_eq_right hr, wienerPast, wienerFuture, min_self, max_eq_right ht]
    rw [hsum]
    simp only [observedSegment, max_eq_right (hab.trans ht), edgeField, clockIncrement]
    ring

private theorem render_gluedSegment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (x : Fin m → ℝ) (u v : VectorBrownianSample m) :
    renderSegments R a b c x
      ((fun i => wienerPast (clockIncrement R a b i) (u i)),
        (fun i => wienerPath (v i))) =
      gluedSegment R a b c x u v := by
  funext r i
  by_cases hr : r ≤ b
  · have hStop := clockIncrement_stop R hR a b r hab i
    simp only [renderSegments, gluedSegment, ite_eq_left hr, wienerPast]
    rw [min_eq_left hStop]
    rfl
  · simp only [renderSegments, gluedSegment, ite_eq_right hr, wienerPast, wienerPath,
      min_self, observedSegment, clockIncrement, edgeField]

private theorem retainedPathMeasure_ext {m : ℕ} (P Q : Measure (RetainedRowPath m))
    (h : P.map (fun p => fun r => p r) = Q.map (fun p => fun r => p r)) : P = Q := by
  have hEval : Measurable (fun p : RetainedRowPath m => fun r => p r) :=
    Measurable.of_eval fun r => (continuous_eval_const r).measurable
  have hm : (inferInstance : MeasurableSpace (RetainedRowPath m)) =
      MeasurableSpace.pi.comap (fun p : RetainedRowPath m => fun r => p r) := by
    rw [ProbabilityTheory.ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  apply Measure.ext
  intro S hS
  change @MeasurableSet (RetainedRowPath m) inferInstance S at hS
  rw [hm] at hS
  rcases hS with ⟨T, hT, rfl⟩
  rw [← Measure.map_apply hEval hT, h, Measure.map_apply hEval hT]

theorem retimedCylinderDisintegration : RetimedCylinderDisintegrationStatement := by
  intro m R hR a b c hab hbc x
  apply retainedPathMeasure_ext
  have hEval : Measurable (fun p : RetainedRowPath m => fun r => p r) :=
    Measurable.of_eval fun r => (continuous_eval_const r).measurable
  rw [Measure.map_map hEval (measurable_observedRowPath R hR a c x),
    Measure.map_map hEval (measurable_gluedRowPath R hR a b c hab hbc x)]
  let d := clockIncrement R a b
  let split := fun w : VectorBrownianSample m =>
    ((fun i => wienerPast (d i) (w i)), (fun i => wienerFuture (d i) (w i)))
  let independent := fun uv : VectorBrownianSample m × VectorBrownianSample m =>
    ((fun i => wienerPast (d i) (uv.1 i)), (fun i => wienerPath (uv.2 i)))
  have hRender := measurable_renderSegments R a b c x
  have hSplit : Measurable split := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurable_wienerPast (d i)).comp (measurable_pi_apply i)
    · exact Measurable.of_eval fun i => (measurable_wienerFuture (d i)).comp (measurable_pi_apply i)
  have hIndependent : Measurable independent := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurable_wienerPast (d i)).comp
        ((measurable_pi_apply i).comp measurable_fst)
    · exact Measurable.of_eval fun i => measurable_wienerPath.comp
        ((measurable_pi_apply i).comp measurable_snd)
  have hLong : (fun p : RetainedRowPath m => fun r => p r) ∘ observedRowPath R hR a c x =
      renderSegments R a b c x ∘ split := by
    funext w
    exact (render_observedSegment R hR a b c hab hbc x w).symm
  have hGlued : (fun p : RetainedRowPath m => fun r => p r) ∘ gluedRowPath R hR a b c hab hbc x =
      renderSegments R a b c x ∘ independent := by
    funext uv
    exact (render_gluedSegment R hR a b c hab x uv.1 uv.2).symm
  rw [hLong, hGlued, ← Measure.map_map hRender hSplit, ← Measure.map_map hRender hIndependent]
  exact congrArg (Measure.map (renderSegments R a b c x)) (vectorWienerSplit d)

end SKUpper
