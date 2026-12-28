module
public import SKUpper.Marked.SubdivisionObservedRecords

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace SKUpper.Subdivision

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def prependObservedPaths {m : ℕ} {I : Type} (b : Level) (path : Level → Fin m → ℝ)
    (child : I → Configuration m × (Level → Fin m → ℝ)) (i : I) :
    Configuration m × (Level → Fin m → ℝ) :=
  ((child i).1, fun r => if r ≤ b then path r else (child i).2 r)

theorem measurable_prependObservedPaths {m : ℕ} {I : Type} (b : Level) (path : Level → Fin m → ℝ) :
    Measurable (prependObservedPaths (I := I) b path) := by
  apply Measurable.of_eval
  intro i
  refine ((measurable_pi_apply i).fst).prodMk (Measurable.of_eval ?_)
  intro r
  by_cases hr : r ≤ b
  · simp only [ite_eq_left hr]
    exact measurable_const
  · simp only [ite_eq_right hr]
    exact (measurable_pi_apply r).comp (measurable_pi_apply i).snd

theorem observePaths_advance {m d : ℕ} {I : Type} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (label : I → SpinAddress T) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) (z : Records (VectorBrownianSample m) (Configuration m) T) :
    observePaths R q (.advance T) label x (w,z) =
      prependObservedPaths (q d) (observedSegment R (q (d + 1)) (q d) x w)
        (observePaths R q T label (edgeField R (q (d + 1)) x w (q d)) z) := by
  funext i
  rfl

theorem observePaths_advance_congr {m d e : ℕ} {I : Type}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (q p : ℕ → Level) (hq : Antitone q) (hp : Antitone p)
    (T : FiniteTerminalGenealogy d) (U : FiniteTerminalGenealogy e)
    (lt : I → SpinAddress T) (lu : I → SpinAddress U)
    (ha : p (e + 1) = q (d + 1)) (hb : p e = q d)
    (hchild : ∀ y, (treeContinuation R g q T y).map (observePaths R q T lt y) =
      (treeContinuation R g p U y).map (observePaths R p U lu y)) (x : Fin m → ℝ) :
    (treeContinuation R g q (.advance T) x).map (observePaths R q (.advance T) lt x) =
      (treeContinuation R g p (.advance U) x).map (observePaths R p (.advance U) lu x) := by
  let a := q (d + 1)
  let b := q d
  let E := fun w : VectorBrownianSample m => (g, edgeField R a x w b)
  let D := fun w : VectorBrownianSample m => (g, edgeField R (p (e + 1)) x w (p e))
  have hE : Measurable E := measurable_const.prodMk
    ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id))
  have hD : Measurable D := measurable_const.prodMk
    ((measurable_edgeField_fixed R (p (e + 1)) (p e)).comp (measurable_const.prodMk measurable_id))
  have hμ : freshEdge R g (p (e + 1)) (p e) x = freshEdge R g a b x := by rw [ha, hb]
  have hDE (w : VectorBrownianSample m) : D w = E w := by simp only [D, E, a, b, ha, hb]
  have hprob := freshEdge_normalization_closed
    (freshEdgeNormalization_of_retainedPotentials Marked.retainedDyadicPotentialLocalUniform
      Marked.rowPotentialJointContinuity) hR
  have : IsProbabilityMeasure (freshEdge R g a b x) := hprob g a b x (hq (Nat.le_succ d))
  have : IsProbabilityMeasure (freshEdge R g (p (e + 1)) (p e) x) :=
    hprob g _ _ x (hp (Nat.le_succ e))
  have := rowRecordKernel_markov_admissible R hR q hq T
  have := rowRecordKernel_markov_admissible R hR p hp U
  let A := observePaths R q (.advance T) lt x
  let B := observePaths R p (.advance U) lu x
  have hA : Measurable A :=
    (measurable_observePaths R q (.advance T) lt).comp (measurable_const.prodMk measurable_id)
  have hB : Measurable B :=
    (measurable_observePaths R p (.advance U) lu).comp (measurable_const.prodMk measurable_id)
  change (treeContinuation R g q (.advance T) x).map A =
    (treeContinuation R g p (.advance U) x).map B
  rw [treeContinuation_advance_compProd R hR q hq T g x hE,
    treeContinuation_advance_compProd R hR p hp U g x hD]
  ext s hs
  rw [Measure.map_apply hA hs, Measure.map_apply hB hs, Measure.compProd_apply (hA hs),
    Measure.compProd_apply (hB hs), hμ]
  apply lintegral_congr
  intro w
  let pay := prependObservedPaths (I := I) b (observedSegment R a b x w)
  have hpay : Measurable pay := measurable_prependObservedPaths b _
  let L := observePaths R q T lt (E w).2
  let M := observePaths R p U lu (E w).2
  have hL : Measurable L :=
    (measurable_observePaths R q T lt).comp (measurable_const.prodMk measurable_id)
  have hM : Measurable M :=
    (measurable_observePaths R p U lu).comp (measurable_const.prodMk measurable_id)
  have hAs : Prod.mk w ⁻¹' A ⁻¹' s = L ⁻¹' pay ⁻¹' s := by
    ext z
    change A (w,z) ∈ s ↔ pay (L z) ∈ s
    rw [show A (w,z) = pay (L z) from observePaths_advance R q T lt x w z]
  have hBs : Prod.mk w ⁻¹' B ⁻¹' s = M ⁻¹' pay ⁻¹' s := by
    ext z
    change B (w,z) ∈ s ↔ pay (M z) ∈ s
    have heq : B (w,z) = pay (M z) := by
      simpa only [B, M, pay, a, b, E, ha, hb] using observePaths_advance R p U lu x w z
    rw [heq]
  rw [Kernel.comap_apply, Kernel.comap_apply]
  change (rowRecordKernel R q (rowScheduleKernel R q) T (E w)) _ =
    (rowRecordKernel R p (rowScheduleKernel R p) U (D w)) _
  rw [hDE w, rowRecordKernel_apply_admissible R hR q hq T (E w),
    rowRecordKernel_apply_admissible R hR p hp U (E w), hAs, hBs,
    ← Measure.map_apply hL (hpay hs), ← Measure.map_apply hM (hpay hs)]
  exact congrArg (fun μ => μ (pay ⁻¹' s)) (hchild (E w).2)

end SKUpper.Subdivision
