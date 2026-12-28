module
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
public import SKUpper.Marked.ScheduledRecords
import all SKUpper.Marked.SubdivisionObservedRecords
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private edgeProbability from SKUpper.Marked.SubdivisionObservedRecords

def independentNativePairProductV4 {m : ℕ} (F : Configuration m → ℝ)
    (z : RowRecords m IndependentGenealogy.tree) : ℝ :=
  F (spinAt (IndependentGenealogy.labels 0) z) * F (spinAt (IndependentGenealogy.labels 1) z)

theorem measurable_independentNativePairProductV4 {m : ℕ} (F : Configuration m → ℝ) :
    Measurable (independentNativePairProductV4 F) :=
  ((measurable_of_finite F).comp (measurable_observationLeafSpin _ _)).mul
    ((measurable_of_finite F).comp (measurable_observationLeafSpin _ _))

theorem sourceFutureSquare_eq_independentConditionalV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (r : Level) (x : Fin m → ℝ) (F : Configuration m → ℝ) :
    sourceFutureSquare R g 0 r x F = ∫ z, independentNativePairProductV4 F z
      ∂treeContinuation R g (IndependentGenealogy.schedule r) IndependentGenealogy.tree x := by
  let U := FiniteTerminalGenealogy.advance .leaf
  let T := FiniteTerminalGenealogy.fork U U
  let q := IndependentGenealogy.schedule r
  let B := freshEdge R g 0 r x
  let k := rowRecordKernel R q (rowScheduleKernel R q) T
  let Y := fun w => edgeField R 0 x w r
  let P : VectorBrownianSample m × RowRecords m T → ℝ := independentNativePairProductV4 F
  have hq : Antitone q := (independentPairTreeV4 r).schedule.1
  have hY : Measurable Y := (measurable_edgeField_fixed R 0 r).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun w => (g,Y w)) := measurable_const.prodMk hY
  let κ := k.comap (fun w => (g,Y w)) hm
  let := SKUpper.Subdivision.rowRecordKernel_markov_admissible R hR q hq T
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  let : IsProbabilityMeasure B := edgeProbability R hR g 0 r x r.property.1
  have hΓ : treeContinuation R g q IndependentGenealogy.tree x = B ⊗ₘ κ :=
    SKUpper.Subdivision.treeContinuation_advance_compProd R hR q hq T g x hm
  have hκ (w : VectorBrownianSample m) : κ w =
      (sourcePathLaw R g r (Y w)).prod (sourcePathLaw R g r (Y w)) := by
    dsimp only [κ]
    rw [Kernel.comap_apply,show k = rowRecordKernel R q (rowScheduleKernel R q) T from rfl,
      SKUpper.Subdivision.rowRecordKernel_apply_admissible R hR q hq]
    rfl
  obtain ⟨C,hC⟩ := (Set.finite_range fun s => ‖F s‖).bddAbove
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC ⟨fun _ => false,rfl⟩)
  have hInt : Integrable P (B ⊗ₘ κ) := Integrable.of_bound
    (measurable_independentNativePairProductV4 F).aestronglyMeasurable (C*C) (.of_forall fun z => by
      change ‖F (spinAt (IndependentGenealogy.labels 0) z) * F (spinAt (IndependentGenealogy.labels 1) z)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hC ⟨_,rfl⟩) (hC ⟨_,rfl⟩) (norm_nonneg _) hc)
  change (∫ w, (sourceConditionalMean R g r (Y w) F)^2 ∂B) = ∫ z, P z ∂treeContinuation R g q IndependentGenealogy.tree x
  rw [hΓ]
  change (∫ w, (sourceConditionalMean R g r (Y w) F)^2 ∂B) =
    ∫ z : VectorBrownianSample m × RowRecords m T, P z ∂B ⊗ₘ κ
  rw [Measure.integral_compProd hInt]
  apply integral_congr_ae
  exact .of_forall fun w => by
    change (sourceConditionalMean R g r (Y w) F)^2 = ∫ y, P (w,y) ∂κ w
    rw [hκ]
    change (sourceConditionalMean R g r (Y w) F)^2 =
      ∫ y, F y.1.2 * F y.2.2 ∂(sourcePathLaw R g r (Y w)).prod (sourcePathLaw R g r (Y w))
    let := SKUpper.Subdivision.rowRecordKernel_markov_admissible R hR q hq U
    have : IsProbabilityMeasure (sourcePathLaw R g r (Y w)) := by
      change IsProbabilityMeasure (treeContinuation R g q U (Y w))
      rw [← SKUpper.Subdivision.rowRecordKernel_apply_admissible R hR q hq U (g,Y w)]
      infer_instance
    rw [sourceConditionalMean,pow_two]
    exact (integral_prod_mul (μ := sourcePathLaw R g r (Y w)) (ν := sourcePathLaw R g r (Y w))
      (fun y : VectorBrownianSample m × Configuration m => F y.2)
      (fun y : VectorBrownianSample m × Configuration m => F y.2)).symm

theorem sourceFutureSquare_root_selfV4 {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (F : Configuration m → ℝ) :
    sourceFutureSquare R g 0 0 x F = (sourceConditionalMean R g 0 x F)^2 := by
  simp [sourceFutureSquare,edgeField_self]

theorem measurable_rootFutureSquareV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (x : Fin m → ℝ) (F : Configuration m → ℝ) :
    Measurable (fun z : Level × Couplings m => sourceFutureSquare R z.2 0 z.1 x F) := by
  let q := IndependentGenealogy.schedule
  have hq (d : ℕ) : Measurable (fun r => q r d) := by
    match d with
    | 0 => exact measurable_const
    | 1 => exact measurable_id
    | d+2 => exact measurable_const
  obtain ⟨κ,hκ,eκ⟩ := scheduledContinuation R (fun i => (hR.2.2.2 i).2.1.measurable)
    q hq IndependentGenealogy.tree
  have hκI := ((measurable_independentNativePairProductV4 F).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have h := hκI.comp (f := fun z : Level × Couplings m => (z.1,z.2,x))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have he : (fun z : Level × Couplings m => ∫ y, independentNativePairProductV4 F y ∂κ (z.1,z.2,x)) =
      fun z => sourceFutureSquare R z.2 0 z.1 x F := by
    funext z
    rw [eκ]
    exact (sourceFutureSquare_eq_independentConditionalV4 R hR z.2 z.1 x F).symm
  rw [← he]
  exact h

theorem norm_rootFutureSquare_leV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (r : Level) (x : Fin m → ℝ) (F : Configuration m → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hF : ∀ σ, ‖F σ‖ ≤ C) :
    ‖sourceFutureSquare R g 0 r x F‖ ≤ C*C := by
  rw [sourceFutureSquare_eq_independentConditionalV4 R hR]
  let q := IndependentGenealogy.schedule r
  let T := IndependentGenealogy.tree
  have hq : Antitone q := (independentPairTreeV4 r).schedule.1
  let := SKUpper.Subdivision.rowRecordKernel_markov_admissible R hR q hq T
  have : IsProbabilityMeasure (treeContinuation R g q T x) := by
    rw [← SKUpper.Subdivision.rowRecordKernel_apply_admissible R hR q hq T (g,x)]
    infer_instance
  have hk (z : RowRecords m T) : ‖independentNativePairProductV4 F z‖ ≤ C*C := by
    rw [independentNativePairProductV4,norm_mul]
    exact mul_le_mul (hF _) (hF _) (norm_nonneg _) hC
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := treeContinuation R g q T x)
    (Filter.Eventually.of_forall hk)

end SKUpper.Marked.IncidentSpatial
