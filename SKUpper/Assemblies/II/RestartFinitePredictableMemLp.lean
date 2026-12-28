module
public import SKUpper.Assemblies.II.RestartFinitePredictable

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open SpinGlass SpinGlass.Targets
open scoped BigOperators ENNReal NNReal

namespace SKUpper

set_option maxHeartbeats 950000

theorem memLp_finiteSchemeRestartPredictableCoefficient {Ω : Type} [m : MeasurableSpace Ω]
    {n k : ℕ} (F : Filtration Level m) (P : Measure Ω) [IsFiniteMeasure P]
    (s : RSBScheme k) (β t : ℝ) (disorder : Ω → Couplings n × ℝ)
    (selected : QuantitativePaper.Configuration n → Bool) (hdisorder : Measurable[F ⊥] disorder)
    (Y : Level → Ω → Field n) (hY : StronglyAdapted F Y)
    (hc : ∀ ω, Continuous (fun z => Y z ω)) (a b : Level) :
    MemLp (Function.uncurry (finiteSchemeRestartPredictableCoefficient s β t disorder selected Y))
      2 ((elapsedMeasure a b).prod P) := by
  classical
  let w (σ : QuantitativePaper.Configuration n) : ℝ := if selected σ then 1 else 0
  let data (i : ℕ) :=
    vectorRecursionJointResponseData s β t (k+1-i)
      (Classical.choice (boundedC3_vectorBackwardMean s β t w (i+1)))
  let c : ℝ := Real.sqrt ((1-t)*β^2)
  let B (i : ℕ) : ℝ := c * ((data i).jointBounds (s.m i)).responsePower
  have hB (i : ℕ) : 0 ≤ B i := mul_nonneg (Real.sqrt_nonneg _) (NNReal.coe_nonneg _)
  have hcell (i : ℕ) (p : Couplings n × ℝ) (l : Fin n) (z : Level) (y : Field n) :
      ‖finiteSchemeCellCoordinate s β t p i w l z y‖ ≤ B i := by
    let R := vectorStepResponse (((1-t)*β^2)*(s.q (i+1)-(z : ℝ))) (s.m i)
      (vectorRecursion s β t p (k+1-i)) (fun x => vectorBackwardMean s β t w (i+1) (p,x))
    have hd : ‖fderiv ℝ R y‖ ≤ ((data i).jointBounds (s.m i)).responsePower := by
      have h := (((data i).jointBounds (s.m i)).fieldBounds p).responseJets
        (((1-t)*β^2)*(s.q (i+1)-(z : ℝ))) 1 le_rfl (by omega) y
      simpa only [pow_one, VectorJointBackwardBounds.fieldBounds, norm_iteratedFDeriv_one] using h
    have h := (fderiv ℝ R y).le_opNorm (EuclideanSpace.single l 1)
    have hl : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by
      change ‖(PiLp.single 2 l (1 : ℝ) : Field n)‖ = 1
      rw [PiLp.norm_single, norm_one]
    rw [hl, mul_one] at h
    change ‖c * fderiv ℝ R y (EuclideanSpace.single l 1)‖ ≤ B i
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h.trans hd) (Real.sqrt_nonneg _)
  let K : ℝ := ∑ i ∈ Finset.range (k+2), B i
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hB i
  let ξ := finiteSchemeRestartPredictableCoefficient s β t disorder selected Y
  have hcoord (z : Level) (ω : Ω) (l : Fin n) : ‖ξ z ω l‖ ≤ K := by
    let f (i : ℕ) : ℝ := (Ioc (finiteSchemePredictableBoundary s i)
      (finiteSchemePredictableBoundary s (i+1))).indicator
        (fun r => finiteSchemeCellCoordinate s β t (disorder ω) i w l r (Y r ω)) z
    change ‖∑ i ∈ Finset.range (k+2), f i‖ ≤ _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : z ∈ Ioc (finiteSchemePredictableBoundary s i)
      (finiteSchemePredictableBoundary s (i+1))
    · rw [show f i = _ from indicator_of_mem hz _]
      exact hcell i _ _ _ _
    · rw [show f i = 0 from indicator_of_notMem hz _, norm_zero]
      exact hB i
  have hbound (u : Level × Ω) : ‖(Function.uncurry ξ) u‖ ≤
      Real.sqrt (∑ _l : Fin n, K^2) := by
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hcoord u.1 u.2 l) 2)
  have hpred := stronglyPredictable_finiteSchemeRestartPredictableCoefficient
    F s β t disorder selected hdisorder Y hY hc
  have hle : F.predictable ≤ (inferInstance : MeasurableSpace (Level × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun _ hA => (measurableSet_singleton _).prod (F.le ⊥ _ hA))
      (fun q _ hA => measurableSet_Ioi.prod (F.le q _ hA))
  have hmeas : Measurable (Function.uncurry ξ) := hpred.measurable.mono hle le_rfl
  let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let : IsFiniteMeasure (elapsedMeasure a b) := by unfold elapsedMeasure; infer_instance
  exact MemLp.of_bound hmeas.aestronglyMeasurable _ (.of_forall hbound)

end SKUpper
