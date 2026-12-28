module
public import SKUpper.MarkedAdapters.FiniteProfilePhysicalPairV4
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Classical
namespace SKUpper.Marked
open private rowTestValue_pair_bound from SKUpper.MarkedAdapters.RetainedIndependentPairV4

theorem measurable_independentPairPhysicalCutV4 (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (color : Fin 2) :
    Measurable (fun r : Level => rowTestValue D R (independentPairTreeV4 r)
      (independentPairTestV4 D color r)) := by
  let T := IndependentGenealogy.tree
  let q (w : Level) := IndependentGenealogy.schedule w
  have hq (d : ℕ) : Measurable (fun w => q w d) := by
    match d with
    | 0 => exact measurable_const
    | 1 => exact measurable_id
    | d+2 => exact measurable_const
  let N := (D.N-1)+2
  let K : Kernel Level (RawSample N T) := ⟨_,scheduledRawLaw R hr q hq T⟩
  let _ : IsMarkovKernel K := ⟨fun w => (normalizedRowLawsV3.1 N R hr).2.2.2.2.2.2.2
    2 (q w) T rfl (independentPairTreeV4 w).schedule.1 rfl⟩
  let read (i : Fin 2) (z : Level × RawSample N T) := spinAt (E := VectorBrownianSample N) (IndependentGenealogy.labels i) z.2.2
  have hs (i : Fin 2) : Measurable (read i) :=
    (measurable_observationLeafSpin T (IndependentGenealogy.labels i)).comp (measurable_snd.comp measurable_snd)
  let Z := fun z : Level × RawSample N T => sourcePairTest D color (sourceDefect D) z.1 (read 0 z) (read 1 z)
  have hsg (i : Fin 2) := (Measurable.of_discrete (f := sourceProbeFeature D color)).comp (hs i)
  have hov := (Measurable.of_discrete (f := Function.uncurry (sourceRestOverlap D))).comp ((hs 0).prodMk (hs 1))
  have he := (measurable_extendedMean D).comp (measurable_fst : Measurable (Prod.fst : Level × RawSample N T → Level))
  have hZ : Measurable Z := ((hsg 0).mul (hsg 1)).mul (hov.sub he)
  exact (hZ.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem integrable_independentPairPhysicalCutV4 (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (color : Fin 2) :
    Integrable (fun r : Level => rowTestValue D R (independentPairTreeV4 r)
      (independentPairTestV4 D color r)) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) :=
  (integrable_const (2:ℝ)).mono' (measurable_independentPairPhysicalCutV4 D R hr color).aestronglyMeasurable
    (.of_forall fun r => by rw [Real.norm_eq_abs]; exact rowTestValue_pair_bound D R hr _ color r)

theorem independentPairLabeledTestV4 (D : Trial) (color : Fin 2) (cut mark : Level)
    (σ : SourceSpin D × SourceSpin D) :
    finiteProfileLabeledTestV4 D (independentPairTreeV4 cut) (independentPairTestV4 D color mark) σ =
      sourcePairTest D color (sourceDefect D) mark σ.1 σ.2 := rfl

end SKUpper.Marked
