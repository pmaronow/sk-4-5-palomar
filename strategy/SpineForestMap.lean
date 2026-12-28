module
public import ShortThermalWarpNames
public import HeatChartFactor

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

open ProbabilityTheory QuantitativePaper QuantitativeFollowup CompactShape

variable {n : ℕ} {M : Finset X}

variable {Y : Type}

namespace Spine

def forestValue (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (P : CompactForest X) (F : (X → Configuration n) → ℝ)
    (z : AnisotropicObservationState n) :=
  ∫ σ, F (readForkChild P σ) ∂forestKernel D μ a (forestShapeOf P).1 (forestShapeOf P).2 z

lemma forestValue_realize (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (t : CompactForestShape X) (q : forestClocks t)
    (F : (X → Configuration n) → ℝ) (z : AnisotropicObservationState n) :
    forestValue D μ a (realizeForest t q) F z =
      ∫ σ, F (readName (.fork t) σ) ∂forestKernel D μ a t q z := by
  let J (u : (t : CompactForestShape X) ×' forestClocks t) : ℝ :=
    ∫ σ, F (readName (.fork u.1) σ) ∂forestKernel D μ a u.1 u.2 z
  exact congrArg J (forestShapeOf_realize t q)

theorem forestValue_rename (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (P : CompactForest X) (hn : (forestLabels P).Nodup)
    (e : X → Y) (he : Function.Injective e)
    (F : (X → Configuration n) → ℝ) (z : AnisotropicObservationState n) :
    forestValue D μ a (P.rename e) (fun σ => F (σ ∘ e)) z = forestValue D μ a P F z := by
  let t := (forestShapeOf P).1
  let q := (forestShapeOf P).2
  have hT : realizeForest t q = P := realize_forestShapeOf P
  have hc (x : X) : (shapeLabels (.fork t)).count x ≤ 1 := by
    change (forestShapeLabels t).count x ≤ 1
    rw [← labels_realizeForest t q,hT]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  rw [← show realizeForest (renameForest e t) (renameForestClocks e t q) = P.rename e from
      (realizeForest_rename _ _ _).trans (congrArg (CompactForest.rename e) hT),
    forestValue_realize,← hT,forestValue_realize,← forestKernel_rename,
    Kernel.map_apply _ (renameForestOutcome (S := Configuration n) e t).measurable]
  let _ := forestOutcomeSingleton (S := Configuration n) (renameForest e t)
  have hf : Measurable (fun σ : ForestOutcome (Configuration n) (renameForest e t) =>
      F (readName (.fork (renameForest e t)) σ ∘ e)) := measurable_of_finite _
  rw [integral_map (renameForestOutcome (S := Configuration n) e t).measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun σ => congrArg F (funext fun x =>
    readName_rename e he x (.fork t) σ (hc x)))

end Spine

end
end SKSharp.Heat
