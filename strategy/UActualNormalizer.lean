module
public import UActualJet
public import SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
import all SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper SKUpper.Marked
open scoped Classical

namespace SKSharp
noncomputable section

open private withinFamily raw_eval_split sourceAxis_at_base from SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2

def ActualSourceRootHeatOn (D : Trial) : Prop :=
    ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2),
      let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
      let pair := fun w => graftValue D ζ color
        (pairGraft ((choices k H).independent w).original) (fun _ => 1)
      let charge := D.s * ∫ w, pair w ∂freeRanks D.s
      HasDerivWithinAt Z (-(Z (ζ color : ℝ)) * (incidentVariance D / 2 * charge))
        (Icc 0 1) (ζ color : ℝ)

def ActualSourceNumeratorHeatOn (D : Trial) : Prop :=
    ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k),
      let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
      let F := { rankedSourceTests D (choices k H) ζ color P with independent := fun _ => 0 }
      HasDerivWithinAt (fun x => Z x * originalTestValue D (sourceAxis ζ color x) H.original P)
        (Z (ζ color : ℝ) * (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F))
        (Icc 0 1) (ζ color : ℝ)

theorem actualRawDerivative (D : Trial) (clock : VarianceClockGeometry D)
    (denominator : ActualSourceRootHeatOn D) (numerator : ActualSourceNumeratorHeatOn D) :
    ActualSourceAxisDerivativeOn D := by
  intro choices realized k H hk ζ color P
  let x₀ : ℝ := ζ color
  let A := choices k H
  let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
  let M := fun x => originalTestValue D (sourceAxis ζ color x) H.original P
  let W := withinFamily A (fun B => graftValue D ζ color (addressedGraft B) P)
  let α := incidentVariance D / 2
  let pair := fun w => graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
  let c := D.s * ∫ w, pair w ∂freeRanks D.s
  have hz : HasDerivWithinAt Z (-(Z x₀) * (α*c)) (Icc 0 1) x₀ :=
    denominator choices realized k H hk ζ color
  have hd : HasDerivWithinAt (fun x => Z x * M x)
      (Z x₀ * (α * rankedSourceEvaluation D H.skeleton W)) (Icc 0 1) x₀ :=
    numerator choices realized k H hk ζ color P
  have hpos (x : ℝ) : Z x ≠ 0 :=
    (rowRoot_integrable_of_admissible _ ((rows_of_clockGeometry D clock).1 (sourceAxis ζ color x))).1.2.ne'
  have hquot := hd.div hz (hpos x₀)
  have hvalue (x : ℝ) : Z x * M x / Z x = M x := mul_div_cancel_left₀ _ (hpos x)
  have hdM := hquot.congr_of_mem (f₁ := M) (fun x _ => (hvalue x).symm) (ζ color).property
  have hbase : M x₀ = originalTestValue D ζ H.original P := by
    dsimp only [M, x₀]
    rw [sourceAxis_at_base]
  refine hdM.congr_deriv ?_
  rw [raw_eval_split, ← hbase]
  change (Z x₀ * (α * rankedSourceEvaluation D H.skeleton W) * Z x₀ -
    Z x₀ * M x₀ * (-(Z x₀) * (α*c))) / (Z x₀)^2 =
    α * (rankedSourceEvaluation D H.skeleton W + M x₀ * c)
  field_simp [hpos x₀]
  ring

end
end SKSharp
