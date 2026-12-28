module
public import SpineEndpoint
public import SpineLabels
public import HeatGridSupported

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} {O : Type} [Fintype O] {T U : CompactTree (Name O)}
  {w : CompactWeights}

theorem Rearranged.coefficient_eq (e : Rearranged T U)
    (ht : T.labels = (active (O := O) ∅).val) (hw : w.left = w.right)
    (Q : CompactRow n) (μ : Paper.ParisiMeasure) (F : (O → Configuration n) → ℝ)
    (L : (O → Bool) → ℝ) (A : Labels) :
    Q.coefficient μ w F L T A = Q.coefficient μ w F L U A := by
  refine e.run_eq hw 0 (tags marks A) ?_ ?_
  · intro t u hu hn
    exact congrArg₂ (· * ·)
      (cumulant_congr (fun b S _ => hu.m_eq hn Q μ L b S))
      (hu.W_eq hn Q μ F L false A ∅)
  rw [ht,tags_labels]
  exact (active A).nodup

theorem Spine.chart_coefficient
    (a : Fin 4 → Name O) (x y : Name O) (p q : ClockLevel)
    (ht : (chart a x y p q).labels = (active (O := O) ∅).val)
    (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    {ν : Measure ClockLevel} (hν : ∀ z, ν {z} = 0)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (A : Labels) :
    Q.coefficient μ (.ofFree Q.floor ν) F L (chart a x y p q) A =
      Q.coefficient μ (.ofFree Q.floor ν) F L ((side x y p q).plug (star a p)) A :=
  (Rearranged.chart_spine a x y p q).symm.coefficient_eq ht
    (CompactWeights.ofFree_agree _ _ hν) Q μ F L A

end
end SKSharp.Heat
