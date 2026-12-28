module
public import ShortThermalNamedOldNew
public import ShortThermalTwig

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def parallelSpinAt {n : ℕ} (σ : ParallelOutcome n) (i : Fin 6) : Configuration n :=
  ![parallelAnchor σ,parallelNewQ σ,parallelNewU σ,parallelB σ,parallelC σ,parallelD σ] i

set_option maxHeartbeats 640000 in
theorem parallelSpinAt_read {n : ℕ} (σ : ParallelOutcome n) (i : Fin 6) :
    readName parallelShape σ i = parallelSpinAt σ i := by
  apply readName_of_occurs _ _ _ (by
    fin_cases i <;> simp [parallelShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,
      shapeLabels,forestShapeLabels])
  fin_cases i <;>
    simp [parallelShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,occurs,occursForest,
      parallelSpinAt,parallelAnchor,parallelNewQ,parallelNewU,parallelB,parallelC,parallelD]

theorem parallelNamed_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, namedOverlapTest (0:Fin 6) 4 5 1 2 (expectedSelfOverlap D q) parallelShape σ
      ∂parallelTrialLaw D ht p q u) = laterTwoNew D p q u := by
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans
    (parallel_sharedLeaf_payoff D hN ht hpq hqu)
  simp only [namedOverlapTest, parallelSpinAt_read]
  rfl

theorem twigNamed_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) :
    (∫ σ, namedOverlapTest (1:Fin 6) 4 5 0 2 (expectedSelfOverlap D q) parallelShape σ
      ∂parallelTrialLaw D ht p t q) = laterTwig D p t q := by
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans
    (twig_sharedLeaf_payoff D hN ht hpt htq)
  simp only [namedOverlapTest, parallelSpinAt_read]
  rfl

theorem namedOverlapTest_flip {X : Type} {n : ℕ} (A C D x y : X) (g : ℝ)
    (t : CompactShape X) (σ : Outcome (Configuration n) t) :
    namedOverlapTest D C A x y g t σ = - namedOverlapTest A C D x y g t σ := by
  unfold namedOverlapTest
  ring

theorem namedOverlapTest_swap {X : Type} {n : ℕ} (A C D x y : X) (g : ℝ)
    (t : CompactShape X) (σ : Outcome (Configuration n) t) :
    namedOverlapTest A C D y x g t σ = namedOverlapTest A C D x y g t σ := by
  unfold namedOverlapTest overlap
  simp only [mul_comm (Paper.spinSign (readName t σ y _)) (Paper.spinSign (readName t σ x _))]

end
end SKSharp.Thermal
