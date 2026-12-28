module
public import ShortThermalNamedLaw
public import ShortThermalNamedOldNew
public import ShortThermalNamedLater
public import ShortThermalExactIncidence

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

abbrev FourNames := Fin 6

def originalArm (i : Fin 4) : CompactTree FourNames :=
  CompactTree.twig (Fin.castLE (by decide : 4 ≤ 6) i)

def observedFour (p : Level) : CompactTree FourNames := indexedFork p originalArm

def activeArm (p : Level) (T : CompactTree FourNames) : CompactTree FourNames :=
  .fork p (.cons T (.cons (.twig 1) (.cons (.twig 2) (.cons (.twig 3) .nil))))

theorem activeArm_update (p : Level) (T : CompactTree FourNames) :
    indexedFork p (Function.update originalArm 0 T) = activeArm p T := rfl

def thermalSpinTest {n : ℕ} (g : ℝ) (z : FourNames → Configuration n) : ℝ :=
  (overlap n (z 4) (z 5)-g)*(overlap n (z 0) (z 2)-overlap n (z 3) (z 2))

def physicalNamedResponse (D : Trial) (ht : 0 < D.ρ) (q : Level) (T : CompactTree FourNames) : ℝ :=
  T.namedEval (trialCompleted D ht) D.profile.val D.s (thermalSpinTest (expectedSelfOverlap D q))

theorem activeArm_oldNew_realize (p q : Level) :
    activeArm p (oldThenNew 0 4 5 q) = realize oldNewNamedShape (oldNewNamedClocks p q) := by
  exact congrArg (fun A : Multiset FourNames => activeArm p (.branchAt q 5 (.leaf A)))
    (Multiset.cons_swap 4 0 0)

theorem activeArm_oldNew_read (D : Trial) (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q) :
    physicalNamedResponse D ht q (activeArm p (oldThenNew 0 4 5 q)) = laterOldNew D p q := by
  rw [activeArm_oldNew_realize,physicalNamedResponse,CompactTree.namedEval_realize]
  exact oldNewNamed_sharedLeaf_payoff D ht hpq

def continuationNames : FourNames ≃ FourNames where
  toFun := ![0,4,5,1,2,3]
  invFun := ![0,3,4,5,1,2]
  left_inv := by decide
  right_inv := by decide

def twigContinuationNames : FourNames ≃ FourNames where
  toFun := ![4,0,5,1,2,3]
  invFun := ![1,3,4,5,0,2]
  left_inv := by decide
  right_inv := by decide

def parallelReadClocks (p q u : Level) : clocks parallelShape :=
  leafSpineClocks (0:Fin 6) [2] [1] [3,4,5] p q u

theorem activeArm_parallel_realize (p q u : Level) :
    activeArm p (laterOnOld 0 4 5 q u) =
      realize (rename continuationNames parallelShape)
        (renameClocks continuationNames parallelShape (parallelReadClocks p q u)) := rfl

theorem parallelShape_count_le_one (x : FourNames) : (shapeLabels parallelShape).count x ≤ 1 := by
  fin_cases x <;> simp [parallelShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,
    shapeLabels,forestShapeLabels]

theorem activeArm_parallel_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    physicalNamedResponse D ht q (activeArm p (laterOnOld 0 4 5 q u)) = laterTwoNew D p q u := by
  rw [activeArm_parallel_realize,physicalNamedResponse,CompactTree.namedEval_rename,CompactTree.namedEval_realize]
  · exact parallelNamed_sharedLeaf_payoff D hN ht hpq hqu
  · intro x
    convert parallelShape_count_le_one x using 2

end
end SKSharp.Thermal
