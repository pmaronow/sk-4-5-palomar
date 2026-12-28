module
public import ShortThermalPhysicalGeometry
public import ShortThermalNamedEarlier

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem activeArm_rearranged (p : Level) {T U : CompactTree FourNames} (h : Rearranged T U) :
    Rearranged (activeArm p T) (activeArm p U) :=
  .inside p .nil (.cons (.twig 1) (.cons (.twig 2) (.cons (.twig 3) .nil))) h

theorem activeArm_twig_realize (p t q : Level) :
    Rearranged (activeArm p (laterOnNew 0 4 5 t q))
      (realize (rename twigContinuationNames parallelShape)
        (renameClocks twigContinuationNames parallelShape (parallelReadClocks p t q))) := by
  apply activeArm_rearranged
  exact .swap t .nil (.cons (.twig 0) .nil)
    (.cons (.branchAt q 5 (.twig 4)) .nil) .nil

theorem activeArm_twig_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) :
    physicalNamedResponse D ht q (activeArm p (laterOnNew 0 4 5 t q)) = laterTwig D p t q := by
  unfold physicalNamedResponse
  rw [(activeArm_twig_realize p t q).namedEval_eq _ _ _ (by simp [activeArm,laterOnNew,CompactTree.branchAt,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,Multiset.nodup_cons]),
    CompactTree.namedEval_rename,CompactTree.namedEval_realize]
  · exact twigNamed_sharedLeaf_payoff D hN ht hpt htq
  · intro x
    convert parallelShape_count_le_one x using 2

theorem activeArm_tie_realize (p q : Level) :
    Rearranged (activeArm p (newAtRetainedSplit 0 4 5 q))
      (realize (rename continuationNames parallelShape)
        (renameClocks continuationNames parallelShape (parallelReadClocks p q q))) := by
  apply activeArm_rearranged
  refine (Rearranged.swap q .nil (.cons (.twig 5) .nil) (.cons (.twig 0) .nil) (.cons (.twig 4) .nil)).trans ?_
  exact (Rearranged.flat q .nil (.cons (.twig 0) (.cons (.twig 5) .nil)) (.cons (.twig 4) .nil)).symm

theorem activeArm_tie_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p q : Level}
    (hpq : p ≤ q) :
    physicalNamedResponse D ht q (activeArm p (newAtRetainedSplit 0 4 5 q)) =
      centeredCovariance D p q := by
  unfold physicalNamedResponse
  rw [(activeArm_tie_realize p q).namedEval_eq _ _ _ (by simp [activeArm,newAtRetainedSplit,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,Multiset.nodup_cons]),
    CompactTree.namedEval_rename,CompactTree.namedEval_realize]
  · refine (integral_congr_ae (.of_forall fun σ => ?_)).trans
      (coincidentParallel_sharedLeaf_payoff D hN ht hpq)
    simp only [thermalSpinTest, parallelSpinAt_read]
    rfl
  · intro x
    convert parallelShape_count_le_one x using 2

theorem activeArm_early_realize (p q u : Level) (isNew : Bool)
    (hOld : isNew = false → u = q) :
    Rearranged (CompactTree.branchAt p 4 (activeArm q (armAttachment 0 5 (if isNew then some u else none))))
      (realize (rename continuationNames (earlyNamedShape isNew))
        (renameClocks continuationNames _ (earlyNamedClocks isNew p q u))) := by
  cases isNew
  · have he := hOld rfl
    subst u
    refine (Rearranged.branch ?_ _ _)
    have hSwap : armAttachment (0:FourNames) 5 none = .leaf (0 ::ₘ 5 ::ₘ 0) :=
      congrArg CompactTree.leaf (Multiset.cons_swap 5 0 0)
    simp only [Bool.false_eq_true, ↓reduceIte, hSwap]
    exact (Rearranged.flat q .nil (.cons (.leaf (0 ::ₘ 5 ::ₘ 0)) .nil)
      (.cons (.twig 1) (.cons (.twig 2) (.cons (.twig 3) .nil)))).symm
  · exact .refl _

theorem activeArm_early_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) (isNew : Bool) (hOld : isNew = false → u = q) :
    physicalNamedResponse D ht p
      (CompactTree.branchAt p 4 (activeArm q (armAttachment 0 5 (if isNew then some u else none)))) =
        residualCovariance D p q q - (if isNew then residualCovariance D p q u else 0) := by
  unfold physicalNamedResponse
  have hn : (CompactTree.branchAt p 4 (activeArm q
      (armAttachment 0 5 (if isNew then some u else none)))).labels.Nodup := by
    cases isNew <;> simp [activeArm,armAttachment,CompactTree.branchAt,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels,Multiset.nodup_cons]
  rw [(activeArm_early_realize p q u isNew hOld).namedEval_eq _ _ _ hn,
    CompactTree.namedEval_rename, CompactTree.namedEval_realize]
  · exact earlyNamed_sharedLeaf_payoff D hN ht isNew hpq hqu
  · intro x
    cases isNew <;> fin_cases x <;> simp [earlyNamedShape,decorateShape,decorateForestShape,earlyNames,
      earlyShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,earlySide,shapeLabels,forestShapeLabels]

end
end SKSharp.Thermal
