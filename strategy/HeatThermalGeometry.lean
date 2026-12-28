module
public import SitesSix
public import HeatInsertionGeometry

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity CompactRow Spine

theorem nativeSideGeometry (p q : Level) :
    ¬(sideTree firstFour 4 5 p q).shareLeaf (.inl 4) (.inl 5) ∧
    (sideTree firstFour 4 5 p q).sharedLevel (.inl 4) (.inl 5)=q ∧
    (sideTree firstFour 4 5 p q).forkNodes⊆({q,p}:Finset Level) := by
  have htie : ¬q<p → ¬p<q → p=q := fun hq hp => le_antisymm (le_of_not_gt hq) (le_of_not_gt hp)
  unfold sideTree chart
  split_ifs with hq hp
  · simp [Spine.star,Spine.four,indexedForest,Spine.two,fourNames,firstFour,twig,
      shareLeaf,shareLeafForest,sharedLevel,sharedLevelForest,CompactTree.labels,forestLabels,forkNodes,forestForkNodes]
  · simp [Spine.four,indexedForest,Spine.two,fourNames,firstFour,twig,
      shareLeaf,shareLeafForest,sharedLevel,sharedLevelForest,CompactTree.labels,forestLabels,forkNodes,forestForkNodes,
      Finset.pair_comm]
  · have he := htie hq hp
    subst p
    simp [Spine.four,indexedForest,Spine.two,fourNames,firstFour,twig,CompactForest.append,
      shareLeaf,shareLeafForest,sharedLevel,sharedLevelForest,CompactTree.labels,forkNodes,forestForkNodes]

theorem nativeStarGeometry (p : Level) :
    ¬(starTree (id : Fin 4→Fin 4) p).shareLeaf (.inl 0) (.inl 1) ∧
    (starTree (id : Fin 4→Fin 4) p).sharedLevel (.inl 0) (.inl 1)=p ∧
    (starTree (id : Fin 4→Fin 4) p).forkNodes⊆({p,p}:Finset Level) ∧
    (starTree (id : Fin 4→Fin 4) p).occupied := by
  simp [starTree,Spine.star,Spine.four,indexedForest,fourNames,twig,shareLeaf,shareLeafForest,sharedLevel,
    sharedLevelForest,CompactTree.labels,forkNodes,forestForkNodes,CompactTree.occupied,
    CompactForest.occupied,CompactForest.length]

end
end SKSharp.Heat.Sites
