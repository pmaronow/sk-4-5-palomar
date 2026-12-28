module
public import SX.Errors.Statements.Slots

public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.CompactShape Heat.Spine Heat.Placement Heat.Sites Heat.MarkedNames

theorem errSlotsPlacement : SlotsPlacementStatement := by
  intro X D S p q R a b hn i ho hab hc ht
  let c : SidePairSlot p q S := ⟨R, i, ho, a, b, hab, hc, ht⟩
  have h : ∀ w z, c.charge D w z = errSlotRead D S q a b w z :=
    fun w z => c.charge_eq_names D w z hn
  refine ⟨c, rfl, rfl, h, ?_⟩
  intro hN hρ w k
  simp_rw [← h]
  exact c.charge_marginal D hN hρ w k

theorem errSlotsDirect_of_placement (h : SlotsPlacementStatement) : SlotsDirectStatement := by
  intro X D S p q a b hn hq hab i
  refine h X D S p q (Spine.two a b) a b hn ?_ ?_ hab ?_ (.inr ⟨min_eq_right hq, ?_⟩)
  · rw [min_eq_right hq]
    exact i
  · exact ⟨trivial, trivial, trivial⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf, forestShapeLabels, shapeLabels, hab]
    · obtain rfl := Finset.mem_singleton.mp hz
      simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf, forestShapeLabels, shapeLabels, hab.symm]
  · simp [Spine.two, CompactTree.twig, CompactForest.trimKeep, CompactTree.trimKeep]

theorem errSlotsComb_of_parts (hLabels : SlotsCombLabelsStatement)
    (hLocate : SlotsCombLocateStatement) (hDirect : SlotsDirectStatement) : SlotsCombStatement := by
  intro X D p B hB
  obtain ⟨hS, hd⟩ := hLabels X B
  have hn : (forestShapeLabels (comb B).sideShape).Nodup := by
    rw [hS]
    exact hB.1
  refine ⟨hn, ?_⟩
  intro z hz
  obtain ⟨i⟩ := hLocate X B z hz
  exact hDirect X D _ p _ _ _ hn (hB.2 z hz) (hd hB.1 z hz) i

theorem errSlotsJointList_of_parts (hComb : SlotsCombStatement)
    (hNames : SlotsJointNamesStatement) : SlotsJointListStatement :=
  fun D j u p h => hComb _ D p _ (hNames j u p h)

theorem errSlotsAugment_of_parts (hComb : SlotsCombStatement)
    (hNames : SlotsJointNamesStatement) (hRename : SlotsRenameStatement) : SlotsAugmentStatement := by
  intro D j u t p hu htp
  let e := jointInclusion (JointName j)
  apply hComb
  apply hRename _ _ _ (renameObserved_injective e.injective) _ t p _ _ (hNames j u t hu) htp
  · simp
  · rintro ⟨x,hx⟩
    cases x <;> cases hx
  · rintro ⟨x,hx⟩
    cases x <;> cases hx

theorem errSlotsTiedSeed_of_parts (hJoint : SlotsJointListStatement)
    (hAug : SlotsAugmentStatement) : SlotsTiedSeedStatement := by
  intro D q t p hqt htp M C
  exact ⟨hJoint D 0 (fun _ => t) t (fun _ => le_rfl),
    hAug D 0 (fun _ => t) t p (fun _ => le_rfl) htp,
    hJoint D 1 (fun _ => q) t (fun _ => hqt),
    hAug D 1 (fun _ => q) t p (fun _ => hqt) htp⟩

theorem errSlots_of_jointList (h : SlotsJointListStatement) : JointSlotsStatement := by
  intro D j x hx S
  have hp : ∀ i, x.1 i ≤ x.2 := fun i =>
    (List.pairwise_append.mp hx.1).2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (by simp)
  obtain ⟨hn, hslot⟩ := h D j x.1 x.2 hp
  refine ⟨hn, ?_⟩
  intro i
  obtain ⟨c,ha,hb,hc,_⟩ := hslot (x.1 i,.inl (some i,false),.inl (some i,true))
    (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact ⟨c,ha,hb,hc⟩

theorem errSlots_of_parts (hLabels : SlotsCombLabelsStatement)
    (hLocate : SlotsCombLocateStatement) (hNames : SlotsJointNamesStatement) : JointSlotsStatement :=
  errSlots_of_jointList (errSlotsJointList_of_parts
    (errSlotsComb_of_parts hLabels hLocate (errSlotsDirect_of_placement errSlotsPlacement)) hNames)

end
end SKSharp
