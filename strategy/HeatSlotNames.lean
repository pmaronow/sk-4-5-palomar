module
public import HeatSlotPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path

variable {X : Type} (D : Trial)

set_option backward.isDefEq.respectTransparency false in
theorem readSlot_one (p q : Level) (T U : CompactTree X) (A : Multiset X) (M : Finset X)
    (x : X) (hx : x∈M) (hT : x∈T.labels)
    (hc : ((twoSlots p q T U).plug (.leaf A)).labels.count x=1)
    (ω : Sample D) (y : SideOutcome D.N (twoSlots p q T U)) :
    readAssignment (readNames M ((twoSlots p q T U).sideSpinShape A)
      ((twoSlots p q T U).readPhysicalLeaf D A (ω,y))) x = readName (shapeOf T).1 (slotOneRead D p q T U y) x := by
  let S := twoSlots p q T U
  let t := (shapeOf T).1
  let s := slotOneRead D p q T U y
  have hm : x∈shapeLabels t := by rw [← labels_realize t (shapeOf T).2,realize_shapeOf]; exact hT
  have hN : (shapeLabels (S.sideSpinShape A)).count x≤1 := by rw [sideSpinShape_labels,hc]
  have h₀ : (shapeLabels t).count x≤1 := by
    rw [← labels_realize t (shapeOf T).2,realize_shapeOf]
    have h' : (U.labels+T.labels+A).count x=1 := by
      simpa only [twoSlots,slot,plug_labels,labels,CompactTree.labels,CompactTree.forestLabels,add_zero,zero_add,
        add_comm T.labels,← add_assoc] using hc
    simp only [count_add] at h'
    omega
  obtain ⟨τ,hτ⟩ := occurs_exists x t s hm
  rw [read_mem _ hx,readName_of_occurs _ _ _ h₀ hτ]
  exact readName_of_occurs _ _ _ hN (.inl (.inr (.inl (.inl hτ))))

set_option backward.isDefEq.respectTransparency false in
theorem readSlot_two (p q : Level) (T U : CompactTree X) (A : Multiset X) (M : Finset X)
    (x : X) (hx : x∈M) (hU : x∈U.labels)
    (hc : ((twoSlots p q T U).plug (.leaf A)).labels.count x=1)
    (ω : Sample D) (y : SideOutcome D.N (twoSlots p q T U)) :
    readAssignment (readNames M ((twoSlots p q T U).sideSpinShape A)
      ((twoSlots p q T U).readPhysicalLeaf D A (ω,y))) x = readName (shapeOf U).1 (slotTwoRead D p q T U y) x := by
  let S := twoSlots p q T U
  let t := (shapeOf U).1
  let s := slotTwoRead D p q T U y
  have hm : x∈shapeLabels t := by rw [← labels_realize t (shapeOf U).2,realize_shapeOf]; exact hU
  have hN : (shapeLabels (S.sideSpinShape A)).count x≤1 := by rw [sideSpinShape_labels,hc]
  have h₀ : (shapeLabels t).count x≤1 := by
    rw [← labels_realize t (shapeOf U).2,realize_shapeOf]
    have h' : (U.labels+T.labels+A).count x=1 := by
      simpa only [twoSlots,slot,plug_labels,labels,CompactTree.labels,CompactTree.forestLabels,add_zero,zero_add,
        add_comm T.labels,← add_assoc] using hc
    simp only [count_add] at h'
    omega
  obtain ⟨τ,hτ⟩ := occurs_exists x t s hm
  rw [read_mem _ hx,readName_of_occurs _ _ _ h₀ hτ]
  exact readName_of_occurs _ _ _ hN (.inl (.inr (.inr (.inr (.inl (.inl hτ))))))

theorem readTwig {n : ℕ} (x : X) (z : Configuration n) :
    readName (shapeOf (CompactTree.twig x)).1 z x = z := by
  apply readName_of_occurs
  · simp [shapeOf,CompactTree.twig,shapeLabels]
  · exact ⟨mem_cons_self ..,rfl⟩

theorem readPairSlot_left {n : ℕ} (p : Level) {x y : X} (hxy : x≠y)
    (z : Outcome (Configuration n) (shapeOf (pairSlot p x y)).1) :
    readName (shapeOf (pairSlot p x y)).1 z x = z.1 := by
  apply readName_of_occurs
  · simp [shapeOf,forestShapeOf,shapeLabels,forestShapeLabels,CompactTree.twig,two,hxy]
  · exact .inl ⟨mem_cons_self ..,rfl⟩

theorem readPairSlot_right {n : ℕ} (p : Level) {x y : X} (hxy : x≠y)
    (z : Outcome (Configuration n) (shapeOf (pairSlot p x y)).1) :
    readName (shapeOf (pairSlot p x y)).1 z y = z.2.1 := by
  apply readName_of_occurs
  · simp [shapeOf,forestShapeOf,shapeLabels,forestShapeLabels,CompactTree.twig,two,hxy.symm]
  · exact .inr (.inl ⟨mem_cons_self ..,rfl⟩)

end
end SKSharp.Heat.Spine
