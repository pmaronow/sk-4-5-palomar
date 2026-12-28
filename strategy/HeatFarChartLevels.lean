module
public import HeatFarGeometry
public import HeatFarLeafChart

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactTree

variable {X : Type}

structure FourDistinct (a b x y : X) : Prop where
  ab : a≠b
  ax : a≠x
  ay : a≠y
  bx : b≠x
  by' : b≠y
  xy : x≠y

theorem FourDistinct.of_nodup {a b x y : X} (h : (x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0).Nodup) : FourDistinct a b x y := by
  simp only [nodup_cons,mem_cons,notMem_zero,or_false,nodup_zero,and_true] at h
  constructor <;> aesop

theorem FourDistinct.swapLocal {a b x y : X} (h : FourDistinct a b x y) : FourDistinct b a x y :=
  ⟨h.ab.symm,h.bx,h.by',h.ax,h.ay,h.xy⟩

theorem FourDistinct.swapCharged {a b x y : X} (h : FourDistinct a b x y) : FourDistinct a b y x :=
  ⟨h.ab,h.ay,h.ax,h.by',h.bx,h.xy.symm⟩

theorem pivotPairSlots_ofSlots (t q : ClockLevel) (b y : X) :
    ofSlots (orderedTwo (t,twig b) (q,twig y)) = pivotPairSlots t q b y := by
  by_cases h : t≤q <;> simp only [orderedTwo,pivotPairSlots,ofSlots,h,ite_true,ite_false]

theorem pairBranchSlots_ofSlots (t u q : ClockLevel) (a b y : X) :
    ofSlots (orderedTwo (q,twig y) (u,pairSlot t a b)) = pairBranchSlots t u q a b y := by
  by_cases h : q≤u <;> simp only [orderedTwo,pairBranchSlots,ofSlots,h,ite_true,ite_false]

theorem leafPairSlots_ofSlots (t u q : ClockLevel) (a b y : X) :
    ofSlots (orderedThree (t,twig a) (u,twig b) (q,twig y)) = leafPairSlots t u q a b y := by
  by_cases h : q≤t <;> by_cases h' : q≤u <;>
    simp only [orderedThree,leafPairSlots,ofSlots,h,h',ite_true,ite_false]

theorem pivotPairSlots_level {a b x y : X} (h : FourDistinct a b x y) (t q : ClockLevel) :
    ((pivotPairSlots t q b y).plug (.leaf (a ::ₘ {x}))).sharedLevel a b=t := by
  have hab := h.ab
  have hba := h.ab.symm
  have hbx := h.bx
  have haby := h.ay
  have hbby := h.by'
  unfold pivotPairSlots
  split_ifs <;> simp [* ,plug,CompactForest.append,twig,sharedLevel,sharedLevelForest,CompactTree.labels,forestLabels]

theorem pairBranchSlots_level {a b x y : X} (h : FourDistinct a b x y) (t u q : ClockLevel) :
    ((pairBranchSlots t u q a b y).plug (twig x)).sharedLevel a b=t := by
  have hab := h.ab
  have hba := h.ab.symm
  have hax := h.ax
  have hbx := h.bx
  have hay := h.ay
  have hby := h.by'
  unfold pairBranchSlots
  split_ifs <;> simp [* ,plug,CompactForest.append,twig,sharedLevel,sharedLevelForest,CompactTree.labels,forestLabels,two]

theorem leafPairSlots_level {a b x y : X} (h : FourDistinct a b x y) (t u q : ClockLevel) :
    ((leafPairSlots t u q a b y).plug (twig x)).sharedLevel a b=t := by
  have hab := h.ab
  have hba := h.ab.symm
  have hax := h.ax
  have hbx := h.bx
  have hay := h.ay
  have hby := h.by'
  unfold leafPairSlots
  split_ifs <;> simp [* ,plug,CompactForest.append,twig,sharedLevel,sharedLevelForest,
    CompactTree.labels,forestLabels]

end
end SKSharp.Heat.Spine
