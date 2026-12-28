module
public import SpineArms
public import HeatTrimFacts
public import EnergyTrimClock

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

open Multiset
variable {r u v l : X} {U₀ : Option ClockLevel}

def activeBlock (r m d c b : X) (u : Option ClockLevel) : CompactForest X :=
  .cons (activeBranch r m u) (.cons (twig d) (two c b))

def activeLabels (r m d c b : X) : Multiset X := r ::ₘ m ::ₘ d ::ₘ c ::ₘ b ::ₘ 0

lemma activeBlock_labels (r m d c b : X) (u : Option ClockLevel) :
    forestLabels (activeBlock r m d c b u) = activeLabels r m d c b := by
  cases u <;> simp only [activeBlock,activeLabels,activeBranch,forestLabels,CompactTree.labels,two,twig,
    Multiset.cons_add,zero_add]

lemma attached_labels (p : ClockLevel) (r m d c b : X) (u : Option ClockLevel) :
    (attached p r m d c b u).labels = activeLabels r m d c b := activeBlock_labels r m d c b u

lemma activeBlock_forward (r m d c b : X) (h : ∀ z ∈ U₀, p ≤ z) :
    (activeBlock r m d c b U₀).forward p := by
  cases U₀ with
  | none => exact ⟨trivial,trivial,trivial,trivial,trivial⟩
  | some z => exact ⟨⟨h z rfl,trivial,trivial,trivial⟩,trivial,trivial,trivial,trivial⟩

lemma forest_count (R : CompactForest X) (hn : (forestLabels R).Nodup) (hv : v ∈ forestLabels R) :
    (forestShapeLabels (forestShapeOf R).1).count v = 1 := by
  rw [← labels_realizeForest (forestShapeOf R).1 (forestShapeOf R).2,realize_forestShapeOf]
  exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hn _) (Multiset.count_pos.mpr hv)

lemma activeBlock_count (h : (activeLabels r m d c b).Nodup) (U : Option ClockLevel) :
    ∀ x ∈ ({r,m,d,c} : Finset X),
      (forestShapeLabels (forestShapeOf (activeBlock r m d c b U)).1).count x = 1 := by
  intro x hx
  apply forest_count
  · rwa [activeBlock_labels]
  · simpa [activeBlock_labels,activeLabels] using (show x=r ∨ x=m ∨ x=d ∨ x=c ∨ x=b by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      tauto)

lemma activeBlock_trim (h : (activeLabels r m d c b).Nodup) (U : Option ClockLevel) :
    (activeBlock r m d c b U).trimKeep (fun x => x ∈ ({r,m,d,c} : Finset X)) =
      activeForest r m d c U := by
  simp only [activeLabels,nodup_cons,mem_cons,not_or] at h
  have hb : b ∉ ({r,m,d,c} : Finset X) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨Ne.symm h.1.2.2.2.1, Ne.symm h.2.1.2.2.1, Ne.symm h.2.2.1.2.1, Ne.symm h.2.2.2.1.1⟩
  have ha : r ∈ ({r,m,d,c} : Finset X) := by simp
  have hm : m ∈ ({r,m,d,c} : Finset X) := by simp
  have hd : d ∈ ({r,m,d,c} : Finset X) := by simp
  have hc : c ∈ ({r,m,d,c} : Finset X) := by simp
  cases U <;> simp only [activeBlock,activeForest,two,twig,activeBranch,CompactTree.trimKeep,
    CompactForest.trimKeep,filter_cons,filter_zero,ite_eq_right hb,ite_eq_left ha,ite_eq_left hm,
    ite_eq_left hd,ite_eq_left hc,singleton_add,zero_add,cons_ne_zero,↓reduceIte]

end Spine

end
end SKSharp.Heat
