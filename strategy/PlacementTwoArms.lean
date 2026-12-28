module
public import PlacementInterval
public import KScalarSymbolicTwoArms
public import KSitesSpineProjection

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion

variable {σ : Times} {S : Spine X} {L M R : CompactForest X} {U : CompactTree X}

theorem arms_strict (h : StrictAt a (scalarTwoArms S p L M R T U)) :
    StrictAt p T ∧ StrictAt p U := by
  have h₀ := S.strict_plug_split _ h.2
  change orderedForest p (L.append (.cons T (M.append (.cons U R)))) at h₀
  rw [orderedForest_append_iff,ordered_cons,orderedForest_append_iff,ordered_cons] at h₀
  exact ⟨h₀.2.1,h₀.2.2.2.1⟩

theorem arms_change {T' U' : CompactTree X}
    (h : StrictAt a (scalarTwoArms S p L M R T U)) (ht : StrictAt p T') (hu : StrictAt p U') :
    StrictAt a (scalarTwoArms S p L M R T' U') := by
  let P (T U : CompactTree X) := L.append (.cons T (M.append (.cons U R)))
  have ho : orderedForest p (P T U) := S.strict_plug_split _ h.2
  have ho' : orderedForest p (P T' U') := by
    simp only [P,orderedForest_append_iff,ordered_cons] at ho ⊢
    exact ⟨ho.1,ht,ho.2.2.1,hu,ho.2.2.2.2⟩
  have hc : S.cut a < p := S.cut_lt_of_strict_plug_fork a p (P T U) h.2 (by
    intro hs
    subst S
    exact h.1 _ _ rfl)
  have hb : Sites.Before (S.cut a) (.fork p (P T' U')) := by rintro _ _ ⟨⟩; exact hc
  exact ⟨S.before_plug_replace _ _ _ h.1 hb,S.strict_plug_replace _ _ _ h.2 ho' hb⟩

structure SplitSlots (u v p : ClockLevel) (S : Spine X) (L M R : CompactForest X)
    (T U : CompactTree X) : Prop where
  pu : p≠u
  pv : p≠v
  fixed : S.avoidsWindow {u,v}
  left : L.windowForks {u,v}=0
  mid : M.windowForks {u,v}=0
  right : R.windowForks {u,v}=0
  ut : T.windowForks {u}=u::ₘ0
  vu : U.windowForks {v}=v::ₘ0
  tv : v∉T.forkNodes
  uu : u∉U.forkNodes

def pairTimes (σ : Times) (u v x y : ClockLevel) :=
  Function.update (Function.update σ u x) v y

theorem SplitSlots.retime (h : SplitSlots u v p S L M R T U) (σ : Times) (q r : ClockLevel) :
    (scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v q r) =
      scalarTwoArms (S.retimeClocks σ) (σ p) (L.retimeClocks σ) (M.retimeClocks σ) (R.retimeClocks σ)
        (T.retimeClocks (Function.update σ u q)) (U.retimeClocks (Function.update σ v r)) :=
  scalarTwoArms_retime_update σ u v q r p h.pu h.pv S L M R T U h.fixed h.left h.mid h.right h.tv h.uu

theorem SplitSlots.factor (h : SplitSlots u v p S L M R T U) {q r : ClockLevel}
    (ho : StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v q r)))
    (x y : ClockLevel) :
    StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v x y)) ↔
      x∈domain (σ p) T σ u ∧ y∈domain (σ p) U σ v := by
  rw [h.retime] at ho ⊢
  exact ⟨arms_strict,fun h' => arms_change ho h'.1 h'.2⟩

end
end SKSharp.Heat.Placement
