module
public import PlacementPairFrame
public import HeatTwoInternal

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

variable {a₀ b₀ : X} {A : CompactTree X} {k : ℕ} {B : Fin k → CompactTree X}

theorem lower_forest {a b : ClockLevel} (hab : a ≤ b)
    (P : CompactForest X) (ho : orderedForest b P) : orderedForest a P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons V vs _ ih => exact ⟨fun r R e => hab.trans_lt (ho.1 r R e),ho.2.1,ih ho.2.2⟩

theorem lower_active {P Q : CompactForest X} (hpq : p≤q)
    (ho : StrictAt a (S.plug (.fork p P)))
    (ht : StrictAt a (S.plug (.fork q Q))) :
    StrictAt a (S.plug (.fork p Q)) := by
  have hs : S.cut a < p := S.cut_lt_of_strict_plug_fork a p P ho.2 (by
    intro he
    subst S
    exact ho.1 _ _ rfl)
  have hb : Sites.Before (S.cut a) (.fork p Q) := by rintro _ _ ⟨⟩; exact hs
  have hQ : orderedForest p Q := lower_forest hpq _ (Cubic.plug_ordered S _ ht.2)
  exact ⟨S.before_plug_replace _ _ a ho.1 hb,S.strict_plug_replace _ _ a ho.2 hQ hb⟩

theorem Frame.lower_pair (hf : Frame T p A a₀ b₀ S B) (hp : p ∈ A.forkNodes)
    (hS : S.avoidsWindow {u,v}) (hu : p≠u) (hv : p≠v) (hpq : σ p ≤ q)
    {r s : ClockLevel} (h₀ : StrictAt a (T.retimeClocks (pairTimes σ u v r s))) (x y : ClockLevel)
    (h₁ : StrictAt a (T.retimeClocks (pairTimes (Function.update σ p q) u v x y))) :
    StrictAt a (T.retimeClocks (pairTimes σ u v x y)) := by
  obtain ⟨e,e'⟩ := hf.pair_move hp hS hu hv σ x y q
  rw [(hf.pair_move hp hS hu hv σ r s q).1] at h₀
  rw [e'] at h₁
  rw [e]
  exact lower_active hpq h₀ h₁

end
end SKSharp.Heat.Placement
