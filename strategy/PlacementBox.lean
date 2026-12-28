module
public import PlacementTwoArms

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

theorem closure_pair (σ : Times) (u v : ClockLevel) (T : CompactTree X)
    {E F : Set ClockLevel} (ho : ∀ x∈E, ∀ y∈F, StrictAt a (T.retimeClocks (pairTimes σ u v x y))) :
    ∀ x∈closure E, ∀ y∈closure F, Ordered 0 (T.retimeClocks (pairTimes σ u v x y)) := by
  intro x hx y hy
  have h₁ (r) : Continuous (fun s => pairTimes σ u v r s) :=
    continuous_const.update v continuous_id
  have hc : Continuous (fun r => Function.update σ u r) := continuous_const.update u continuous_id
  have h₂ : Continuous (fun r => pairTimes σ u v r y) := hc.update v continuous_const
  refine closure_minimal (t := {r | Ordered 0 (T.retimeClocks (pairTimes σ u v r y))}) ?_
    (closed_ordered T _ _ h₂ continuous_const) hx
  intro r hr
  exact closure_minimal (fun s hs => from_strict (ho r hr s hs).2)
    (closed_ordered T _ (fun _ => 0) (h₁ r) continuous_const) hy

theorem window_after {l r : ClockLevel} (hu : T.windowForks {u}=u::ₘ0)
    (h : Window (domain p T σ u) l r) : p≤l := by
  have hm : u∈T.forkNodes :=
    ((T.mem_windowForks _ u).mp (hu.symm ▸ Multiset.mem_cons_self ..)).2
  apply h.lower
  intro x hx
  have hb := strict_node (Function.update σ u x) p T hx hm
  rw [Function.update_self] at hb
  exact hb.le

theorem SplitSlots.windows (h : SplitSlots u v p S L M R T U) {q r : ClockLevel}
    (ho : StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v q r))) :
    ∃ l b c d, σ p≤l ∧ σ p≤c ∧
      Window (domain (σ p) T σ u) l b ∧ Window (domain (σ p) U σ v) c d ∧
      ∀ x∈Icc l b, ∀ y∈Icc c d, Ordered 0
        ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v x y)) := by
  obtain ⟨hq,hr⟩ := (h.factor ho q r).mp ho
  obtain ⟨l,b,h₁,_⟩ := slot_window ⟨q,hq⟩
  obtain ⟨c,d,h₂,_⟩ := slot_window ⟨r,hr⟩
  refine ⟨l,b,c,d,window_after h.ut h₁,window_after h.vu h₂,h₁,h₂,fun x hx y hy => ?_⟩
  exact closure_pair σ u v _ (fun i hi j hj => (h.factor ho i j).mpr ⟨hi,hj⟩)
    x (h₁.close hx) y (h₂.close hy)

theorem SplitSlots.ae (h : SplitSlots u v p S L M R T U) {q r : ClockLevel}
    (ho : StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v q r)))
    {l b c d : ClockLevel} (hT : Window (domain (σ p) T σ u) l b) (hU : Window (domain (σ p) U σ v) c d)
    {ν : Measure ClockLevel} (hν : ∀ p, ν {p}=0) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂ν,
      StrictAt a ((scalarTwoArms S p L M R T U).retimeClocks (pairTimes σ u v x y)) ↔
        x∈Ioc l b ∧ y∈Ioc c d := by
  filter_upwards [hT.ae hν] with x hx
  filter_upwards [hU.ae hν] with y hy
  exact (h.factor ho x y).trans (and_congr (Iff.of_eq hx) (Iff.of_eq hy))

end
end SKSharp.Heat.Placement
