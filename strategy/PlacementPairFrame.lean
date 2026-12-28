module
public import PlacementIndexed
public import HeatCubicTemplateMove

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion SKSharp.Thermal

variable {σ : Times} {S : Spine X} {L M R : CompactForest X} {U : CompactTree X}

variable {a₀ b₀ : X} {A : CompactTree X} {k : ℕ} {B : Fin k → CompactTree X}

theorem pairTimes.left (huv : u≠v) (σ : Times) (x y : ClockLevel) : pairTimes σ u v x y u=x := by
  rw [pairTimes,Function.update_of_ne huv,Function.update_self]

theorem pairTimes.right (σ : Times) (x y : ClockLevel) : pairTimes σ u v x y v=y :=
  Function.update_self ..

theorem pairTimes.fixed (hpu : p≠u) (hpv : p≠v) (σ : Times) (x y : ClockLevel) :
    pairTimes σ u v x y p=σ p := by
  rw [pairTimes,Function.update_of_ne hpv,Function.update_of_ne hpu]

theorem pairTimes.update (hpu : p≠u) (hpv : p≠v) (σ : Times) (x y q : ClockLevel) :
    Function.update (pairTimes σ u v x y) p q = pairTimes (Function.update σ p q) u v x y := by
  rw [pairTimes,Function.update_comm hpv.symm,Function.update_comm hpu.symm]
  rfl

theorem pair_retime_spine (h : S.avoidsWindow {u,v}) (σ : Times) (x y : ClockLevel) :
    S.retimeClocks (pairTimes σ u v x y) = S.retimeClocks σ := by
  refine S.retime_congr_of_avoidsWindow _ _ ?_ h
  exact fun z hz => pairTimes.fixed (fun e => hz (Or.inl e)) (fun e => hz (Or.inr e)) _ _ _

theorem Frame.single_move (hf : Frame T p A a₀ b₀ S B) (hp : p ∈ A.forkNodes)
    (σ : Times) (q : ClockLevel) :
    T.retimeClocks (Function.update σ p q) =
      (S.retimeClocks σ).plug (.fork q (indexedForest (fun i => (B i).retimeClocks σ))) := by
  have hS := S.retime_congr_of_avoidsWindow (Function.update σ p q) σ
    (fun z hz => Function.update_of_ne (show z ≠ p from hz) q σ) hf.free
  rw [hf.plug,Spine.retime_plug,hS,CompactTree.retimeClocks,Function.update_self,
    update_forest σ q (hf.late _ hp),retime_indexedForest]

theorem Frame.pair_move (hf : Frame T p A a₀ b₀ S B) (hp : p ∈ A.forkNodes)
    (hS : S.avoidsWindow {u,v}) (hu : p≠u) (hv : p≠v) (σ : Times) (x y q : ClockLevel) :
    let C (i : Fin k) := (B i).retimeClocks (pairTimes σ u v x y)
    T.retimeClocks (pairTimes σ u v x y) =
        (S.retimeClocks σ).plug (.fork (σ p) (indexedForest C)) ∧
      T.retimeClocks (pairTimes (Function.update σ p q) u v x y) =
        (S.retimeClocks σ).plug (.fork q (indexedForest C)) := by
  constructor
  · rw [hf.plug,Spine.retime_plug,pair_retime_spine hS,CompactTree.retimeClocks,
      pairTimes.fixed hu hv,retime_indexedForest]
  rw [← pairTimes.update hu hv,hf.single_move hp,pair_retime_spine hS]

end
end SKSharp.Heat.Placement
