module
public import HeatCubicTemplateGeometry
public import HeatCubicSiteEnergy

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine SKSharp.Heat.Cubic

variable {X I : Type} {k : ℕ}

theorem Frame.retime_moving_pair {V T : CompactTree X} {p : ClockLevel} {x y : X}
    {U S : Spine X} {B : Fin k → CompactTree X} (hf : Frame V p T x y (U.concat S) B)
    (hp : p∈T.forkNodes) (hu : U.avoidsWindow ↑T.forkNodes)
    (σ τ : Times) (h : ∀ q∉T.forkNodes,τ q=σ q) (p' : ClockLevel) :
    let W := (U.retimeClocks σ).concat (S.retimeClocks τ)
    let C (i : Fin k) := (B i).retimeClocks σ
    V.retimeClocks τ=W.plug (.fork (τ p) (indexedForest C)) ∧
      V.retimeClocks (Function.update τ p p')=W.plug (.fork p' (indexedForest C)) := by
  intro W C
  refine ⟨hf.retime hu h,?_⟩
  let τ' := Function.update τ p p'
  have he (q : ClockLevel) (hq : q∉T.forkNodes) : τ' q=σ q := by
    rw [show τ' q=τ q from Function.update_of_ne ((show q ≠ p from fun e => hq (by rwa [e]))) p' τ]
    exact h q hq
  have he' (q : ClockLevel) (hq : q∉({p} : Set ClockLevel)) : τ' q=τ q :=
    Function.update_of_ne hq p' τ
  have hV := (U.concat S).retime_congr_of_avoidsWindow τ' τ he' hf.free
  rw [retime_concat,retime_concat,
    U.retime_congr_of_avoidsWindow τ' σ he hu,U.retime_congr_of_avoidsWindow τ σ h hu] at hV
  have H := hf.retime hu he
  rw [hV,show τ' p=p' from Function.update_self p p' τ] at H
  exact H

theorem scalarSpineOrdered_iff (S : Spine X) (a : ClockLevel) :
    SKSharp.Scalar.scalarSpineOrdered a S ↔ S.ordered a := by
  induction S generalizing a with
  | hole => rfl
  | fork q L S R ih =>
    exact and_congr Iff.rfl (ih q)

theorem weakIndexed_child (B : Fin k → CompactTree X) (a : ClockLevel)
    (hB : Deletion.OrderedForest a (indexedForest B)) (i : Fin k) :
    Deletion.Ordered a (B i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    exact Fin.cases hB.1 (fun j => ih (fun k => B k.succ) hB.2 j) i

theorem physical_frame_order (S : Spine X) (p : ClockLevel) (B : Fin k → CompactTree X)
    (ho : (S.plug (.fork p (indexedForest B))).orderedForks) :
    S.ordered 0 ∧ S.cut 0≤p ∧ ∀ i,clockOrdered p (shapeOf (B i)).1 (shapeOf (B i)).2 := by
  have h := S.ordered_plug_split 0 (.fork p (indexedForest B)) (Deletion.from_strict ho)
  exact ⟨(scalarSpineOrdered_iff S 0).mp h.1,h.2.1,
    fun i => Sites.forward p (B i) (weakIndexed_child B p h.2.2 i)⟩

end
end SKSharp.Heat.Placement
