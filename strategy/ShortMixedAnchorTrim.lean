module
public import ShortMixedAnchor
public import EnergyTrimTensor
public import SpineOneAux
public import EnergySpineEndpoint

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree CompactShape
variable {X : Type} {n : ℕ}
local infixr:65 " +++ " => CompactForest.append

def Spine.trimSide (keep : X → Prop) : Spine X → Spine X
  | .hole => .hole
  | .fork q L S R =>
    let L' := L.trimKeep keep
    let R' := R.trimKeep keep
    if L' = .nil ∧ R' = .nil then S.trimSide keep else .fork q L' (S.trimSide keep) R'

theorem Spine.trim_side_plug (keep : X → Prop) (S : Spine X) (T U : CompactTree X) (h : T.trimKeep keep=some U) :
    (S.plug T).trimKeep keep=some ((S.trimSide keep).plug U) := by
  induction S with
  | hole => exact h
  | fork q L S R ih =>
    rw [Spine.plug,Deletion.trim_fork,Spine.trim_append,CompactForest.trimKeep,ih,Spine.trimSide]
    generalize hL : L.trimKeep keep = A
    generalize hR : R.trimKeep keep = B
    cases A with
    | nil => cases B <;> simp [Deletion.contract,Spine.plug,CompactForest.append]
    | cons t A => cases A <;> cases B <;> simp [Deletion.contract,Spine.plug,CompactForest.append]

theorem Spine.trimSide_omits (keep : X → Prop) (S : Spine X) (x : X) (hS : S.omitsOutside x) :
    (S.trimSide keep).omitsOutside x := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    rw [Spine.trimSide]
    split_ifs
    · exact ih hS.2.1
    · refine ⟨?_,ih hS.2.1,?_⟩
      · have he := CompactForest.trimKeep_labels keep L
        rw [he]
        exact fun h => hS.1 (Multiset.mem_filter.mp h).1
      · have he := CompactForest.trimKeep_labels keep R
        rw [he]
        exact fun h => hS.2.2 (Multiset.mem_filter.mp h).1

theorem Spine.nativeWeight_trimSide (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (keep : X → Prop) (hF : ∀ x,¬keep x → ∀ σ,F x σ=1)
    (S : Spine X) (hS : S.sideOrdered) (ω : AnisotropicDisorderBrownianSample n) :
    S.nativeWeight D μ F ω=(S.trimSide keep).nativeWeight D μ F ω := by
  induction S with
  | hole => rfl
  | fork q L S R ih =>
    have hL : L.forward q := hS.1
    have hR : R.forward q := hS.2.1
    change conditionalForestTensor D μ F q L (anisotropicNativeObservation D μ q ω) *
      conditionalForestTensor D μ F q R (anisotropicNativeObservation D μ q ω) *
      S.nativeWeight D μ F ω = _
    rw [conditionalForestTensor_trim D μ keep F hF q L hL,
      conditionalForestTensor_trim D μ keep F hF q R hR,ih hS.2.2,Spine.trimSide]
    split_ifs with h
    · rw [h.1,h.2]
      simp only [conditionalForestTensor,one_mul]
    · rfl

theorem CompactTree.focus_trim (keep : X → Prop) (x : X) (hX : keep x)
    (S : Spine X) (A : Multiset X) (hx : x∈A) (hS : S.omitsOutside x)
    (U : CompactTree X) (hU : (S.plug (.leaf A)).trimKeep keep=some U) :
    U.focus x=some ⟨S.trimSide keep,A.filter keep⟩ := by
  have hMem : x∈A.filter keep := Multiset.mem_filter.mpr ⟨hx,hX⟩
  have hLeaf : (.leaf A : CompactTree X).trimKeep keep=some (.leaf (A.filter keep)) := by
    rw [CompactTree.trimKeep,ite_eq_right (fun h => by simp [h] at hMem)]
  have ht := S.trim_side_plug keep (.leaf A) (.leaf (A.filter keep)) hLeaf
  have he := Option.some.inj (hU.symm.trans ht)
  rw [he]
  exact (S.trimSide keep).focus_plug x _ hMem (S.trimSide_omits keep x hS)

end
end SKSharp.Heat
