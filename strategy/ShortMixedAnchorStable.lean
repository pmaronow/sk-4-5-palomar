module
public import ShortMixedAnchorRead
public import SpineTensor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree CompactShape
variable {X : Type} {n : ℕ}
local infixr:65 " +++ " => CompactForest.append

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (F : X → Configuration n → ℝ)
variable (ω : AnisotropicDisorderBrownianSample n × Configuration n) (x : X)

mutual
  def anchorTensorAt : CompactTree X → ℝ
    | .leaf A => (A.map fun z => F z ω.2).prod
    | .fork q P => anchorForestAt q P
  termination_by structural T => T

  def anchorForestAt (q : ClockLevel) : CompactForest X → ℝ
    | .nil => 1
    | .cons T P =>
      if x∈T.labels then
        anchorTensorAt T*conditionalForestTensor D μ F q P (anisotropicNativeObservation D μ q ω.1)
      else
        conditionalTensor D μ F q T (anisotropicNativeObservation D μ q ω.1)*anchorForestAt q P
  termination_by structural P => P
end

theorem anchorForest_absent (q : ClockLevel) (P : CompactForest X) (h : x∉forestLabels P) :
    anchorForestAt D μ F ω x q P=conditionalForestTensor D μ F q P (anisotropicNativeObservation D μ q ω.1) := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T P _ ih =>
    simp only [forestLabels,Multiset.mem_add,not_or] at h
    simp only [anchorForestAt,ite_eq_right h.1,conditionalForestTensor,ih h.2]

theorem anchorForest_append (q : ClockLevel) (L R : CompactForest X) :
    anchorForestAt D μ F ω x q (L +++ R)=
      if x∈forestLabels L then
        anchorForestAt D μ F ω x q L*conditionalForestTensor D μ F q R (anisotropicNativeObservation D μ q ω.1)
      else
        conditionalForestTensor D μ F q L (anisotropicNativeObservation D μ q ω.1)*anchorForestAt D μ F ω x q R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,forestLabels,conditionalForestTensor]
  | cons T P _ ih =>
    by_cases ht : x∈T.labels
    · simp [CompactForest.append,forestLabels,anchorForestAt,ht,conditionalForestTensor_append,mul_assoc]
    · by_cases hp : x∈forestLabels P
      · simp [CompactForest.append,forestLabels,anchorForestAt,ht,hp,ih,mul_assoc]
      · simp [CompactForest.append,forestLabels,anchorForestAt,ht,hp,ih,conditionalForestTensor,mul_assoc]

theorem anchorTensorAt_plug (S : Spine X) (A : Multiset X) (hx : x∈A) (hS : S.omitsOutside x) :
    anchorTensorAt D μ F ω x (S.plug (.leaf A))=
      (A.map fun z => F z ω.2).prod*S.nativeWeight D μ F ω.1 := by
  induction S with
  | hole => simp only [Spine.plug,anchorTensorAt,Spine.nativeWeight,mul_one]
  | fork q L S R ih =>
    have hm : x∈(S.plug (.leaf A)).labels := S.mem_plug (.leaf A) hx
    change anchorForestAt D μ F ω x q (L +++ .cons (S.plug (.leaf A)) R)=_
    rw [anchorForest_append,ite_eq_right hS.1,anchorForestAt,ite_eq_left hm,ih hS.2.1]
    change _=(A.map fun z => F z ω.2).prod*(_*_*_)
    ring

theorem anchorTensorAt_rearranged {T U : CompactTree X} (e : Rearranged T U) (hn : T.labels.Nodup) :
    anchorTensorAt D μ F ω x T=anchorTensorAt D μ F ω x U := by
  induction e with
  | refl => rfl
  | symm e ih => exact (ih (e.labels.symm ▸ hn)).symm
  | trans e _ ih₁ ih₂ => exact (ih₁ hn).trans (ih₂ (e.labels ▸ hn))
  | @inside p L R T U e ih =>
    have hLocal : T.labels.Nodup := by
      simp only [labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at hn
      exact hn.2.1.1
    change anchorForestAt D μ F ω x p (L +++ .cons T R)=anchorForestAt D μ F ω x p (L +++ .cons U R)
    simp only [anchorForest_append,anchorForestAt,conditionalForestTensor,e.labels,ih hLocal,
      e.tensor D μ F p (anisotropicNativeObservation D μ p ω.1)]
  | swap p L A B R =>
    change anchorForestAt D μ F ω x p (L +++ A +++ B +++ R)=
      anchorForestAt D μ F ω x p (L +++ B +++ A +++ R)
    have hd : Disjoint (forestLabels A) (forestLabels B) := by
      simp only [labels,Spine.append_labels,Multiset.nodup_add] at hn
      exact (Multiset.disjoint_left.mpr fun {z} hz he =>
        Multiset.disjoint_left.mp hn.2.1.2.2 hz (Multiset.mem_add.mpr (.inl he)))
    by_cases hxA : x∈forestLabels A
    · have hxB : x∉forestLabels B := Multiset.disjoint_left.mp hd hxA
      simp only [anchorForest_append,conditionalForestTensor_append,ite_eq_left hxA,ite_eq_right hxB]
      split_ifs <;> ring
    · by_cases hxB : x∈forestLabels B
      · simp only [anchorForest_append,conditionalForestTensor_append,ite_eq_right hxA,ite_eq_left hxB]
        split_ifs <;> ring
      · simp only [anchorForest_append,conditionalForestTensor_append,ite_eq_right hxA,ite_eq_right hxB]
        split_ifs <;> ring
  | flat p L B R =>
    change anchorForestAt D μ F ω x p (L +++ .cons (.fork p B) R)=
      anchorForestAt D μ F ω x p (L +++ B +++ R)
    have hV : conditionalTensor D μ F p (.fork p B) (anisotropicNativeObservation D μ p ω.1) =
        conditionalForestTensor D μ F p B (anisotropicNativeObservation D μ p ω.1) := by
      rw [conditionalTensor,anisotropicObservationTransition_same_time]
      dsimp only
      rw [Kernel.id_apply,integral_dirac]
    simp only [anchorForest_append,conditionalForestTensor_append,anchorForestAt,anchorTensorAt,
      conditionalForestTensor,labels,hV]

theorem anchoredTensor_rearranged (s : ℝ) (T U : CompactTree X) (e : Rearranged T U)
    (hn : T.labels.Nodup) (hx : x∈T.labels) (W : AnisotropicDisorderBrownianSample n → ℝ)
    (P Q : LeafFocus X) (hP : T.focus x=some P) (hQ : U.focus x=some Q) :
    P.stem.anchoredTensor D μ s P.terminal F W = Q.stem.anchoredTensor D μ s Q.terminal F W := by
  have hN : U.labels.Nodup := e.labels ▸ hn
  have hX : x∈U.labels := e.labels ▸ hx
  obtain ⟨P',hP',heP,hAP,hSP⟩ := T.focus_of_nodup x hn hx
  obtain ⟨Q',hQ',heQ,hAQ,hSQ⟩ := U.focus_of_nodup x hN hX
  cases Option.some.inj (hP.symm.trans hP')
  cases Option.some.inj (hQ.symm.trans hQ')
  unfold Spine.anchoredTensor
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    have hh := anchorTensorAt_rearranged D μ F z x e hn
    rw [heP,heQ,anchorTensorAt_plug D μ F z x _ _ hAP hSP,anchorTensorAt_plug D μ F z x _ _ hAQ hSQ] at hh
    rw [hh]

theorem CompactTree.anchoredNamed_rearranged (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (T U : CompactTree X) (e : Rearranged T U) (hn : T.labels.Nodup) (x : X)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ) :
    T.anchoredNamed D μ s x M F W=U.anchoredNamed D μ s x M F W := by
  by_cases hx : x∈T.labels
  · obtain ⟨P,hP,_,_,_⟩ := T.focus_of_nodup x hn hx
    obtain ⟨Q,hQ,_,_,_⟩ := U.focus_of_nodup x (e.labels ▸ hn) (e.labels ▸ hx)
    rw [CompactTree.anchoredNamed,hP,CompactTree.anchoredNamed,hQ]
    unfold Option.elim Spine.anchoredNamed
    apply Finset.sum_congr rfl
    intro a _
    rw [anchoredTensor_rearranged D μ _ x s T U e hn hx W P Q hP hQ]
  · have hX : x∉U.labels := e.labels ▸ hx
    rw [CompactTree.anchoredNamed,CompactTree.anchoredNamed,(T.focus_none x).mpr hx,(U.focus_none x).mpr hX]

end
end SKSharp.Heat
