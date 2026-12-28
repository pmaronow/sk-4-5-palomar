module
public import SKUpper.Route.Marked.CubicIndependentSplitFactor
public import SKUpper.Route.RestorationSlopeExteriorTransport

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route.MarkedHeat

open Marked.NativeSchedule (AllGeometry history_arity_pos)
open RestorationSlopeExterior (SupportedHistoryMatch)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def SplitFactorPaddingRelabel {D : Trial} (A : SourceChoices D)
    (X Y : SplitRawTreeTest D) : Prop :=
  ∃ R : SupportedHistoryMatch A X.history Y.history,
    (∀ σ, X.scalarTest (σ ∘ R.ranks.name) = Y.scalarTest σ) ∧
    (∀ σ, X.restTest (σ ∘ R.ranks.name) = Y.restTest σ)

namespace SplitFactorPaddingRelabel

theorem of_relabel {D : Trial} {A : SourceChoices D} (g : AllGeometry A)
    {X Y : SplitRawTreeTest D} (h : SplitFactorRelabel X Y) :
    SplitFactorPaddingRelabel A X Y := by
  obtain ⟨R,hs,hr⟩ := h
  exact ⟨SupportedHistoryMatch.ofRelabel g R (history_arity_pos X.history),hs,hr⟩

theorem of_promoted {D : Trial} {A : SourceChoices D} (g : AllGeometry A)
    {X Y : SplitRawTreeTest D} (a : TreeAddress Y.history.vertices)
    (lo : Y.history.skeleton.level (Y.history.skeleton.parent a.1) < a.2)
    (hi : a.2 < Y.history.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 X.history.skeleton
      (Subdivision.nativePromotion Y.history a lo hi).after.skeleton)
    (hs : ∀ σ, X.scalarTest (σ ∘ pre.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ pre.spin) = Y.restTest σ) :
    SplitFactorPaddingRelabel A X Y := by
  let drop := Subdivision.nativePromotion_moveTransportV6 D Y.history a lo hi
  let ranks := pre.moveTransport.transV10 drop
  have hX := history_arity_pos X.history
  have hY := history_arity_pos Y.history
  let R : SupportedHistoryMatch A X.history Y.history := {
    ranks := ranks
    inverse := pre.moveTransport.hasRankInverse_transV13 drop pre.hasRankInverseV13
      (Subdivision.nativePromotion_hasRankInverseV13 D Y.history hY a lo hi)
    meets := fun i j => (RestorationSlope.skeleton_meets pre i j).trans
      (Subdivision.nativePromotion_pairMeetV6 Y.history a lo hi (pre.spin i) (pre.spin j)).symm
    next := reservedSinglePaddingAppendMatchV14 D X.history Y.history hX hY a lo hi pre
      (A _ _) (A _ _) (g _ _) (g _ _)
  }
  exact ⟨R,hs,hr⟩

theorem value_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} {X Y : SplitRawTreeTest D}
    (h : SplitFactorPaddingRelabel A X Y) (t : ℝ) : X.value t = Y.value t := by
  obtain ⟨R,hs,hr⟩ := h
  exact splitValue_eq_of_labelled_meets dom R.ranks.name R.meets hs hr t

theorem insert {D : Trial} {A : SourceChoices D} (g : AllGeometry A)
    {X Y : SplitRawTreeTest D} {e : Fin X.arity ≃ Fin Y.arity}
    {U : AddressedAppend X.history} {V : AddressedAppend Y.history}
    (M : ReservedPaddingAppendMatchV14 e U V)
    (hs : ∀ σ, X.scalarTest (σ ∘ e) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ e) = Y.restTest σ)
    (color : Fin 2) (full : Bool) :
    SplitFactorPaddingRelabel A (X.insert U color full) (Y.insert V color full) := by
  let R := SupportedHistoryMatch.ofPadding g M
  let N := M.nextV14 D
  let f := N.moves.name
  have hMeet := N.meets U.first U.second
  have hf₁ : f U.first = V.first := N.first
  have hf₂ : f U.second = V.second := N.second
  change pairMeet U.after.original (U.first,U.second) =
    pairMeet V.after.original (f U.first,f U.second) at hMeet
  rw [hf₁,hf₂] at hMeet
  have insertTest {P : SourceTest D X.arity} {Q : SourceTest D Y.arity}
      (h : ∀ σ, P (σ ∘ e) = Q σ) (F : Level → SourceSpin D → SourceSpin D → ℝ)
      (σ : Fin V.arity → SourceSpin D) :
      insertedTest U P F (σ ∘ f) = insertedTest V Q F σ := by
    have keep : (σ ∘ f) ∘ U.keep.spin = (σ ∘ V.keep.spin) ∘ e :=
      funext (fun i => congrArg σ (N.old i))
    change P ((σ ∘ f) ∘ U.keep.spin) * F (pairMeet U.after.original (U.first,U.second))
        (σ (f U.first)) (σ (f U.second)) =
      Q (σ ∘ V.keep.spin) * F (pairMeet V.after.original (V.first,V.second)) (σ V.first) (σ V.second)
    rw [keep,h,hMeet,hf₁,hf₂]
  exact ⟨R,insertTest hs _,insertTest hr _⟩

end SplitFactorPaddingRelabel

private theorem splitSourceProduct_eq_of_paddingFactors {D : Trial} {A : SourceChoices D}
    (g : AllGeometry A) (color : Fin 2) (full : Bool)
    {xs ys : List (SplitRawTreeTest D)} (h : List.Forall₂ (SplitFactorPaddingRelabel A) xs ys)
    (P Q : List (SplitRawTreeTest D) → ℝ)
    (read : ∀ {fs gs}, List.Forall₂ (SplitFactorPaddingRelabel A) fs gs → P fs = Q gs) :
    splitSourceProduct A color full P xs = splitSourceProduct A color full Q ys := by
  induction h generalizing P Q with
  | nil => rfl
  | @cons X Y xs ys hXY hTail ih =>
    obtain ⟨R,hs,hr⟩ := hXY
    simp only [splitSourceProduct]
    congr 1
    · rw [splitEvaluationFor_eq_connected_add_independent,splitEvaluationFor_eq_connected_add_independent]
      congr 1
      · apply R.ranks.within_eq_of_inverse_congrV13 R.inverse
        apply R.next.mono
        intro u ⟨M⟩
        exact read (List.Forall₂.cons (SplitFactorPaddingRelabel.insert g M hs hr color full) hTail)
      · congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have isolated := SplitFactorPaddingRelabel.of_relabel g
          (splitIndependentRelabel_of_geometry A g X Y color full w hw)
        exact read (List.Forall₂.cons ⟨R,hs,hr⟩ (List.Forall₂.cons isolated hTail))
    · exact ih _ _ (fun h => read (List.Forall₂.cons ⟨R,hs,hr⟩ h))

theorem splitSourceJet_eq_of_paddingFactors {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    (t : ℝ) (full : Bool) (colors : List (Fin 2)) {xs ys : List (SplitRawTreeTest D)}
    (h : List.Forall₂ (SplitFactorPaddingRelabel A) xs ys) :
    splitSourceJet A t full colors xs = splitSourceJet A t full colors ys := by
  induction colors generalizing xs ys with
  | nil =>
    induction h with
    | nil => rfl
    | cons head tail ih =>
      simp only [splitSourceJet,List.map_cons,List.prod_cons]
      exact congrArg₂ (· * ·) (head.value_eq dom t) ih
  | cons color colors ih =>
    change incidentVariance D / 2 * splitSourceProduct A color full (splitSourceJet A t full colors) xs =
      incidentVariance D / 2 * splitSourceProduct A color full (splitSourceJet A t full colors) ys
    exact congrArg (incidentVariance D / 2 * ·)
      (splitSourceProduct_eq_of_paddingFactors g color full h _ _ (fun R => ih R))

theorem splitSourceJet_eq_of_unaryPadding {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    (X Y : SplitRawTreeTest D) (a : TreeAddress Y.history.vertices)
    (lo : Y.history.skeleton.level (Y.history.skeleton.parent a.1) < a.2)
    (hi : a.2 < Y.history.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 X.history.skeleton
      (Subdivision.nativePromotion Y.history a lo hi).after.skeleton)
    (hs : ∀ σ, X.scalarTest (σ ∘ pre.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ pre.spin) = Y.restTest σ)
    (t : ℝ) (full : Bool) (colors : List (Fin 2)) :
    splitSourceJet A t full colors [X] = splitSourceJet A t full colors [Y] :=
  splitSourceJet_eq_of_paddingFactors dom g t full colors
    (List.Forall₂.cons (SplitFactorPaddingRelabel.of_promoted g a lo hi pre hs hr) .nil)

end SKUpper.Route.MarkedHeat
