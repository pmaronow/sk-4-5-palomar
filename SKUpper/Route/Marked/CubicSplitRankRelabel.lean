module
public import SKUpper.Route.Marked.CubicRankHistory
public import SKUpper.Route.Marked.CubicSplitTermReadout
public import SKUpper.Route.RestorationSlopeTransport
public import SKUpper.Marked.NativeScheduleSelection

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat
open Marked.NativeSchedule

def SplitFactorRelabel {D : Trial} (X Y : SplitRawTreeTest D) : Prop :=
  ∃ R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton,
    (∀ σ, X.scalarTest (σ ∘ R.spin) = Y.scalarTest σ) ∧
      (∀ σ, X.restTest (σ ∘ R.spin) = Y.restTest σ)

namespace SplitFactorRelabel

theorem refl {D : Trial} (X : SplitRawTreeTest D) : SplitFactorRelabel X X :=
  ⟨rankHistoryRelabelRefl X.history, fun _ => rfl, fun _ => rfl⟩

theorem value_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D} (h : SplitFactorRelabel X Y) (t : ℝ) :
    X.value t = Y.value t := by
  obtain ⟨R,hs,hr⟩ := h
  exact splitValue_eq_of_labelled_meets dom R.spin (RestorationSlope.skeleton_meets R) hs hr t

theorem insert {D : Trial} {X Y : SplitRawTreeTest D}
    {R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton}
    {U : AddressedAppend X.history} {V : AddressedAppend Y.history}
    (M : ReservedAppendRelabelV8 R U V) (color : Fin 2) (full : Bool)
    (hs : ∀ σ, X.scalarTest (σ ∘ R.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ R.spin) = Y.restTest σ) :
    SplitFactorRelabel (X.insert U color full) (Y.insert V color full) :=
  ⟨M.geometry, splitInsert_tests_eq_of_appendRelabel M color full hs hr⟩

end SplitFactorRelabel

theorem splitEvaluationFor_eq_connected_add_independent {D : Trial} (X : SplitRawTreeTest D)
    (C : AddressedSource D X.history) (color : Fin 2) (full : Bool)
    (receive : List (SplitRawTreeTest D) → ℝ) :
    splitEvaluationFor X C color full receive =
      withinMoveIntegral (D := D) X.history (fun v => receive [X.insert (v.apply C) color full]) +
      D.s * ∫ w, receive [X,splitIndependentRawTest D (C.independent w) color full] ∂freeRanks D.s := by
  simp only [splitEvaluationFor, withinMoveIntegral, WithinMove.apply,
    rankedSourceEvaluation, integral_zero, mul_zero, add_zero]

theorem splitEvaluationFor_eq_of_rankReads {D : Trial} {X Y : SplitRawTreeTest D}
    (R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton)
    (A : AddressedSource D X.history) (B : AddressedSource D Y.history)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (color : Fin 2) (full : Bool) (P Q : List (SplitRawTreeTest D) → ℝ)
    (hConnect : ∀ {U : AddressedAppend X.history} {V : AddressedAppend Y.history},
      ReservedAppendRelabelV8 R U V → P [X.insert U color full] = Q [Y.insert V color full])
    (hIndependent : ∀ w ∈ Ioo 0 (1-D.s),
      P [X,splitIndependentRawTest D (A.independent w) color full] =
        Q [Y,splitIndependentRawTest D (B.independent w) color full]) :
    splitEvaluationFor X A color full P = splitEvaluationFor Y B color full Q := by
  rw [splitEvaluationFor_eq_connected_add_independent, splitEvaluationFor_eq_connected_add_independent]
  congr 1
  · exact canonicalWithinMoveIntegral_eq R (Marked.NativeSchedule.history_arity_pos X.history)
      A B hA hB (fun U => P [X.insert U color full]) (fun V => Q [Y.insert V color full]) hConnect
  · congr 1
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono hIndependent

theorem splitSourceJet_nil_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (t : ℝ) (full : Bool)
    {xs ys : List (SplitRawTreeTest D)} (h : List.Forall₂ SplitFactorRelabel xs ys) :
    splitSourceJet A t full [] xs = splitSourceJet A t full [] ys := by
  induction h with
  | nil => rfl
  | cons head tail ih =>
    simp only [splitSourceJet, List.map_cons, List.prod_cons]
    exact congrArg₂ (· * ·) (head.value_eq dom t) ih

private theorem splitSourceProduct_nil_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (color : Fin 2) (full : Bool)
    {xs ys : List (SplitRawTreeTest D)} (h : List.Forall₂ SplitFactorRelabel xs ys) (g : ℝ) :
    splitSourceProduct A color full (fun fs => g * splitSourceJet A t full [] fs) xs =
      splitSourceProduct A color full (fun fs => g * splitSourceJet A t full [] fs) ys := by
  induction h generalizing g with
  | nil => rfl
  | @cons X Y xs ys hXY hTail ih =>
    obtain ⟨R,hs,hr⟩ := hXY
    simp only [splitSourceProduct]
    congr 1
    · apply splitEvaluationFor_eq_of_rankReads R _ _ (geometry X.arity X.history)
        (geometry Y.arity Y.history)
      · intro U V M
        exact congrArg (g * ·) (splitSourceJet_nil_eq_of_relabel dom A t full
          (List.Forall₂.cons (SplitFactorRelabel.insert M color full hs hr) hTail))
      · intro w hw
        have hLeft := splitIndependentFactor_eq_canonical dom (A X.arity X.history)
          (geometry X.arity X.history) color full t hw
        have hRight := splitIndependentFactor_eq_canonical dom (A Y.arity Y.history)
          (geometry Y.arity Y.history) color full t hw
        have hXY : X.value t = Y.value t := SplitFactorRelabel.value_eq dom ⟨R,hs,hr⟩ t
        have hRest := splitSourceJet_nil_eq_of_relabel dom A t full hTail
        simp only [List.cons_append, List.nil_append, splitSourceJet, List.map_cons, List.prod_cons] at hRest ⊢
        rw [hXY, hLeft, hRight, hRest]
    · have hXY : X.value t = Y.value t := SplitFactorRelabel.value_eq dom ⟨R,hs,hr⟩ t
      simp only [splitSourceJet, List.map_cons, List.prod_cons, ← mul_assoc, hXY]
      exact ih (g * Y.value t)

theorem splitSourceJet_singleton_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (color : Fin 2) (full : Bool)
    {xs ys : List (SplitRawTreeTest D)} (h : List.Forall₂ SplitFactorRelabel xs ys) :
    splitSourceJet A t full [color] xs = splitSourceJet A t full [color] ys := by
  change incidentVariance D / 2 * splitSourceProduct A color full (splitSourceJet A t full []) xs =
    incidentVariance D / 2 * splitSourceProduct A color full (splitSourceJet A t full []) ys
  exact congrArg (incidentVariance D / 2 * ·)
    (by simpa only [one_mul] using splitSourceProduct_nil_eq_of_relabel dom A geometry t color full h 1)

def SplitIndependentRelabelOn {D : Trial} (A : SourceChoices D) : Prop :=
  ∀ (X Y : SplitRawTreeTest D) (color : Fin 2) (full : Bool) (w : ℝ), w ∈ Ioo 0 (1-D.s) →
    SplitFactorRelabel
      (splitIndependentRawTest D ((A X.arity X.history).independent w) color full)
      (splitIndependentRawTest D ((A Y.arity Y.history).independent w) color full)

private theorem splitSourceProduct_eq_of_relabel {D : Trial} (A : SourceChoices D)
    (geometry : AllGeometry A) (independent : SplitIndependentRelabelOn A)
    (color : Fin 2) (full : Bool)
    {xs ys : List (SplitRawTreeTest D)} (h : List.Forall₂ SplitFactorRelabel xs ys)
    (P Q : List (SplitRawTreeTest D) → ℝ)
    (hRead : ∀ {fs gs}, List.Forall₂ SplitFactorRelabel fs gs → P fs = Q gs) :
    splitSourceProduct A color full P xs = splitSourceProduct A color full Q ys := by
  induction h generalizing P Q with
  | nil => rfl
  | @cons X Y xs ys hXY hTail ih =>
    obtain ⟨R,hs,hr⟩ := hXY
    simp only [splitSourceProduct]
    congr 1
    · apply splitEvaluationFor_eq_of_rankReads R _ _ (geometry X.arity X.history)
        (geometry Y.arity Y.history)
      · intro U V M
        exact hRead (List.Forall₂.cons (SplitFactorRelabel.insert M color full hs hr) hTail)
      · intro w hw
        exact hRead (List.Forall₂.cons ⟨R,hs,hr⟩
          (List.Forall₂.cons (independent X Y color full w hw) hTail))
    · exact ih _ _ (fun h => hRead (List.Forall₂.cons ⟨R,hs,hr⟩ h))

theorem splitSourceJet_eq_of_Forall₂ {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (independent : SplitIndependentRelabelOn A) (t : ℝ) (full : Bool)
    (colors : List (Fin 2)) {xs ys : List (SplitRawTreeTest D)}
    (h : List.Forall₂ SplitFactorRelabel xs ys) :
    splitSourceJet A t full colors xs = splitSourceJet A t full colors ys := by
  induction colors generalizing xs ys with
  | nil => exact splitSourceJet_nil_eq_of_relabel dom A t full h
  | cons color colors ih =>
    change incidentVariance D / 2 * splitSourceProduct A color full (splitSourceJet A t full colors) xs =
      incidentVariance D / 2 * splitSourceProduct A color full (splitSourceJet A t full colors) ys
    exact congrArg (incidentVariance D / 2 * ·)
      (splitSourceProduct_eq_of_relabel A geometry independent color full h _ _ (fun R => ih R))

end SKUpper.Route.MarkedHeat
