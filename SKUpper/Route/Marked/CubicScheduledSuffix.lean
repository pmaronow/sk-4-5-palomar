module
public import SKUpper.Route.Marked.CubicScheduledSingleton
public import SKUpper.Route.Marked.CubicIndependentRankSections

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace SKUpper.Route.MarkedHeat
open Marked.NativeSchedule

private def SuffixMeasurable {D : Trial} (A : SourceChoices D) (t : ℝ) (full : Bool)
    (suffix : List (Fin 2)) : Prop :=
  ∀ (I : Type) [MeasurableSpace I] (factors : List (ScheduledSplitFactor D I)),
    Measurable (fun x => splitSourceJet A t full suffix (factors.map (fun F => F.test x)))

private theorem factorList_refl {D : Trial} (xs : List (SplitRawTreeTest D)) :
    List.Forall₂ SplitFactorRelabel xs xs := by
  induction xs with
  | nil => exact .nil
  | cons X xs ih => exact .cons (SplitFactorRelabel.refl X) ih

private theorem factorList_prefix {D : Trial} (xs : List (SplitRawTreeTest D))
    {u v : List (SplitRawTreeTest D)} (h : List.Forall₂ SplitFactorRelabel u v) :
    List.Forall₂ SplitFactorRelabel (xs ++ u) (xs ++ v) := by
  induction xs with
  | nil => exact h
  | cons a xs ih => exact .cons (SplitFactorRelabel.refl a) ih

theorem connectedSuffix_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (g : AllGeometry A) (t : ℝ)
    (full : Bool) (suffix : List (Fin 2)) {I : Type} [MeasurableSpace I]
    (before : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (after : List (ScheduledSplitFactor D I)) (c : Fin 2) (x : I)
    {U V : AddressedAppend (X.history.history x)}
    (M : ReservedAppendRelabelV8 (rankHistoryRelabelRefl (X.history.history x)) U V) :
    connectedSplitPayoff A t full suffix before X after c x U =
      connectedSplitPayoff A t full suffix before X after c x V := by
  apply splitSourceJet_eq_of_Forall₂ dom A g (splitIndependentRelabel_of_geometry A g) t full suffix
  simp only [List.append_assoc,List.singleton_append]
  exact factorList_prefix _ (.cons
    (SplitFactorRelabel.insert (X := X.test x) (Y := X.test x) (U := U) (V := V) M c full
      (fun _ => rfl) (fun _ => rfl)) (factorList_refl _))

private theorem measurable_scheduledProduct_suffix {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (g : AllGeometry A) (t : ℝ)
    (full : Bool) (c : Fin 2) (suffix : List (Fin 2)) (tail : SuffixMeasurable A t full suffix)
    {I : Type} [MeasurableSpace I] (before factors : List (ScheduledSplitFactor D I)) :
    Measurable (fun x => splitSourceProduct A c full
      (fun ys => splitSourceJet A t full suffix (before.map (fun Y => Y.test x) ++ ys))
      (factors.map (fun Y => Y.test x))) := by
  induction factors generalizing before with
  | nil => exact measurable_const
  | cons X xs ih =>
    have hCell (s : MoveSlot X.history.ref.vertices X.arity) (P : Patterns D X.history s) :=
      tail _ (appendCellFactors before X xs (cellOf A P) c full)
    have hW := measurable_connectedSplitPayoff_integral A g t full suffix before X xs c
      (history_arity_pos X.history.ref) hCell (connectedSuffix_relabel dom A g t full suffix before X xs c)
    have hI := measurable_masked_independentSplitPayoff dom A g t full suffix before X xs c tail
    let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
    have hRank : Measurable (fun x => ∫ w,
        independentSplitPayoff A t full suffix before X xs c x w ∂freeRanks D.s) := by
      convert (hI.stronglyMeasurable.integral_prod_right' (ν := freeRanks D.s)).measurable using 1
      funext x
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
      exact (indicator_of_mem hw _).symm
    convert ((hW.add (hRank.const_mul D.s)).add (ih (before ++ [X]))) using 1
    funext x
    simp only [Pi.add_apply,List.map_cons,splitSourceProduct,splitEvaluationFor_eq_connected_add_independent,
      List.map_append,List.map_nil,List.singleton_append,List.append_assoc,connectedSplitPayoff,
      independentSplitPayoff,ScheduledSplitFactor.test,RestorationSlope.SplitTestOn.test]

theorem measurable_scheduledSplitJet {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (g : AllGeometry A) (t : ℝ)
    (full : Bool) (suffix : List (Fin 2)) {I : Type} [MeasurableSpace I]
    (factors : List (ScheduledSplitFactor D I)) :
    Measurable (fun x => splitSourceJet A t full suffix (factors.map (fun Y => Y.test x))) := by
  have all : ∀ moves, SuffixMeasurable A t full moves := by
    intro moves
    induction moves with
    | nil => exact fun _ _ ys => measurable_scheduledSplitJet_nil dom A t full ys
    | cons c moves ih =>
      intro J _ ys
      simpa only [splitSourceJet,List.map_nil,List.nil_append] using
        (measurable_scheduledProduct_suffix dom A g t full c moves ih [] ys).const_mul (incidentVariance D/2)
  exact all suffix I factors

end SKUpper.Route.MarkedHeat
