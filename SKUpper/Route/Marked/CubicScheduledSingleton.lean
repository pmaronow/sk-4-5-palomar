module
public import SKUpper.Route.Marked.CubicScheduledFactors
public import SKUpper.Route.Marked.CubicSplitRankRelabel

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat
open Marked.NativeSchedule

variable {D : Trial} {I : Type} [MeasurableSpace I]

def ScheduledSplitFactor.toReadout {K : Constants D.β} {tag : TrialClass}
    (X : ScheduledSplitFactor D I) (dom : sourceTestDomain D K tag) (t : ℝ) :
    SplitTermReadout D I t :=
  ⟨X.test, X.value_measurable dom t⟩

theorem measurable_scheduledSplitJet_nil {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (t : ℝ) (full : Bool)
    (factors : List (ScheduledSplitFactor D I)) :
    Measurable (fun x => splitSourceJet A t full [] (factors.map (fun F => F.test x))) := by
  have h := measurable_splitJet_nil A full (factors.map (fun F => F.toReadout dom t))
  simp only [List.map_map] at h
  exact h

private theorem relabel_refl_list (factors : List (SplitRawTreeTest D)) :
    List.Forall₂ SplitFactorRelabel factors factors := by
  induction factors with
  | nil => exact .nil
  | cons F fs ih => exact .cons (SplitFactorRelabel.refl F) ih

private theorem relabel_same_prefix (before : List (SplitRawTreeTest D))
    {xs ys : List (SplitRawTreeTest D)} (h : List.Forall₂ SplitFactorRelabel xs ys) :
    List.Forall₂ SplitFactorRelabel (before ++ xs) (before ++ ys) := by
  induction before with
  | nil => exact h
  | cons X before ih => exact .cons (SplitFactorRelabel.refl X) ih

private theorem terminalIndependent_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (full : Bool) (color : Fin 2)
    (before : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (after : List (ScheduledSplitFactor D I)) :
    Measurable (fun x => ∫ w, splitSourceJet A t full []
      (before.map (fun Y => Y.test x) ++ [X.test x,
        splitIndependentRawTest D ((A X.arity (X.history.history x)).independent w) color full] ++
        after.map (fun Y => Y.test x)) ∂freeRanks D.s) := by
  have hM := measurable_splitJet_terminalIndependent dom A color full
    (before.map (fun Y => Y.toReadout dom t)) (after.map (fun Y => Y.toReadout dom t))
    (X.toReadout dom t) (fun x => geometry X.arity (X.history.history x))
  let _ : SFinite (freeRanks D.s) := by unfold freeRanks; infer_instance
  have hI := (hM.stronglyMeasurable.integral_prod_right' (ν := freeRanks D.s)).measurable
  convert hI using 1
  funext x
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
  simp only [indicator_of_mem hw, List.map_map, Function.comp_def,
    ScheduledSplitFactor.toReadout, ScheduledSplitFactor.test, RestorationSlope.SplitTestOn.test]

private theorem measurable_scheduledSplitProduct_terminal {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (full : Bool) (color : Fin 2)
    (before factors : List (ScheduledSplitFactor D I)) :
    Measurable (fun x => splitSourceProduct A color full
      (fun ys => splitSourceJet A t full [] (before.map (fun Y => Y.test x) ++ ys))
      (factors.map (fun Y => Y.test x))) := by
  induction factors generalizing before with
  | nil => exact measurable_const
  | cons X xs ih =>
    have hCell (s : MoveSlot X.history.ref.vertices X.arity) (c : Patterns D X.history s) :=
      measurable_scheduledSplitJet_nil dom A t full
        (appendCellFactors before X xs (cellOf A c) color full)
    have hRelabel (x : I) {U V : AddressedAppend (X.history.history x)}
        (M : ReservedAppendRelabelV8 (rankHistoryRelabelRefl (X.history.history x)) U V) :
        connectedSplitPayoff A t full [] before X xs color x U =
          connectedSplitPayoff A t full [] before X xs color x V := by
      apply splitSourceJet_nil_eq_of_relabel dom A t full
      simp only [List.append_assoc, List.singleton_append]
      exact relabel_same_prefix (before.map fun Y => Y.test x)
        (.cons (SplitFactorRelabel.insert (X := X.test x) (Y := X.test x)
          (U := U) (V := V) M color full (fun _ => rfl) (fun _ => rfl))
          (relabel_refl_list (xs.map fun Y => Y.test x)))
    have hW := measurable_connectedSplitPayoff_integral A geometry t full [] before X xs color
      (history_arity_pos X.history.ref) hCell hRelabel
    have hI := terminalIndependent_measurable dom A geometry t full color before X xs
    have hTail := ih (before ++ [X])
    convert ((hW.add (hI.const_mul D.s)).add hTail) using 1
    funext x
    simp only [Pi.add_apply, List.map_cons, splitSourceProduct, splitEvaluationFor_eq_connected_add_independent,
      List.map_append, List.map_cons, List.map_nil, List.singleton_append, List.append_assoc,
      connectedSplitPayoff, ScheduledSplitFactor.test, RestorationSlope.SplitTestOn.test]

theorem measurable_scheduledSplitJet_singleton {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (geometry : AllGeometry A)
    (t : ℝ) (full : Bool) (color : Fin 2) (factors : List (ScheduledSplitFactor D I)) :
    Measurable (fun x => splitSourceJet A t full [color] (factors.map (fun Y => Y.test x))) := by
  simpa only [splitSourceJet, List.map_nil, List.nil_append] using
    ((measurable_scheduledSplitProduct_terminal dom A geometry t full color [] factors).const_mul
      (incidentVariance D / 2))

end SKUpper.Route.MarkedHeat
