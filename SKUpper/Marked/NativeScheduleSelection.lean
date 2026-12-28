module
public import SKUpper.Marked.NativeScheduleSeeds
public import SKUpper.MarkedAdapters.AttachmentRankIntake

@[expose] public section
noncomputable section
open FourPapersCommon

namespace SKUpper.Marked.NativeSchedule

def selectedChoices {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) : SourceChoices D :=
  (chooseRealizedSource sourceRealizationV2 K tag domain).choose

theorem history_arity_pos {k : ℕ} (H : HistoryTree k) : 0 < k := by
  have nonemptyLeaves {d : ℕ} (T : FiniteTerminalGenealogy d) : Nonempty (SpinAddress T) := by
    induction T with
    | leaf => exact ⟨()⟩
    | advance _ ih => exact ih
    | fork _ _ ih _ =>
      obtain ⟨a⟩ := ih
      exact ⟨.inl a⟩
  obtain ⟨a⟩ := nonemptyLeaves H.original.tree
  exact Nat.zero_lt_of_lt (H.original.labels.symm a).isLt

theorem selectedGeometry {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) : AllGeometry (selectedChoices K tag domain) :=
  fun k H => ((chooseRealizedSource sourceRealizationV2 K tag domain).choose_spec k H
    (history_arity_pos H)).1

def selectedSingleForkSecondAppend {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (q : SingleForkExterior) (w v : ℝ) :
    AddressedAppend (singleForkFirstAppend (selectedChoices K tag domain)
      (selectedGeometry K tag domain) q w).after :=
  singleForkSecondAppend (selectedChoices K tag domain) (selectedGeometry K tag domain) q w v

end SKUpper.Marked.NativeSchedule
