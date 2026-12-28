module
public import SKUpper.Statements.III.SingleForkRealizedQuadraticV4

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper
open FourPapersCommon

private theorem history_arity_pos {k : ℕ} (H : HistoryTree k) : 0 < k := by
  have spinAddress_nonempty {d : ℕ} (T : FiniteTerminalGenealogy d) : Nonempty (SpinAddress T) := by
    induction T with
    | leaf => exact ⟨()⟩
    | advance _ ih => exact ih
    | fork _ _ ih _ =>
      obtain ⟨a⟩ := ih
      exact ⟨.inl a⟩
  obtain ⟨a⟩ := spinAddress_nonempty H.original.tree
  exact Nat.zero_lt_of_lt (H.original.labels.symm a).isLt

theorem singleForkRealizedSourceV4_nonempty (source : SourceRealizationStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hβ : 1 < D.β) (hN : 2 ≤ D.N)
    (hD : SectionFive D K tag) : Nonempty (SingleForkRealizedSourceV4 D) := by
  classical
  let choices : SourceChoices D := fun k H =>
    Classical.choose (source D K tag hβ hN hD k H (history_arity_pos H))
  exact ⟨⟨choices, fun k H _ => Classical.choose_spec (source D K tag hβ hN hD k H (history_arity_pos H))⟩⟩

theorem SingleForkRealizedSourceV4.bothFresh_eq_add {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (S : SingleForkRealizedSourceV4 D) (htag : tag ≠ .ordinary) (hD : SectionFive D K tag)
    (inner : Marked.SingleForkMaskedInnerSectionsV4) (outer : Marked.SingleForkMaskedOuterSectionsV4)
    {q : Level} (hq : q ∈ physicalInterior) :
    S.bothFresh q = S.freshComponent false q + S.freshComponent true q := by
  have sections := Marked.singleForkRealizedSectionsV4 inner outer D K tag htag hD q hq
    S.choices S.realized
  exact Marked.singleForkBothFresh_eq_add_onV4 (S.appends q) (sections false) (sections true)

end SKUpper
