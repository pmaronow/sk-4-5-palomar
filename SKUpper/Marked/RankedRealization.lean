module
public import SKUpper.Marked.GenealogySourceSectionAssembly

@[expose] public section
noncomputable section
namespace SKUpper.Marked
open FourPapersCommon

def ChosenRankSectionsStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∃ A : AddressedSource D H,
    CanonicalAppendGeometry A ∧ ∀ ζ c P, RankedSourceSections D H.skeleton (rankedSourceTests D A ζ c P)

theorem realization_of_chosenRanks (norm : RawNormalizationStatement) (rank : ChosenRankSectionsStatement) :
    SourceRealizationStatement := by
  intro D K tag hβ hN hD k H hk
  have dom : sourceTestDomain D K tag := ⟨hβ,hN,hD⟩
  obtain ⟨A,geometry,sections⟩ := rank D K tag dom k H hk
  exact ⟨A,geometry,fun ζ c P => rankedSourceIntegrable_of_sections K tag dom norm A ζ c P (sections ζ c P)⟩

private def firstAddress : {d : ℕ} → (T : FiniteTerminalGenealogy d) → SpinAddress T
  | _, .leaf => ()
  | _, .advance T => firstAddress T
  | _, .fork T _ => Sum.inl (firstAddress T)

theorem chooseRealizedSource (realize : SourceRealizationStatement) {D : Trial}
    (K : Constants D.β) (tag : TrialClass) (dom : sourceTestDomain D K tag) :
    ∃ A : SourceChoices D, RealizedSourceChoices D A := by
  have supply (k : ℕ) (H : HistoryTree k) := realize D K tag dom.1 dom.2.1 dom.2.2 k H
    (Nat.zero_lt_of_lt (H.original.labels.symm (firstAddress H.original.tree)).isLt)
  exact ⟨fun k H => (supply k H).choose,fun k H _ => (supply k H).choose_spec⟩

end SKUpper.Marked
