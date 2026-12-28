module
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section
namespace SKUpper

def ReservedScalarSeparatedMomentV5Statement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      VarianceClockGeometry D → VarianceClockMassTransport D →
      ∀ (k : ℕ) (H : HistoryTree k) (Y : ConnectedSummand H) (a b : Fin k)
        (F : Finset (Fin 3)) (j : Fin 3), j ∈ F →
        let G := Y.history.original
        let q := pairMeet G (Y.pair a b j)
        (∀ e ∈ F, e ≠ j → q < pairMeet G (Y.pair a b e)) →
          |scalarPairMoment D Y a b F| ≤ C * (varianceMap D q : ℝ)

def ReservedClassFourEarlyScalarMomentsV5Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ (tag : TrialClass), tag ≠ .ordinary → SectionFive D K' tag →
      ∀ (p q : Level), q < p → p ∈ freeSupport D → q ∈ freeSupport D →
      p ∈ physicalInterior → q ∈ physicalInterior →
      ∀ (A : protectedAppendsChoice D p q),
        ∀ (u : A.val.FirstChoice), ReservedMoveLegalV4 D A.val.base u →
          ∀ (v : A.val.SecondChoice u), ReservedMoveLegalV4 D (u.apply A.val.first).after v →
            let Y := A.val.summand u v
            ∀ (j : Fin 3), (j = 1 ∧ Y.history.testedOrigin Y.first = .earlier ∧
                Y.history.testedOrigin Y.second = .later) ∨
              (j = 2 ∧ Y.history.testedOrigin Y.first = .later ∧
                Y.history.testedOrigin Y.second = .earlier) →
              ∀ (F : Finset (Fin 3)), j ∈ F →
                |scalarPairMoment D Y 0 1 F| ≤ C * (varianceMap D q : ℝ)

end SKUpper
