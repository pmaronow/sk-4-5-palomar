module

public import SKUpper.Statements.VI.ReservedClassSevenOccupiedExhaustionV3

@[expose] public section
namespace SKUpper

def ReservedClassSevenOriginalReferenceV4Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (p q : Level), 0 < q → q ≤ p → p < 1 →
      ∀ A B : protectedAppendsChoice D p q,
        componentClassValueWith D q A.val (decide (q < p)) 6 =
          componentClassValueWith D q B.val (decide (q < p)) 6

end SKUpper
