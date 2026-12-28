module
public import SKUpper.Definitions.Local.III.TaggedSums
public import SKUpper.Statements.III.TaggedCumulantAlgebra

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def TaggedRestrictedMassStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ (k : ℕ) (H : HistoryTree k) (A : AddressedSource D H),
      0 < k → CanonicalAppendGeometry A →
      ∀ r ∈ physicalInterior,
        (withinMoveIntegral H (D := D) (fun i =>
          let J := i.apply A
          if atOriginalTag J.after (J.first, J.second) r then 1 else 0)) = 0

def TaggedCumulantRestrictedTransportStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag →
    ∀ p ∈ freeSupport D ∩ physicalInterior,
      (∀ (A : singleForkAppendsChoice D p),
        restrictedCumulantSum D A.val 0 1 p p =
          4 * rightCurvature D (varianceMap D p) / scalarSpeed D ^ 2) ∧
      ∀ q ∈ freeSupport D ∩ physicalInterior, q ≤ p →
        ∀ (A : protectedAppendsChoice D p q) (r s : Level), r ∈ ({p,q} : Set Level) →
        s ∈ ({p,q} : Set Level) →
          restrictedCumulantSum D A.val 0 1 r s =
            if r = p ∧ s = p then 4 * rightCurvature D (varianceMap D p) / scalarSpeed D ^ 2 else 0

def TaggedCumulantSumsOutsidePartnerCancellationStatement : Prop :=
  (∀ (D : Trial) (v k : ℕ) (T : MarkedSkeleton v k) (i : Fin (v + 1)), i ≠ 0 →
    strictSubtreeCharge D T i = (subtreeLabelCount T i : ℝ) - cdf D (T.level (T.parent i))) ∧
  ∀ (D : Trial) (v k : ℕ) (T : MarkedSkeleton v k) (q inside : Fin (v + 1)),
    T.level q ∈ physicalInterior → inside ≠ 0 → T.parent inside = q →
    let d := outsideChildGap D T q inside
    let atom := (freeMeasure D).real {T.level q}
    let vertex := vertexCharge D T q
    d = ((outgoingCount T q : ℝ) - 1) * cdf D (T.level q) ∧
    2 * (d - vertex) = -2 * atom ∧
    ∀ w : ℝ, (2 * (vertex - d)) * w = (2 * atom) * w

end SKUpper
