module
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper

def atOriginalTag {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k) (r : Level) : Prop :=
  pairMeet H.original ab = r ∧
    (H.testedOrigin ab = .earlier ∨ H.testedOrigin ab = .later)

def restrictedCumulantSum {k : ℕ} (D : Trial) (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) : ℝ :=
  A.integral (fun i j =>
    let X := A.summand i j
    if atOriginalTag X.history X.first r ∧ atOriginalTag X.history X.second s then
      scalarSourceCumulant D X a b else 0)

def subtreeLabelCount {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) : ℕ :=
  (Finset.univ.filter fun a : Fin k => onAncestry T i (T.terminal a)).card

def strictSubtreeCharge {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (i : Fin (v + 1)) : ℝ :=
  (addressMeasure D T).real {z | onAncestry T i z.1}

def outsideChildGap {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (q inside : Fin (v + 1)) : ℝ :=
  ∑ i ∈ (Finset.univ.filter fun i => i ≠ 0 ∧ T.parent i = q ∧ i ≠ inside),
    ((subtreeLabelCount T i : ℝ) - strictSubtreeCharge D T i)

end SKUpper
