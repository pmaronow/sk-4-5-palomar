module
public import SX.Move.Interface
public import SpineTrim
public import SpinePrune
public import KSpineOutsideTrim
public import ShortThermalNamedLaw

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

structure MoveKept (D : Trial) {O : Type} (G : (O → Configuration D.N) → ℝ)
    (a b : O) (i l : ℕ) (keep : Name O → Prop) (T : CompactTree (Name O)) : Prop where
  distinct : i ≠ l
  names : ((↑(marks (O := O) i ++ marks (O := O) l) : Multiset (Name O)) + T.labels).Nodup
  left : Sum.inl a ∈ T.labels
  right : Sum.inl b ∈ T.labels
  ka : keep (.inl a)
  kb : keep (.inl b)
  first : ∀ t, keep (mark i t)
  second : ∀ t, keep (mark l t)
  test : ∀ f g, (∀ o, Sum.inl o ∈ T.labels → keep (.inl o) → f o = g o) → G f = G g

def MoveProjectionKept {O : Type} (M : Finset (Name O)) (i l : ℕ)
    (keep : Name O → Prop) (T : CompactTree (Name O)) : Prop :=
  (∀ z ∈ M, keep z) ∧ (∀ t, mark i t ∈ M) ∧
  (∀ z ∈ M, z ∈ (↑(marks (O := O) i ++ marks (O := O) l) : Multiset (Name O)) + T.labels)

def moveGuard (D : Trial) (ht : 0 < D.ρ) {O : Type} (G : (O → Configuration D.N) → ℝ)
    (a b : O) (i l : ℕ) (S : Labels) (p : Level) (T : CompactTree (Name O)) : ℝ :=
  if T.labels.Nodup then clockGateProduct (hardClockGate p) (mixedSplitGates i l) T *
    mixedRowCharge D ht G a b i l S T else 0

def MoveGuardStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), WeakClock D →
    ∀ (O : Type) [Fintype O] (G : (O → Configuration D.N) → ℝ)
      (a b : O) (i l : ℕ) (S : Labels) (p : Level),
      Deletion.Ready (moveGuard D ht G a b i l S p)

def MovePayloadStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), WeakClock D →
    ∀ (O : Type) [Fintype O] (G : (O → Configuration D.N) → ℝ)
      (a b : O) (i l : ℕ) (S : Labels), S ⊆ {i,l} → ∀ (p : Level) (keep : Name O → Prop)
      (T V W : CompactTree (Name O)), MoveKept D G a b i l keep T →
    V.orderedForks → V.labels = (↑(marks (O := O) i ++ marks (O := O) l) : Multiset (Name O)) + T.labels →
    V.trimKeep keep = some W →
    clockGateProduct (hardClockGate p) (mixedSplitGates i l) V *
      (projectedScalarFactor D a b i l V * productMoment D ht G S V) =
        moveGuard D ht G a b i l S p W

def MoveDeleteRunStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), WeakClock D → VarianceClockMassTransport D →
    ∀ (O : Type) [Fintype O] (G : (O → Configuration D.N) → ℝ)
      (a b : O) (i l : ℕ) (S : Labels), S ⊆ {i,l} → ∀ (p : Level) (keep : Name O → Prop)
      (T U : CompactTree (Name O)), MoveKept D G a b i l keep T →
    T.orderedForks → T.trimKeep keep = some U →
    normalizedMixedRun D ht G a b i l S T p = normalizedMixedRun D ht G a b i l S U p

def MoveDeleteProjectionStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), WeakClock D → VarianceClockMassTransport D →
    ∀ (O : Type) [Fintype O] (G J : (O → Configuration D.N) → ℝ)
      (a b : O) (i l : ℕ) (M : Finset (Name O)) (p q : Level)
      (keep : Name O → Prop) (T U : CompactTree (Name O)),
    MoveKept D J a b i l keep T → MoveProjectionKept M i l keep T →
    T.orderedForks → T.trimKeep keep = some U →
    mixedProjectedRun D ht G p q a b i l M T = mixedProjectedRun D ht G p q a b i l M U

def MoveDeleteOriginalStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), WeakClock D → VarianceClockMassTransport D →
    ∀ (O : Type) [Fintype O] (G : (O → Configuration D.N) → ℝ)
      (a b : O) (i l : ℕ) (M : Finset (Name O)) (p : Level)
      (keep : Name O → Prop) (T U : CompactTree (Name O)),
    MoveKept D G a b i l keep T → MoveProjectionKept M i l keep T →
    T.orderedForks → T.trimKeep keep = some U →
    mixedOriginalResidual D ht G p a b i l M T = mixedOriginalResidual D ht G p a b i l M U

def MoveDeleteAugmentedStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), WeakClock D → VarianceClockMassTransport D →
    ∀ (O : Type) [Fintype O] (G : (O → Configuration D.N) → ℝ)
      (a b c d : O) (i l : ℕ) (M : Finset (Name O)) (p : Level), p < 1 →
    ∀ (keep : Name O → Prop) (K J : RightFrame (Name O) (marks i ++ marks l)),
    (∀ᶠ r in 𝓝[>] p, MoveKept D (augmentedMixedTest D G p c d) a b i l keep (K.treeAt r) ∧
      MoveProjectionKept M i l keep (K.treeAt r) ∧ (K.treeAt r).orderedForks ∧
      (K.treeAt r).trimKeep keep = some (J.treeAt r)) →
    mixedAugmentedResidual D ht G p a b c d i l M K =
      mixedAugmentedResidual D ht G p a b c d i l M J

def MoveDeleteStatement : Prop :=
  MoveDeleteRunStatement ∧ MoveDeleteProjectionStatement ∧
    MoveDeleteOriginalStatement ∧ MoveDeleteAugmentedStatement

def MoveDeletePartsStatement : Prop :=
  MoveGuardStatement ∧ MovePayloadStatement

end
end SKSharp
