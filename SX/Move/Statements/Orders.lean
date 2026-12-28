module
public import SX.Move.Interface

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

def MoveAugmentLabelsStatement : Prop :=
  ∀ (P : Type) [Fintype P] (a b : P) (B : Observations (Name P)) (p : Level),
    (combTree (.inl a) (.inl b) p B).labels = (active ∅).val →
    let e := jointInclusion P
    ∀ q : Level,
      (combTree (.inl (e a)) (.inl (e b)) q (jointAugment B p)).labels = (active ∅).val

def MoveAugmentWindowStatement : Prop :=
  ∀ (P : Type) (a b : P) (B : Observations (Name P)) (p : Level), p < 1 →
    StrictAt 0 (combTree (.inl a) (.inl b) p B) →
    let e := jointInclusion P
    let B' := jointAugment B p
    p ∈ B'.map Prod.fst ∧ (∀ z ∈ B'.map Prod.fst, z ≤ p) ∧
      ∃ q : Level, p < q ∧ q < 1 ∧ StrictAt 0 (combTree (.inl (e a)) (.inl (e b)) q B')

def MoveAugmentTestStatement : Prop :=
  ∀ (D : Trial) (P : Type) (G : (P → Configuration D.N) → ℝ) (a b : P),
    IgnoresMovingPair (D := D) G a b → ∀ p : Level,
    let e := jointInclusion P
    let H := fun w : (P ⊕ Bool) → Configuration D.N => G (w ∘ e)
    IgnoresMovingPair (D := D) (augmentedMixedTest D H p (.inr false) (.inr true)) (e a) (e b)

def MoveGateReverseStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (n : ℕ) (Q : CompactRow n)
    (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P)
    (T : CompactTree (Name P)) (p : Level) (i l : ℕ),
    combGateResponse D ht Q a b G T p i l true false =
      combGateResponse D ht Q a b G T p l i false true

def MoveSingleOrderStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    IgnoresMovingPair (D := D) G a b →
    ∀ (B : Observations (Name P)) (p : Level), p < 1 →
    let T := combTree (.inl a) (.inl b) p B
    StrictAt 0 T → T.labels = (active ∅).val →
    ∀ (R : Finset P), (∀ f g : P → Configuration D.N, (∀ x ∈ R, f x = g x) → G f = G g) →
    ∀ (i l : ℕ), i ≠ l →
    let Q := CompactRow.ofTrial D hn ht hc
    let e := jointInclusion P
    let H := fun w : (P ⊕ Bool) → Configuration D.N => G (w ∘ e)
    let J := augmentedMixedTest D H p (.inr false) (.inr true)
    let B' := jointAugment B p
    let V := fun q => combTree (.inl (e a)) (.inl (e b)) q B'
    let Z := jointSlope D ht.1 Q J (e a) (e b) B' p
    ∃ K : RightFrame (Name (P ⊕ Bool)) (marks i ++ marks l),
      (∀ q, K.treeAt q = V q) ∧
      Tendsto (jointSecond D ht.1 Q J (e a) (e b) B' i l) (𝓝[>] p) (𝓝 Z) ∧
      Q.alpha/2 * linearResponseSecondRight D ht.1 J (e a) (e b) i l K p = Z ∧
      Q.alpha^2/8 * combGateResponse D ht.1 Q a b G T p i l false true =
        blend D/2 * Z + Q.alpha^2/8 * jointMixedError D ht.1 G a b B p R i l K

def MoveOrdersPartsStatement : Prop :=
  MoveAugmentLabelsStatement ∧ MoveAugmentWindowStatement

end
end SKSharp
