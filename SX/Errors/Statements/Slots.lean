module
public import SX.Errors.Interface

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.CompactShape Heat.Spine Heat.Placement Heat.Sites Heat.MarkedNames

def errSlotNames {X : Type} (B : Observations X) : List X :=
  B.flatMap fun z => [z.2.1, z.2.2]

def errSlotPast {X : Type} (B : Observations X) (p : Level) : Prop :=
  (errSlotNames B).Nodup ∧ ∀ z ∈ B, z.1 ≤ p

def errSlotRead {X : Type} (D : Trial) (S : Spine X) (q : Level) (a b : X)
    (w : ℝ) (z : SideOutcome D.N S) : ℝ :=
  (overlap D.N (readSideName D S z a) (readSideName D S z b) - expectedSelfOverlap D q) / w

def errSlotAt {X : Type} (D : Trial) (S : Spine X) (p q : Level) (a b : X) : Prop :=
  ∃ c : SidePairSlot p q S, c.leftName = a ∧ c.rightName = b ∧
    (∀ w z, c.charge D w z = errSlotRead D S q a b w z) ∧
    (2 ≤ D.N → 0 < D.ρ → ∀ (w : ℝ) (k : ℕ),
      (fun ω : Path.Point D => ∫ z, |errSlotRead D S q a b w z|^k ∂S.trialSideKernel D ω)
        =ᵐ[Path.law D] pairProjection D p q w k)

def errSlotsOn {X : Type} (D : Trial) (p : Level) (B : Observations X) : Prop :=
  (forestShapeLabels (comb B).sideShape).Nodup ∧
    ∀ z ∈ B, errSlotAt D (comb B) p z.1 z.2.1 z.2.2

def SlotsPlacementStatement : Prop :=
  ∀ (X : Type) (D : Trial) (S : Spine X) (p q : Level) (R : CompactForest X) (a b : X),
    (forestShapeLabels S.sideShape).Nodup → SideSlot (min p q) R S → R.forward (min p q) →
    a ≠ b → (∀ x ∈ ({a,b} : Finset X), (forestShapeLabels (forestShapeOf R).1).count x = 1) →
    (R.trimKeep (fun x => x ∈ ({a,b} : Finset X)) = delayedPairForest a b q ∨
      (min p q = q ∧ R.trimKeep (fun x => x ∈ ({a,b} : Finset X)) = Spine.two a b)) →
    errSlotAt D S p q a b

def SlotsDirectStatement : Prop :=
  ∀ (X : Type) (D : Trial) (S : Spine X) (p q : Level) (a b : X),
    (forestShapeLabels S.sideShape).Nodup → q ≤ p → a ≠ b →
    SideSlot q (Spine.two a b) S → errSlotAt D S p q a b

def SlotsCombLabelsStatement : Prop :=
  ∀ (X : Type) (B : Observations X),
    forestShapeLabels (comb B).sideShape = (↑(errSlotNames B) : Multiset X) ∧
    ((errSlotNames B).Nodup → ∀ z ∈ B, z.2.1 ≠ z.2.2)

def SlotsCombLocateStatement : Prop :=
  ∀ (X : Type) (B : Observations X), ∀ z ∈ B,
    Nonempty (SideSlot z.1 (Spine.two z.2.1 z.2.2) (comb B))

def SlotsCombStatement : Prop :=
  ∀ (X : Type) (D : Trial) (p : Level) (B : Observations X),
    errSlotPast B p → errSlotsOn D p B

def SlotsJointNamesStatement : Prop :=
  ∀ (j : ℕ) (u : Fin j → Level) (p : Level), (∀ i, u i ≤ p) →
    errSlotPast (jointPast u) p

def SlotsJointListStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (u : Fin j → Level) (p : Level), (∀ i, u i ≤ p) →
    errSlotsOn D p (jointPast u)

def SlotsRenameStatement : Prop :=
  ∀ (X Y : Type) (e : X → Y), Function.Injective e →
    ∀ (B : Observations X) (t p : Level) (a b : Y), errSlotPast B t → t ≤ p →
    a ≠ b → a ∉ range e → b ∉ range e →
    errSlotPast (renameObservations e B ++ [(t,a,b)]) p

def SlotsAugmentStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (u : Fin j → Level) (t p : Level),
    (∀ i, u i ≤ t) → t ≤ p → errSlotsOn D p (jointAugment (jointPast u) t)

def SlotsTiedSeedStatement : Prop :=
  ∀ (D : Trial) (q t p : Level), q ≤ t → t ≤ p →
    let M := jointPast (j := 0) (fun _ => t)
    let C := jointPast (j := 1) (fun _ => q)
    errSlotsOn D t M ∧ errSlotsOn D p (jointAugment M t) ∧
    errSlotsOn D t C ∧ errSlotsOn D p (jointAugment C t)

end
end SKSharp
