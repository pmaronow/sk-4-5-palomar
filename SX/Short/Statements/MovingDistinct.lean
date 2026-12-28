module
public import SX.Short.Statements.MovingExterior

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites

namespace MovingPlacement

def namedPrice : MovingRule := fun {_} {_} {x} {_} {h} d k =>
  d.strict → ∀ a ∈ Ioo d.t (1:Level), ∀ b ∈ Ico a (1:Level),
  (∀ e, ok (delta d a b e)) ∧
  (∀ e P, |delta d a b e P| ≤ Sides.price h k*((varianceMap x.D b:ℝ)-varianceMap x.D a)) ∧
  (∀ e, ok (change d a b e)) ∧ ∀ e P, Regular d (view d e P) →
    change d a b e P = (charge d (view d e P) - project d (level (view d e P))) * delta d a b e P

def distinctPay {h : ℕ} (F : Pay h) : Pay h := fun e P =>
  if (P.plug (exteriorLeaf 0 e)).labels.Nodup then F e P else 0

def gridAgreement : MovingRule := fun {_} {_} {x} {_} {_} d k =>
  d.strict → ∀ a ∈ Ioo d.t (1:Level), ∀ b ∈ Ico a (1:Level),
    ∀ c, Grid.Covers d c k → outside d (change d a b) = c.sum x.D (change d a b)

def MovingNamedPayoffStatement : Prop := MovingUniform namedPrice
def MovingNamedBalanceStatement : Prop := MovingAfter (movingBoth namedPrice canceled) balance
def MovingNamedSlicesStatement : Prop :=
  MovingAfter (movingBoth (movingBoth transfer fixed)
    (movingBoth movingPinData (movingBoth anchored namedPrice))) slices
def MovingNamedExteriorStatement : Prop :=
  MovingAfter (movingBoth (movingBoth balance gridAgreement) slices) movingExteriorPrice

end MovingPlacement
end
end SKSharp
