module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.Lattice

@[expose] public section

namespace SKPortable

def positivePart (x : ℝ) : ℝ := max x 0

def clip (b x : ℝ) : ℝ := max (-b) (min b x)

def ScalarClipStatement : Prop :=
  ∀ b : ℝ, 0 ≤ b →
    (∀ x, |clip b x| ≤ b ∧ |clip b x| ≤ |x| ∧
      |x - clip b x| = positivePart (|x| - b)) ∧
    (∀ x y, |clip b x - clip b y| ≤ |x - y|) ∧
    (∀ x c, 0 ≤ c → |clip b x - clip c x| ≤ |b - c|)

def WeightedClipDifferenceStatement : Prop :=
  ∀ b x residual : ℝ, 0 ≤ b →
    |x| * |clip b (x + residual) - clip b x| ≤ 4 * b * |residual|

def anchoredClip (b a center x y : ℝ) : ℝ :=
  clip b x * clip (2 * |x| + a) y - center * y

def AnchoredClipLipschitzStatement : Prop :=
  ∀ b a center : ℝ, 0 ≤ b → b ≤ a → |center| ≤ b →
    (∀ x x' y, |anchoredClip b a center x y - anchoredClip b a center x' y| ≤
      5 * a * |x - x'|) ∧
    (∀ x y y', |anchoredClip b a center x y - anchoredClip b a center x y'| ≤
      2 * b * |y - y'|)

def AnchoredClipErrorStatement : Prop :=
  ∀ b a center x y residual : ℝ, 0 ≤ b → b ≤ a →
    |y * (clip b (x + residual) - center) - anchoredClip b a center x y| ≤
      9 * a * |residual| + b * positivePart (|y| - (2 * |x| + a))

def ClipRecoveryStatement : Prop :=
  ∀ b x residual : ℝ, 0 ≤ b →
    |x * (clip b (x + residual) - (x + residual))| ≤
      2 * residual ^ 2 + (if b / 2 < |x| then 2 * x ^ 2 else 0)

noncomputable def radialClip {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : ℝ) (w : H) : H :=
  if ‖w‖ ≤ r then w else (r / ‖w‖) • w

def RadialClipStatement : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (r : ℝ), 0 ≤ r →
    Continuous (radialClip (H := H) r) ∧
    (∀ w : H, ‖radialClip r w‖ ≤ r ∧
      ‖w - radialClip r w‖ = positivePart (‖w‖ - r))

def RadialFourthExcessStatement : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] (r : ℝ) (bounded residual : H),
    0 ≤ r → ‖bounded‖ ≤ 2 * r →
    positivePart (‖bounded + residual‖ ^ 2 - 16 * r ^ 2) ^ 2 ≤ 16 * ‖residual‖ ^ 4

end SKPortable
