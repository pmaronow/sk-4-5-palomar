module
public import SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedMixedChildRank
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

def taggedNativeEmptyChildFactor {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (g : Couplings 1) (x : Fin 1 → ℝ) : ℝ :=
  let m := taggedScalarTerminalMean (responseScalarRow D) g
    (varianceMap D (T.level (T.parent i))) x
  let F := fun a : TreeAddress v => if onAncestry T i a.1 then (1 : ℝ) else 0
  (∑ j : Fin k, m * F (T.terminal j,1)) -
    ∫ b, m * F (choiceAddress D T b) ∂addressRankMeasure D T

theorem taggedNativeEmptyChildFactor_eq {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (hi : i ≠ 0) (g : Couplings 1) (x : Fin 1 → ℝ) :
    taggedNativeEmptyChildFactor D T i g x =
      cdf D (T.level (T.parent i)) *
        taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D (T.level (T.parent i))) x := by
  unfold taggedNativeEmptyChildFactor
  dsimp only
  rw [← Finset.mul_sum, integral_const_mul, ← mul_sub,
    taggedChildAddressDifference D T i hi, mul_comm]

def taggedNativeRetainedChildFactor {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (j : Fin k) (g : Couplings 1) (x : Fin 1 → ℝ) : ℝ :=
  let s := T.level (T.parent i)
  let f := taggedMixedChildMeetValue D g s x
  let F := fun a : TreeAddress v => if onAncestry T i a.1 then
    f (addressMeet T a (T.terminal j,1)) else 0
  (∑ l : Fin k, if l = j then 1 else F (T.terminal l,1)) -
    ∫ b, F (choiceAddress D T b) ∂addressRankMeasure D T

def taggedNativeRetainedChildCorrection (D : Trial) (g : Couplings 1) (s : Level)
    (x : Fin 1 → ℝ) : ℝ :=
  1 - (∫ t in Ioi s, taggedScalarPairFrom (responseScalarRow D) g
    (varianceMap D s) (varianceMap D t) x ∂freeMeasure D) -
    cdf D s * (taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x)^2

theorem taggedNativeTwoRetainedChildren {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (q : Fin (v+1)) (hInterior : T.level q < 1)
    (hAtom : (freeMeasure D) {T.level q} = 0)
    (i₀ i₁ : Fin (v+1)) (h₀ : i₀ ∈ taggedVertexChildren T q) (h₁ : i₁ ∈ taggedVertexChildren T q)
    (hDistinct : i₀ ≠ i₁) (j₀ j₁ : Fin k)
    (hJ₀ : onAncestry T i₀ (T.terminal j₀)) (hJ₁ : onAncestry T i₁ (T.terminal j₁))
    (g : Couplings 1) (x : Fin 1 → ℝ) :
    let C := taggedVertexChildren T q
    let s := T.level q
    let m := taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x
    let e := fun i => if i = i₀ ∨ i = i₁ then m else 1
    let f := fun i => if i = i₀ then taggedNativeRetainedChildFactor D T i j₀ g x
      else if i = i₁ then taggedNativeRetainedChildFactor D T i j₁ g x
      else taggedNativeEmptyChildFactor D T i g x
    let c := cdf D s
    let charge := vertexCharge D T q
    taggedChildPairSum C e f f -
      2 * charge * m * (∑ i ∈ C, f i * ∏ l ∈ C.erase i, e l) +
      (charge ^ 2 + c * charge) * m ^ 2 * (∏ i ∈ C, e i) =
      2 * taggedNativeRetainedChildCorrection D g s x ^ 2 := by
  let C := taggedVertexChildren T q
  let s := T.level q
  let m := taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x
  let e := fun i => if i = i₀ ∨ i = i₁ then m else 1
  let f := fun i => if i = i₀ then taggedNativeRetainedChildFactor D T i j₀ g x
    else if i = i₁ then taggedNativeRetainedChildFactor D T i j₁ g x else taggedNativeEmptyChildFactor D T i g x
  let c := cdf D s
  let d := fun i => f i - c * m * e i
  have child (i : Fin (v+1)) (hi : i ∈ C) : i ≠ 0 ∧ T.parent i = q := by
    simpa [C, taggedVertexChildren] using hi
  have zeroOutside (i : Fin (v+1)) (hi : i ∈ C) (h0 : i ≠ i₀) (h1 : i ≠ i₁) :
      d i = 0 := by
    obtain ⟨hn,hp⟩ := child i hi
    simp only [d, f, e, h0, h1, ite_false, or_self, mul_one]
    rw [taggedNativeEmptyChildFactor_eq D T i hn g x, hp]
    simp [c,m,s]
  have retained (i : Fin (v+1)) (hi : i ∈ C) (j : Fin k)
      (hJ : onAncestry T i (T.terminal j)) :
      taggedNativeRetainedChildFactor D T i j g x - c*m*m =
        taggedNativeRetainedChildCorrection D g s x := by
    obtain ⟨hn,hp⟩ := child i hi
    have h := taggedNativeRetainedChildRank hρ T i hn j hJ g x
    change taggedNativeRetainedChildFactor D T i j g x =
      1 - ∫ t in Ioi (T.level (T.parent i)),
        taggedScalarPairFrom (responseScalarRow D) g (varianceMap D (T.level (T.parent i)))
          (varianceMap D t) x ∂freeMeasure D at h
    rw [h, hp]
    unfold taggedNativeRetainedChildCorrection
    simp only [c,m,s,pow_two]
    ring
  have hd0 : d i₀ = taggedNativeRetainedChildCorrection D g s x := by
    change f i₀ - c*m*e i₀ = _
    simp only [f, e, true_or, ite_true]
    exact retained i₀ h₀ j₀ hJ₀
  have hd1 : d i₁ = taggedNativeRetainedChildCorrection D g s x := by
    change f i₁ - c*m*e i₁ = _
    simp only [f, e, Ne.symm hDistinct, ite_false, or_true, ite_true]
    exact retained i₁ h₁ j₁ hJ₁
  have hRest : (∏ l ∈ (C.erase i₀).erase i₁, e l) = 1 := by
    apply Finset.prod_eq_one
    intro l hl
    have hh := Finset.mem_erase.mp hl
    simp [e, hh.1, (Finset.mem_erase.mp hh.2).1]
  change _ = 2 * taggedNativeRetainedChildCorrection D g s x ^ 2
  rw [taggedWeightedVertexCentering D T q hInterior hAtom e f m]
  change taggedChildPairSum C e d d = _
  rw [taggedCenteredChildren_two C e d h₀ h₁ hDistinct zeroOutside, hRest, hd0, hd1, mul_one, pow_two]

end SKUpper.Route
