module
public import SKUpper.MarkedAdapters.NativeCanonicalFutureArmV4
import all SKUpper.Marked.NativeAppend
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private linearLeaf_unique from SKUpper.Marked.NativeAppend

private def pairTerminalLabel (d : ℕ) :
    Bool → SpinAddress (.fork (finiteCascadeLinearTerminalTree d) (finiteCascadeLinearTerminalTree d))
  | false => .inl (finiteCascadeLinearLeaf d)
  | true => .inr (finiteCascadeLinearLeaf d)

private def pairTerminalLabels (d : ℕ) :
    Bool ≃ SpinAddress (.fork (finiteCascadeLinearTerminalTree d) (finiteCascadeLinearTerminalTree d)) :=
  Equiv.ofBijective (pairTerminalLabel d) ⟨by intro a b h; cases a <;> cases b <;>
    simp_all only [pairTerminalLabel, reduceCtorEq], by
    intro b
    cases b with
    | inl b => exact ⟨false,congrArg Sum.inl (linearLeaf_unique d b).symm⟩
    | inr b => exact ⟨true,congrArg Sum.inr (linearLeaf_unique d b).symm⟩⟩

theorem delayedSpinArm_exactLabelsV4 (m p d : ℕ) (hp : p ≤ d) :
    let A := delayedSpinArmV4 m p d
    ∃ e : Bool ≃ SpinAddress A.tree,
      (∀ y : RowRecords m A.tree, spinAt (e false) y = (A.read y).1) ∧
      (∀ y : RowRecords m A.tree, spinAt (e true) y = (A.read y).2) ∧
      observationCommonLevel A.tree (e false) (e true) = p := by
  induction d with
  | zero =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero hp
    exact ⟨pairTerminalLabels 0,fun _ => rfl,fun _ => rfl,rfl⟩
  | succ d ih =>
    by_cases h : p < d+1
    · have hp' : p ≤ d := by omega
      obtain ⟨e,h₁,h₂,hm⟩ := ih hp'
      rw [delayedSpinArmV4, ite_eq_left h]
      exact ⟨e,fun y => h₁ y.2,fun y => h₂ y.2,hm⟩
    · have e : p = d+1 := le_antisymm hp (le_of_not_gt h)
      subst p
      rw [delayedSpinArmV4, ite_eq_right (lt_irrefl _)]
      exact ⟨pairTerminalLabels (d+1),fun y => finiteCascadeLinearLeaf_spin _ y.1,
        fun y => finiteCascadeLinearLeaf_spin _ y.2,rfl⟩

end SKUpper.Marked
