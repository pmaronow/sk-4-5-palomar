module
public import SX.Short.Statements.Readout

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

public theorem ShortSeedChange : SKSharp.ShortSeedChangeStatement := by
  intro Z inst D ζ o χ a b r A S Θ C₀ j k d hab h
  unfold SKSharp.ShortSeedPrice at h ⊢
  obtain ⟨R, E, L₁, L₂, E₀, E₁, E₂, E₃, E₄, ha, hΘ, hS, hSW, hE, hκ, e, hδ, hCap, hInt,
    price, first, later, err, last⟩ := h
  refine ⟨{ R with value := fun w => match w with
              | [] => b
              | w' :: ws => R.value (w' :: ws) },
    E, L₁, L₂, E₀, E₁, E₂, E₃, E₄, rfl, hΘ, hS, hSW, hE, hκ, ?_, hδ, hCap, ?_, ?_, first,
    later, err, ?_⟩
  · refine ⟨e.stationary, ?_, e.zeroDifference, e.oneReadout⟩
    intro w hw
    cases w with
    | nil =>
      filter_upwards [e.linearDifference [] hw, hab] with z h1 h2
      rw [ha] at h1
      rw [h2] at h1
      exact h1
    | cons x xs => exact e.linearDifference (x :: xs) hw
  · intro w hw
    cases w with
    | nil =>
      have hi := hInt [] (Nat.zero_le _)
      rw [ha] at hi
      exact hi.congr hab
    | cons x xs => exact hInt (x :: xs) hw
  · intro w hw
    have p := price w hw
    exact ⟨p.moving, p.zeroScaled, p.left, p.zeroUnscaled, p.oneError, p.twoCurrent, p.cubic⟩
  · intro w hw
    cases w with
    | nil => simp at hw
    | cons x xs => exact last (x :: xs) hw

end SKSharp.Short.Proofs
