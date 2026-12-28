module
public import SKUpper.Definitions.Powers

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def HardCutsHardFarPowerLedgerStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (Cw kw : ℝ), 1 < β → 0 < Cw → 0 ≤ kw →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ (N : ℕ) (ρ v Δ j : ℝ), Standing K N →
        ρ ∈ Icc (hardStart N) (middleStart N K.cutoff) →
        v ∈ Icc (scheduledFloor N β) 1 →
        let T := endpointWidth N
        let u := bandScale N ρ
        let M := clockMass N β ρ
        let Db := baseDefect N β ρ
        let Q := varianceBudget N β ρ
        let F := C * (logSize N)^k
        0 ≤ Δ → Δ ≤ Cw * (logSize N)^kw * Db^(1/5:ℝ) →
        0 ≤ j → j ≤ Cw * Db^(1/5:ℝ) →
        let pref := M^(-(2/3):ℝ) * v^(-(5/9):ℝ)
        pref * (v * Db)^(2/9:ℝ) ≤ F * Q ∧
        pref * (M⁻¹)^(2/9:ℝ) ≤ F * Q ∧
        pref * (Δ / (M*v))^(2/9:ℝ) ≤ F * Q ∧
        pref * (ρ * (4*T*u + rampWeight N) * Real.sqrt (2*v))^(2/9:ℝ) ≤ F * Q ∧
        M^(-(6/7):ℝ) * v^(-(5/7):ℝ) * j^(2/7:ℝ) ≤ F * Q

def HardNearWidthPowerStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (Cw kw : ℝ), 1 < β → 0 < Cw → 0 ≤ kw →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ (N : ℕ) (ρ v : ℝ), Standing K N →
        ρ ∈ Icc (hardStart N) (middleStart N K.cutoff) →
        v ∈ Icc (scheduledFloor N β) 1 →
        let s := scheduledFloor N β
        let u := bandScale N ρ
        let Db := baseDefect N β ρ
        let Δ := Cw * (logSize N)^kw * (s + Db^(1/5:ℝ) + (N:ℝ)⁻¹)
        let F := C * (logSize N)^k
        Δ ≤ F * Db^(1/5:ℝ) ∧ Δ^2 / s ≤ F ∧
        (u ≤ v → Δ / v ≤ F * (N:ℝ)^(-(1/45):ℝ))

def MiddleIrregularScaleStatement : Prop :=
  ∀ (C₀ C₁ : ℝ), 0 < C₀ → 0 < C₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ (T u v s δ E Z : ℝ),
      0 < T → 0 < u → u ≤ v → 0 < s → 0 ≤ δ → δ ≤ s → s^2 ≤ C₀*T →
      0 ≤ E → 0 ≤ Z → E ≤ C₀*T^2*u*Z →
      let Δ₀ := s + min 1 (E^(1/5:ℝ)) + δ
      v < C₁*Δ₀ →
      u*(v+Δ₀) ≤ C*T*(1+Real.sqrt Z)

end SKUpper
