module

public import SKPortable.Scales
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

noncomputable section

open scoped BigOperators

namespace SKPortable

def ShellPowersStatement : Prop :=
  ∀ (N : ℕ) (β : ℝ), 0 < N → 0 < β →
    let s := scheduledFloor N β
    let A := hardStart N
    let P := pressureBudget N
    ((N : ℝ) * s)⁻¹ = β * (N : ℝ) ^ (-(21 / 25 : ℝ)) ∧
    (N : ℝ) ^ (-(2 : ℝ)) * A = (N : ℝ) ^ (-(12 / 5 : ℝ)) ∧
    (N : ℝ) ^ (-(2 / 3 : ℝ)) * A ^ (1 / 3 : ℝ) = P ∧
    (N : ℝ) ^ (-(10 / 13 : ℝ)) * s ^ (-(5 / 13 : ℝ)) * A ^ (3 / 13 : ℝ) =
      β ^ (5 / 13 : ℝ) * P

def HardFarScaleBoundsStatement : Prop :=
  ∀ (β cutoff : ℝ), 0 < β → 0 < cutoff →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t v : ℝ), 2 ≤ N →
      t ∈ Set.Icc (hardStart N) (middleStart N cutoff) → scheduledFloor N β ≤ v →
      let T := endpointWidth N
      let u := bandScale N t
      T ^ (4 / 9 : ℝ) * v ^ (-(1 / 3 : ℝ)) * u ^ (-(5 / 27 : ℝ)) ≤
        C * (N : ℝ) ^ (-(47 / 2025 : ℝ)) ∧
      T ^ (2 / 3 : ℝ) * v ^ (-(5 / 9 : ℝ)) * u ^ (-(1 / 9 : ℝ)) ≤
        C * (N : ℝ) ^ (-(1 / 27 : ℝ)) ∧
      T ^ (34 / 45 : ℝ) * v ^ (-(7 / 9 : ℝ)) * u ^ (-(11 / 135 : ℝ)) ≤
        C * (N : ℝ) ^ (-(43 / 2025 : ℝ)) ∧
      T ^ (2 / 3 : ℝ) * v ^ (-(4 / 9 : ℝ)) * u ^ (-(1 / 3 : ℝ)) ≤
        C * (N : ℝ) ^ (-(1 / 25 : ℝ)) ∧
      T ^ (24 / 35 : ℝ) * v ^ (-(5 / 7 : ℝ)) * u ^ (-(11 / 105 : ℝ)) ≤
        C * (N : ℝ) ^ (-(1 / 63 : ℝ))

def HardSurvivorWidthMarginsStatement : Prop :=
  ∀ (β cutoff : ℝ), 0 < β → 0 < cutoff →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t v : ℝ), 2 ≤ N →
      t ∈ Set.Icc (hardStart N) (middleStart N cutoff) → bandScale N t ≤ v →
      let u := bandScale N t
      let H := bottomWidth N t
      let D := baseDefect N β t
      scheduledFloor N β / u ≤ C * (N : ℝ) ^ (-(7 / 75 : ℝ)) ∧
      (N : ℝ)⁻¹ / u ≤ C * (N : ℝ) ^ (-(14 / 15 : ℝ)) ∧
      H / v ≤ C * (N : ℝ) ^ (-(1 / 15 : ℝ)) ∧
      D ^ (1 / 5 : ℝ) / u ≤ C * (N : ℝ) ^ (-(1 / 45 : ℝ)) ∧
      D ^ (1 / 5 : ℝ) / v ≤ C * (N : ℝ) ^ (-(1 / 45 : ℝ))

def CurvatureHeightMarginsStatement : Prop :=
  (∀ (z c_v : ℝ), z ∈ Set.Icc (1 / 15) (7 / 30) → c_v ∈ Set.Icc 0 (4 / 25) →
    (1 / 45 : ℝ) ≤ z / 3 ∧ (1 / 75 : ℝ) ≤ (z + c_v) / 5 ∧
    (1 / 27 : ℝ) ≤ 5 * z / 9 ∧ (1 / 15 : ℝ) ≤ z) ∧
  (∀ (z c_v : ℝ), 0 ≤ c_v → c_v ≤ z →
    0 ≤ 2 * (z - c_v) / 9 ∧ 4 * z / 9 ≤ 7 * z / 9 - c_v / 3)

def MiddleFarScaleBoundsStatement : Prop :=
  ∀ (β defectFactor : ℝ), 0 < β → 0 < defectFactor →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t Z v : ℝ),
      2 ≤ N → 0 < t → t ≤ stableStart N → 1 ≤ Z →
      scheduledFloor N β ≤ v →
      let P := pressureBudget N
      let T := endpointWidth N
      let s := scheduledFloor N β
      let M := clockMass N β t
      let u := bandScale N t
      let ε := rampWeight N
      let D := defectFactor * P * Z / t
      t * M ^ (-(2 / 3 : ℝ)) * s ^ (-(1 / 3 : ℝ)) * D ^ (2 / 9 : ℝ) ≤
        C * P * (N : ℝ) ^ (-(13 / 1350 : ℝ)) * Z ^ (2 / 9 : ℝ) ∧
      t * M ^ (-(8 / 9 : ℝ)) * s ^ (-(5 / 9 : ℝ)) ≤
        C * P * (N : ℝ) ^ (-(1 / 54 : ℝ)) ∧
      t * M ^ (-(8 / 9 : ℝ)) * s ^ (-(7 / 9 : ℝ)) * D ^ (2 / 45 : ℝ) ≤
        C * P * (N : ℝ) ^ (-(1 / 90 : ℝ)) * Z ^ (2 / 45 : ℝ) ∧
      t * M ^ (-(6 / 7 : ℝ)) * s ^ (-(5 / 7 : ℝ)) * D ^ (2 / 35 : ℝ) ≤
        C * P * (N : ℝ) ^ (-(1 / 350 : ℝ)) * Z ^ (2 / 35 : ℝ) ∧
      T ^ (4 / 9 : ℝ) * u ^ (-(5 / 9 : ℝ)) * v ^ (-(4 / 9 : ℝ)) * ε ^ (2 / 9 : ℝ) ≤
        C * (N : ℝ) ^ (-(749 / 1350 : ℝ)) ∧
      t * ε ^ 2 / v ^ 2 ≤ C * P * (N : ℝ) ^ (-(6 - 143 / 150 : ℝ)) ∧
      ((N : ℝ) * v)⁻¹ ≤ C * P * (N : ℝ) ^ (-(1 / 25 : ℝ))

def MiddleReserveMassStatement : Prop :=
  ∀ (T u v c : ℝ), 0 < T → 0 < u → 0 < v → 0 < c →
    let H := T / u
    let n := max 1 (v / H)
    let k := c * u / n
    0 < k ∧ n * k = c * u ∧
    (v ≤ H → n = 1 ∧ T * u * n ^ 2 = T * u) ∧
    (H < v → n = v / H ∧ T * u * n ^ 2 = v ^ 2 * u ^ 3 / T)

def MiddleReserveOverflowStatement : Prop :=
  ∀ (N : ℕ) (β cutoff c t v C L : ℝ),
    2 ≤ N → 0 < β → 0 < cutoff → 0 < c → 0 < C → 0 ≤ L → 0 < v → v ≤ 1 →
    middleStart N cutoff ≤ t → t ≤ stableStart N →
    let T := endpointWidth N
    let u := bandScale N t
    let H := bottomWidth N t
    let M := clockMass N β t
    let n := max 1 (v / H)
    let k := c * u / n
    let J₁ := C * L ^ 2 / (M * v)
    let J₂ := C * L * n * T / (M * v * k)
    T * Real.sqrt (v * J₁ / M) = Real.sqrt C * L * u * (H / M) ∧
    (T * Real.sqrt (v * J₂ / M)) ^ 2 = C * L * c⁻¹ * T * u * n ^ 2 * (H / M) ^ 2 ∧
    (v ≤ H → T * u * n ^ 2 ≤ (N : ℝ) ^ (-(1 / 5 : ℝ))) ∧
    (H < v → T * u * n ^ 2 ≤ ((4 * cutoff) ^ 3)⁻¹)

def StableMultiplierPowersStatement : Prop :=
  ∀ (N : ℕ) (β t : ℝ), 2 ≤ N → 0 < β → stableStart N ≤ t →
    (N : ℝ) ^ (-(4 / 15 : ℝ)) * t ^ (-(19 / 15 : ℝ)) ≤
      (N : ℝ) ^ (-(1 / 18 : ℝ)) ∧
    scheduledFloor N β ^ 2 / t ≤ (β⁻¹) ^ 2 * (N : ℝ) ^ (-(23 / 150 : ℝ)) ∧
    (N : ℝ)⁻¹ / t ≤ (N : ℝ) ^ (-(5 / 6 : ℝ))

def StableCostPowersStatement : Prop :=
  ∀ (N : ℕ) (t : ℝ), 2 ≤ N → stableStart N ≤ t →
    (N : ℝ)⁻¹ / t ≤ pressureBudget N * (N : ℝ) ^ (-(1 / 30 : ℝ)) ∧
    (N : ℝ)⁻¹ * t ^ (-(6 / 5 : ℝ)) ≤ pressureBudget N ∧
    (N : ℝ)⁻¹ * stableStart N ^ (-(6 / 5 : ℝ)) = pressureBudget N

def HardOverflowPowersStatement : Prop :=
  ∀ (N : ℕ) (β t v K : ℝ), 2 ≤ N → 0 < β → 0 < t → 0 ≤ v → 1 < K →
    let u := bandScale N t
    let M := clockMass N β t
    let H := bottomWidth N t
    let T := endpointWidth N
    let decay := (N : ℝ) ^ (-K)
    T * Real.sqrt (v * (v * decay ^ 2) / M) / (H / M) =
      u * v * Real.sqrt M * decay ∧
    u * v * Real.sqrt M * decay =
      (β / 2) * u ^ (1 / 2 : ℝ) * v * (N : ℝ) ^ (3 / 10 - K : ℝ)

def SublinearAbsorptionStatement : Prop :=
  (∀ (x A B p : ℝ), 0 ≤ x → 0 ≤ A → 0 ≤ B → 0 < p → p < 1 →
    x ≤ A + B * x ^ p → x ≤ max (2 * A) ((2 * B) ^ (1 / (1 - p)))) ∧
  (∀ (x C L d p : ℝ), 1 ≤ x → 0 ≤ C → 1 ≤ L → 0 ≤ d → 0 < p → p < 1 →
    x ≤ C * L ^ d * (1 + x ^ p) →
    x ≤ (2 * C) ^ (1 / (1 - p)) * L ^ (d / (1 - p)))

def LinearAbsorptionStatement : Prop :=
  ∀ (x remainder gap coefficient : ℝ),
    0 ≤ x → 0 < gap → coefficient ≤ 1 - gap →
    x ≤ coefficient * x + remainder → x ≤ remainder / gap

def doublingCount (a b : ℝ) : ℕ := ⌈Real.logb 2 (b / a)⌉₊

def doublingNodes (a b : ℝ) : Finset ℕ := Finset.range (doublingCount a b)

def doublingLeft (a : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ j * a

def doublingRight (a b : ℝ) (j : ℕ) : ℝ := min (doublingLeft a (j + 1)) b

def DyadicMeshStructureStatement : Prop :=
  ∀ (a b : ℝ), 0 < a → a ≤ b →
    let n := doublingCount a b
    (∀ j : ℕ, j ∈ doublingNodes a b ↔ doublingLeft a j < b) ∧
    (n = 0 ↔ a = b) ∧ doublingLeft a 0 = a ∧
    (∀ j : ℕ, j < n →
      let left := doublingLeft a j
      let right := doublingRight a b j
      a ≤ left ∧ left < right ∧ right ≤ b ∧ right - left ≤ left ∧
      (j + 1 < n → right = doublingLeft a (j + 1)) ∧
      (j + 1 = n → right = b))

def DyadicMeshCountStatement : Prop :=
  (∀ (a b : ℝ), 0 < a → a ≤ b →
    (doublingCount a b : ℝ) ≤ 1 + Real.logb 2 (b / a)) ∧
  (∀ (a b c d : ℝ), 0 < a → a ≤ b → b ≤ c → c ≤ d → d ≤ 1 →
    (doublingCount a b : ℝ) + doublingCount b c + doublingCount c d + doublingCount d 1 ≤
      4 + Real.logb 2 (1 / a)) ∧
  (∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    4 + Real.logb 2 (1 / firstTime N β) ≤ C * logSize N)

def DyadicPowerSumsStatement : Prop :=
  ∀ (a b r : ℝ), 0 < a → a ≤ b → 0 < r →
    (∑ j ∈ doublingNodes a b, (doublingLeft a j) ^ r) ≤ b ^ r / (1 - (2 : ℝ) ^ (-r)) ∧
    (∑ j ∈ doublingNodes a b, (a / doublingLeft a j) ^ r) ≤ 1 / (1 - (2 : ℝ) ^ (-r))

def ObjectiveAllowanceSumsStatement : Prop :=
  ∀ (N : ℕ) (cutoff : ℝ), 0 < N →
    let A := hardStart N
    let R := middleStart N cutoff
    let F := stableStart N
    let P := pressureBudget N
    let ε := rampWeight N
    A ≤ R → R ≤ F →
    (∑ j ∈ doublingNodes A R,
      doublingLeft A j * hardRadius N (doublingLeft A j) ^ 2) ≤ 4 * P + 4 * R * ε ^ 2 ∧
    (∑ j ∈ doublingNodes R F, doublingLeft R j * ε ^ 2) ≤ 2 * F * ε ^ 2

def ShellAllowanceSumStatement : Prop :=
  ∀ (a b thermal padding cubic young : ℝ),
    0 < a → a ≤ b → 0 ≤ thermal → 0 ≤ padding → 0 ≤ cubic → 0 ≤ young →
    let term := fun t : ℝ =>
      thermal / t + padding + cubic * t ^ (-(2 / 3 : ℝ)) + young * t ^ (-(10 / 13 : ℝ))
    (∑ j ∈ doublingNodes a b,
      (doublingRight a b j - doublingLeft a j) * term (doublingLeft a j)) ≤
    (doublingCount a b : ℝ) * thermal + 2 * padding * b +
      cubic * b ^ (1 / 3 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
      young * b ^ (3 / 13 : ℝ) / (1 - (2 : ℝ) ^ (-(3 / 13 : ℝ)))

def DyadicTelescopingStatement : Prop :=
  ∀ (a b : ℝ) (G : ℝ → ℝ) (cost : ℕ → ℝ), 0 < a → a ≤ b →
    (∀ j ∈ doublingNodes a b, G (doublingRight a b j) - G (doublingLeft a j) ≤ cost j) →
    G b - G a ≤ ∑ j ∈ doublingNodes a b, cost j

def FiniteAllowanceSumStatement : Prop :=
  ∀ (G : ℝ → ℝ) (N : ℕ) (β cutoff initial shell middle stable : ℝ)
    (b : ℕ → ℝ), 0 < N → 0 < β →
    let t₀ := firstTime N β
    let A := hardStart N
    let R := middleStart N cutoff
    let F := stableStart N
    let P := pressureBudget N
    let ε := rampWeight N
    0 < t₀ → t₀ ≤ A → A ≤ R → R ≤ F → F ≤ 1 →
    G t₀ - G 0 ≤ initial → G A - G t₀ ≤ shell →
    (∀ j ∈ doublingNodes A R,
      G (doublingRight A R j) - G (doublingLeft A j) ≤
        (β ^ 2 / 4) * (b j + doublingLeft A j * hardRadius N (doublingLeft A j) ^ 2)) →
    (∀ j ∈ doublingNodes R F,
      G (doublingRight R F j) - G (doublingLeft R j) ≤
        middle + (β ^ 2 / 4) * (doublingLeft R j * ε ^ 2)) →
    (∀ j ∈ doublingNodes F 1,
      G (doublingRight F 1 j) - G (doublingLeft F j) ≤ stable) →
    G 1 - G 0 ≤ initial + shell + (β ^ 2 / 4) * (∑ j ∈ doublingNodes A R, b j) +
      (β ^ 2 / 4) * (4 * P + 4 * R * ε ^ 2) +
      (doublingCount R F : ℝ) * middle + (β ^ 2 / 4) * (2 * F * ε ^ 2) +
      (doublingCount F 1 : ℝ) * stable

end SKPortable
