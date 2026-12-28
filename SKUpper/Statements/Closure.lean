module
public import SKUpper.Statements.Public
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def hardIndices (N : ℕ) := doublingNodes (hardStart N) (middleStart N 1)

def hardTime (N j : ℕ) := (doublingStep (hardStart N) (middleStart N 1) j).1

def HardChoice (N : ℕ) (β : ℝ) :=
  (j : {i : ℕ // i ∈ hardIndices N}) →
    {D : Trial // D.N = N ∧ D.β = β ∧ D.ρ = hardTime N j.val ∧ HardTrial D}

def hardPrice (D : Trial) :=
  let M := clockMass D.N D.β D.ρ
  D.ρ*varianceBudget D.N D.β D.ρ + D.ρ/(M*endpointWidth D.N) +
    D.ρ/(M*D.s) + (D.N:ℝ)⁻¹ + bottomWidth D.N D.ρ/M + D.ρ*(hardRadius D.N D.ρ)^2

def HardDefectStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j ∈ hardIndices N,
    ∀ D : Trial, D.N = N → D.β = β → D.ρ = hardTime N j → HardTrial D →
      D.ρ*defect D ≤ C*logSize N^C*hardPrice D ∧
      C*logSize N^C*hardPrice D ≤ C^2*logSize N^(2*C)*pressureBudget N

def endpointGap (N : ℕ) (β : ℝ) :=
  fieldMinimum N β 1 (scheduledFloor N β) - fieldMinimum N β 0 (scheduledFloor N β)

def ScalarClipping (β tilt₀ C : ℝ) : Prop :=
  0 < C ∧ 0 < tilt₀ ∧ tilt₀ ≤ β/4 ∧ ∀ tilt ∈ Icc 0 (2*tilt₀),
    floorValue β 0 / β ≤ floorValue β (tilt/β) / β ∧
    floorValue β (tilt/β) / β ≤ floorValue β 0 / β + C*tilt^5

def SuppliedAllowances (N : ℕ) (β : ℝ) (D : HardChoice N β) (b : ℕ → ℝ) : Prop :=
  ∀ (j : {i : ℕ // i ∈ hardIndices N}), hardTime N j.val * defect (D j).val ≤ b j.val

def TimeSumBiasStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    (∀ N : ℕ, 2 ≤ N → 0 ≤ SKMeanBias.finiteBias N β) ∧
    ∃ tilt₀ Cs C : ℝ, ScalarClipping β tilt₀ Cs ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      scheduledTilt N ≤ tilt₀ ∧ Nonempty (HardChoice N β) ∧
      ((hardIndices N).card : ℝ) ≤ C*logSize N ∧
      ∀ (D : HardChoice N β) (b : ℕ → ℝ), SuppliedAllowances N β D b →
        let G := endpointGap N β
        let cost := C*logSize N^C*pressureBudget N + C*∑ j ∈ hardIndices N, b j
        0 ≤ G ∧ G ≤ cost ∧ SKMeanBias.finiteBias N β ≤ 2*G+32*β*Cs*scheduledTilt N^5 ∧
          2*G+32*β*Cs*scheduledTilt N^5 ≤ cost

def LargeSizeStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    endpointGap N β ≤ C*logSize N^C*pressureBudget N ∧
      SKMeanBias.finiteBias N β ≤ C*logSize N^C*pressureBudget N

def FiniteSizeStatement : Prop := LargeSizeStatement ∧ SKMeanBias.FourFifthsStatement

def FiniteSizeAssemblyStatement : Prop :=
  HardDefectStatement → TimeSumBiasStatement → FiniteSizeStatement

end SKUpper
