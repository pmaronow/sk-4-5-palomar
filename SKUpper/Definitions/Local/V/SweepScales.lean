module
public import SKUpper.Definitions.Scales

@[expose] public section
noncomputable section
namespace SKUpper

def sweepLog (N : ℕ) : ℝ := logSize N ^ 3

def sweepTolerance (N : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (N : ℝ) ^ p * (sweepTolerance N p j + Real.exp (-2 * sweepLog N))

def sweepAmplitude (N : ℕ) (P : ℝ) : ℝ := P * logSize N ^ 18

def sweepBottomThreshold (N : ℕ) (H P : ℝ) : ℝ :=
  4 * H + 2 * (P * H + (N : ℝ) ^ (-(3 : ℝ)))

end SKUpper
