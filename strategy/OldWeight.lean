module
public import TwoCopy

@[expose] public section

open SpinGlass SpinGlass.Targets
open scoped BigOperators

namespace SKSharp.TwoCopy
noncomputable section

def oldWeight {n : ℕ} (β : ℝ) (g : SKMeanBias.Couplings n) (σ : Config n) : ℝ :=
  Real.exp (SKMeanBias.hamiltonian β g σ) / SKMeanBias.partitionFunction β g

theorem partitionFunction_pos {n : ℕ} (β : ℝ) (g : SKMeanBias.Couplings n) :
    0 < SKMeanBias.partitionFunction β g :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem oldWeight_pos {n : ℕ} (β : ℝ) (g : SKMeanBias.Couplings n) (σ : Config n) :
    0 < oldWeight β g σ :=
  div_pos (Real.exp_pos _) (partitionFunction_pos β g)

theorem oldWeight_sum {n : ℕ} (β : ℝ) (g : SKMeanBias.Couplings n) :
    ∑ σ : Config n, oldWeight β g σ = 1 := by
  simp only [oldWeight,← Finset.sum_div]
  exact div_self (partitionFunction_pos β g).ne'

theorem oldWeight_le_one {n : ℕ} (β : ℝ) (g : SKMeanBias.Couplings n) (σ : Config n) :
    oldWeight β g σ ≤ 1 := by
  rw [← oldWeight_sum β g]
  exact Finset.single_le_sum (f := oldWeight β g) (fun τ _ => (oldWeight_pos β g τ).le)
    (Finset.mem_univ σ)

end
end SKSharp.TwoCopy
