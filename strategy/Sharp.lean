module
public import SK
public import LowerCavity
public import LowBands

@[expose] public section

open SKUpper Filter
namespace SKSharp
noncomputable section

theorem lower_of_cavity {β : ℝ} (hβ : 1 < β) (h : LowerCavity β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * radius n^4 ≤ SKMeanBias.finiteBias n β :=
  lower_of_oscillation hβ (oscillation_of_cavity hβ h)

theorem upper_of_largeRelative {β α : ℝ} (hβ : 1 < β) (hα : α ≤ 1)
    (h : LargeRelativeMiddleVariance β α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, SKMeanBias.finiteBias n β ≤ C * radius n ^ 4 :=
  upper_of_trials hβ (trials_of_variance hβ (middleVariance_of_largeRelative hβ hα h))

theorem exactOrder_of_cavity_variance (β : ℝ) (hβ : 1 < β)
    (cavity : LowerCavity β) (variance : LargeRelativeMiddleVariance β (2/9)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n:ℝ)^(-(4/5:ℝ)) ≤ SKMeanBias.finiteBias n β ∧
      SKMeanBias.finiteBias n β ≤ C * (n:ℝ)^(-(4/5:ℝ)) :=
  exactOrder_of_inputs β hβ (oscillation_of_cavity hβ cavity)
    (middleVariance_of_largeRelative hβ (by norm_num : (2/9:ℝ) ≤ 1) variance)

theorem exactOrder_of_cavity_complement (β : ℝ) (hβ : 1 < β)
    (cavity : LowerCavity β) {k : ℝ} (hk : 0 ≤ k)
    (variance : LargeRelativeMiddleVarianceOnComplement β (2/9) k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n:ℝ)^(-(4/5:ℝ)) ≤ SKMeanBias.finiteBias n β ∧
      SKMeanBias.finiteBias n β ≤ C * (n:ℝ)^(-(4/5:ℝ)) :=
  exactOrder_of_cavity_variance β hβ cavity (largeRelative_of_lowNearComplement hβ hk variance)

end
end SKSharp
