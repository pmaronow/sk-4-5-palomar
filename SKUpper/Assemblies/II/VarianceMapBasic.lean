module
public import SKUpper.Statements.II.VarianceMapBasic

@[expose] public section
noncomputable section
open Set

namespace SKUpper

theorem varianceMapBasic_of_deps : VarianceMapExtensionStatement → VarianceMapBasicStatement := by
  intro hextension D hD
  obtain ⟨hcontinuous, hrange, hsupport⟩ := hextension D hD
  have hc : 0 < fieldSpeed D.β D.ρ :=
    mul_pos (sq_pos_of_pos D.positiveBeta) hD.1
  have hα : 0 ≤ incidentVariance D := by
    have hN : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
    have ht : 0 ≤ oldTime D := by
      unfold oldTime
      linarith [D.timeRange.2]
    unfold incidentVariance
    positivity
  have hd : 0 < scalarSpeed D := by
    unfold scalarSpeed
    linarith
  let f := fun q : Level =>
    (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D
  have hf (q : Level) : f q ∈ Icc 0 1 := by
    have hq := q.property
    obtain ⟨h₀, h₁⟩ := hrange q
    constructor
    · exact div_nonneg (add_nonneg (mul_nonneg hc.le hq.1) (mul_nonneg hα h₀)) hd.le
    · apply (div_le_iff₀ hd).2
      rw [one_mul, scalarSpeed]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hq.2 hc.le).trans_eq (mul_one _))
        ((mul_le_mul_of_nonneg_left h₁ hα).trans_eq (mul_one _))
  refine ⟨hsupport, ?_, ?_⟩
  · intro q
    change ((projIcc 0 1 zero_le_one (f q) : Level) : ℝ) = f q
    rw [projIcc_of_mem zero_le_one (hf q)]
  · have hf' : Continuous f :=
      ((continuous_subtype_val.const_mul _).add (hcontinuous.const_mul _)).div_const _
    exact ((continuous_projIcc (h := zero_le_one)).comp hf').measurable

end SKUpper
