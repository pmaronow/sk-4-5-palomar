module
public import SX.Short.Statements.GrowthPartition
public import UPairBaseRank

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical ENNReal
open SKSharp SKSharp.UpperFlank

private theorem growth_density_bound {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) :
    R.ζ ≤ ENNReal.ofReal (fineDensity R.A R.v) • levelLength ∧
      0 ≤ fineDensity R.A R.v := by
  obtain ⟨h16, -, -, -, hdens, -⟩ := R.geom
  have hA : (0:ℝ) ≤ R.A := by
    have h : (16:ℝ) ≤ R.A := h16
    linarith
  refine ⟨R.sub.trans hdens, ?_⟩
  unfold fineDensity
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA _)) (Real.sqrt_nonneg _)

private theorem growth_rank_none {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) :
    ∃ x : p.T → ℝ, Measurable x ∧ R.χ.map x ≤ volume ∧
      (∀ᵐ z ∂ R.χ, x z ∈ Ioo 0 (R.ζ.real univ)) ∧
      (∀ᵐ z ∂ R.χ, cellIndex R.W (R.q z) = cellIndex R.W (rankMark R.ζ 0 (x z))) ∧
      R.q =ᵐ[R.χ] rankMark R.ζ 0 ∘ x := by
  obtain ⟨hζ, hK⟩ := growth_density_bound R
  have := R.ζfin
  have hq : R.χ.map R.q ≤ (1:ℝ≥0∞) • R.ζ := by
    rw [one_smul]
    exact R.list.markDom
  obtain ⟨hm, hdom, hgood⟩ := baseRank_projection R.list.markMeas hK hζ hq
  refine ⟨retainedRank R.ζ ∘ R.q, hm, ?_, ?_, ?_, ?_⟩
  · calc R.χ.map (retainedRank R.ζ ∘ R.q)
        ≤ (1:ℝ≥0∞) • volume.restrict (Ioo 0 (R.ζ.real univ)) := hdom
      _ = volume.restrict (Ioo 0 (R.ζ.real univ)) := one_smul _ _
      _ ≤ volume := Measure.restrict_le_self
  · filter_upwards [hgood] with z hz
    exact hz.1
  · filter_upwards [hgood] with z hz
    have hz2 : rankMark R.ζ 0 (retainedRank R.ζ (R.q z)) = R.q z := hz.2
    show cellIndex R.W (R.q z) = cellIndex R.W (rankMark R.ζ 0 (retainedRank R.ζ (R.q z)))
    rw [hz2]
  · filter_upwards [hgood] with z hz
    exact hz.2.symm

private theorem growth_mixed_rank_row {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N)
    (a : Option ℝ) (ha : a = none ∨ a = some 0) :
    ∃ x : p.T → ℝ, Measurable x ∧ R.χ.map x ≤ volume ∧
      (∀ᵐ z ∂ R.χ, x z ∈ Ioo 0 (R.ζ.real univ)) ∧
      (∀ᵐ z ∂ R.χ, cellIndex R.W (R.q z) = cellIndex R.W (rankMark R.ζ 0 (x z))) ∧
      R.mark a =ᵐ[R.χ] rankMark R.ζ 0 ∘ x := by
  rcases ha with rfl | rfl
  · exact growth_rank_none R
  · exact ⟨R.x, R.list.rankMeas, R.list.rankDom, R.list.good, R.list.linked,
      EventuallyEq.rfl⟩

public theorem GrowthMixedRank : SKSharp.GrowthMixedRankStatement := by
  intro p j
  apply Filter.Eventually.of_forall
  intro k
  apply Filter.Eventually.of_forall
  intro N R _ a ha
  exact growth_mixed_rank_row R a ha

end SKSharp.Short.Proofs
