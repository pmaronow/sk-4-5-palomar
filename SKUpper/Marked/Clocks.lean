module
public import SKUpper.Marked.ActualRow

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace SKUpper.Marked

theorem extendedMean_zero (D : Trial) : extendedMean D 0 = 0 := by
  simp [extendedMean, clockAnchors, anchorMean]

theorem extendedMean_one (D : Trial) : extendedMean D 1 = 1 := by
  simp [extendedMean, clockAnchors, anchorMean]

private theorem speed_nonneg (D : Trial) : 0 ≤ fieldSpeed D.β D.ρ :=
  mul_nonneg (sq_nonneg _) D.timeRange.1

theorem incidentVariance_nonneg (D : Trial) : 0 ≤ incidentVariance D := by
  unfold incidentVariance oldTime
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
    (sub_nonneg.mpr hN)) (Nat.cast_nonneg _)

private theorem clock_lipschitz {f g : Level → ℝ} {L M : ℝ≥0} (a b : ℝ)
    (hf : LipschitzWith L f) (hg : LipschitzWith M g) :
    ∃ K : ℝ≥0, LipschitzWith K (fun q => a * f q + b * g q) :=
  ⟨_, ((lipschitzWith_smul (β := ℝ) a).comp hf).add ((lipschitzWith_smul (β := ℝ) b).comp hg)⟩

theorem twoProbeRow_admissible (D : Trial) (ζ : Fin 2 → Level)
    (hm : Monotone (extendedMean D)) {L : ℝ≥0} (hL : LipschitzWith L (extendedMean D)) :
    AdmissibleRow (twoProbeRow D ζ) := by
  have hs := speed_nonneg D
  have ha := incidentVariance_nonneg D
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have basic (b : ℝ) (hb : 0 ≤ b) :
      let f := fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ) + b * extendedMean D q
      f 0 = 0 ∧ Monotone f ∧ ∃ K : ℝ≥0, LipschitzWith K f := by
    refine ⟨by simp [extendedMean_zero], fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h hs)
      (mul_le_mul_of_nonneg_left (hm h) hb), clock_lipschitz _ _ hlin hL⟩
  refine ⟨⟨D.floorRange.1, lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩, D.profile.property, ?_, ?_⟩
  · intro e
    dsimp only [twoProbeRow]
    split_ifs <;> try positivity
    all_goals first | exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (Nat.cast_nonneg _)
                    | exact div_nonneg (mul_nonneg (ζ 0).2.1 ha) (Nat.cast_nonneg _)
                    | exact div_nonneg (mul_nonneg (ζ 1).2.1 ha) (Nat.cast_nonneg _)
  · intro i
    dsimp only [twoProbeRow]
    split_ifs
    all_goals first | simpa using basic 0 le_rfl
                    | exact basic _ (mul_nonneg (sub_nonneg.mpr (ζ 0).2.2) ha)
                    | exact basic _ (mul_nonneg (sub_nonneg.mpr (ζ 1).2.2) ha)

end SKUpper.Marked
