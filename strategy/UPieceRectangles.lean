module
public import URankTranslate
public import SKPortable.W.K_rank_rectangle_mass_marginals_c98f4a5a81e1.Main
public import SKPortable.W.K_rank_rectangle_strict_order_1f5bc18dcd3e.Main
public import SKPortable.W.K_rank_rectangle_truncation_72d634b0dd2e.Main

@[expose] public section

open MeasureTheory Set
open SKUpper (Level)
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.MeanBinTailsDeps
open SKPortable (rankSlice dyadicSlice rectangleLaw sliceMass truncatedRectangleLaw)

theorem rankSlice_le {η : Measure Level} [IsFiniteMeasure η] {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ η.real univ) : rankSlice η a b ≤ η := by
  have he : rankSlice η 0 (η.real univ) = η := map_restrict_eq η _ rfl
  exact (Measure.map_mono (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)
    (measurable_restrictedQuantile η)).trans_eq he

theorem slice_bounds {a : ℝ} (ha : 0 ≤ a) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ a-2*sliceMass a j ∧ a-2*sliceMass a j ≤ a-sliceMass a j ∧
      a-sliceMass a j ≤ a := by
  have hpow : (2:ℝ) ≤ 2^j := (by norm_num : (2:ℝ) = 2^1).le.trans (pow_le_pow_right₀ (by norm_num) hj)
  have hs : 0 ≤ sliceMass a j := div_nonneg ha (by positivity)
  have hss : sliceMass a j ≤ a/2 := div_le_div_of_nonneg_left ha (by norm_num) hpow
  exact ⟨by linarith only [hss],by linarith only [hs],by linarith only [hs]⟩

theorem dyadicSlice_le {η : Measure Level} [IsFiniteMeasure η] {j : ℕ} (hj : 1 ≤ j) :
    dyadicSlice η j ≤ η :=
  rankSlice_le (slice_bounds measureReal_nonneg hj).1 (slice_bounds measureReal_nonneg hj).2.2

theorem rectangleLaw_of_zero (j : ℕ) : rectangleLaw (0 : Measure Level) j = 0 := by
  simp [rectangleLaw,dyadicSlice,sliceMass,rankSlice,measureReal_def]

theorem rectangleLaw_marginals {η : Measure Level} [IsFiniteMeasure η] {j : ℕ} (hj : 1 ≤ j) :
    (rectangleLaw η j).map Prod.snd ≤ η ∧ (rectangleLaw η j).map Prod.fst ≤ (2:ℝ≥0∞) • η := by
  by_cases hη : η = 0
  · subst η
    simp [rectangleLaw_of_zero]
  have h : 0 < η.real univ := ENNReal.toReal_pos (fun h => hη (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  obtain ⟨ha,hb,_,_⟩ := SKPortable.W.K_rank_rectangle_mass_marginals_c98f4a5a81e1.main
    η j (measure_lt_top _ _) h hj
  exact ⟨ha.trans_le (dyadicSlice_le hj),hb.trans_le (smul_le_smul_left _ (dyadicSlice_le (by omega)))⟩

theorem rectangleLaw_order {η : Measure Level} [IsFiniteMeasure η] (hη : ∀ q : Level, η {q} = 0)
    {j : ℕ} (hj : 1 ≤ j) : ∀ᵐ z ∂rectangleLaw η j, z.2 < z.1 := by
  by_cases h0 : η = 0
  · subst η
    simp [rectangleLaw_of_zero]
  have h : 0 < η.real univ := ENNReal.toReal_pos (fun hz => h0 (Measure.measure_univ_eq_zero.mp hz)) (measure_ne_top _ _)
  exact (SKPortable.W.K_rank_rectangle_strict_order_1f5bc18dcd3e.main
    η j (measure_lt_top _ _) h hη hj).1

def rectangleRemainder (η : Measure Level) (J : ℕ) : Measure Level :=
  rankSlice η (η.real univ - sliceMass (η.real univ) J) (η.real univ)

theorem rectangleRemainder_mass (η : Measure Level) [IsFiniteMeasure η] (J : ℕ) :
    (rectangleRemainder η J).real univ = η.real univ/(2:ℝ)^J := by
  let b := η.real univ
  have hb : 0 ≤ b := measureReal_nonneg
  have ha : 0 ≤ b-sliceMass b J := sub_nonneg.mpr (div_le_self hb (one_le_pow₀ (by norm_num)))
  have hab : b-sliceMass b J ≤ b := sub_le_self _ (by unfold sliceMass; positivity)
  have hQ : Measurable (SKPortable.restrictedQuantile η) := measurable_restrictedQuantile η
  unfold rectangleRemainder rankSlice
  rw [map_measureReal_apply hQ MeasurableSet.univ,preimage_univ,measureReal_restrict_apply_univ,
    measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  unfold sliceMass
  ring

theorem rectangleRemainder_add (η : Measure Level) [IsFiniteMeasure η] (J : ℕ) :
    (truncatedRectangleLaw η J).map Prod.snd + rectangleRemainder η J = η ∧
    (truncatedRectangleLaw η J).map Prod.fst ≤ (2:ℝ≥0∞) • η :=
  ⟨(SKPortable.W.K_rank_rectangle_truncation_72d634b0dd2e.main η J (measure_lt_top _ _)).1,
    (SKPortable.W.K_rank_rectangle_truncation_72d634b0dd2e.main η J (measure_lt_top _ _)).2.1⟩

end
end SKSharp.UpperFlank
