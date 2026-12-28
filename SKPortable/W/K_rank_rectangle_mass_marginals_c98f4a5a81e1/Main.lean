module
public import SKPortable.RankSlices

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKPortable

private theorem restrictedQuantile_monotoneOn (η : Measure RankLevel) :
    MonotoneOn (restrictedQuantile η) (Ioo 0 (η.real univ)) := by
  intro u hu v hv huv
  unfold restrictedQuantile
  apply monotone_projIcc (by norm_num : (0 : ℝ) ≤ 1)
  have htop : {q : RankLevel | (q : ℝ) ≤ (1 : ℝ)} = univ := by
    ext q
    simp [q.2.2]
  have hnon : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
      v ≤ η.real {q : RankLevel | (q : ℝ) ≤ x}}.Nonempty := by
    refine ⟨1, ?_⟩
    constructor
    · norm_num
    · rw [htop]
      exact le_of_lt hv.2
  have hbelow : BddBelow {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
      u ≤ η.real {q : RankLevel | (q : ℝ) ≤ x}} :=
    ⟨0, fun x hx => hx.1.1⟩
  exact csInf_le_csInf hbelow hnon fun x hx => ⟨hx.1, le_trans huv hx.2⟩

private theorem restrictedQuantile_aemeasurable (η : Measure RankLevel)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ η.real univ) :
    AEMeasurable (restrictedQuantile η) (volume.restrict (Ioo a b)) := by
  apply aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
  intro u hu v hv huv
  apply restrictedQuantile_monotoneOn η
  · exact ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
  · exact ⟨lt_of_le_of_lt ha hv.1, lt_of_lt_of_le hv.2 hb⟩
  · exact huv

private theorem rankSlice_mass (η : Measure RankLevel) (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ η.real univ) :
    (rankSlice η a b) univ = ENNReal.ofReal (b - a) := by
  simp only [rankSlice]
  rw [Measure.map_apply_of_aemeasurable
    (restrictedQuantile_aemeasurable η a b ha hb) MeasurableSet.univ]
  simp [Real.volume_Ioo]

private theorem dyadicSlice_mass (η : Measure RankLevel) (j : ℕ) (hj : 1 ≤ j) :
    (dyadicSlice η j) univ = ENNReal.ofReal (sliceMass (η.real univ) j) := by
  let b : ℝ := η.real univ
  have hb0 : 0 ≤ b := by exact ENNReal.toReal_nonneg
  have hp : (2 : ℝ) ≤ 2 ^ j := by
    calc
      2 = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hden : 0 < (2 : ℝ) ^ j := by positivity
  have hratio : (2 : ℝ) / (2 : ℝ) ^ j ≤ 1 := (div_le_one hden).2 hp
  have hlo : 0 ≤ b - 2 * sliceMass b j := by
    unfold sliceMass
    have heq : 2 * (b / (2 : ℝ) ^ j) = b * (2 / (2 : ℝ) ^ j) := by
      field_simp
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hratio hb0]
  have hmasspos : 0 ≤ sliceMass b j := by
    unfold sliceMass
    exact div_nonneg hb0 (by positivity)
  have hhi : b - sliceMass b j ≤ η.real univ := by
    have : b - sliceMass b j ≤ b := sub_le_self _ hmasspos
    simpa [b] using this
  unfold dyadicSlice
  rw [rankSlice_mass η (b - 2 * sliceMass b j) (b - sliceMass b j) hlo hhi]
  congr 1
  ring

private theorem sliceMass_succ_half (b : ℝ) (j : ℕ) :
    sliceMass b j = 2 * sliceMass b (j + 1) := by
  unfold sliceMass
  rw [pow_succ]
  field_simp

private theorem sliceMass_pos (b : ℝ) (hb : 0 < b) (j : ℕ) :
    0 < sliceMass b j := by
  unfold sliceMass
  exact div_pos hb (by positivity)

public theorem W.K_rank_rectangle_mass_marginals_c98f4a5a81e1.main :
    RectangleMassMarginalsStatement := by
  intro η j hη hmass hj
  dsimp only [RectangleMassMarginalsStatement]
  let b : ℝ := η.real univ
  let α : ℝ≥0∞ := ENNReal.ofReal (sliceMass b j)
  let β : ℝ≥0∞ := ENNReal.ofReal (sliceMass b (j + 1))
  have hb : 0 < b := by simpa [b] using hmass
  have hslice : sliceMass b j = 2 * sliceMass b (j + 1) :=
    sliceMass_succ_half b j
  have hαpos : 0 < α := by
    change 0 < ENNReal.ofReal (sliceMass b j)
    rw [ENNReal.ofReal_pos]
    exact sliceMass_pos b hb j
  have hβpos : 0 < β := by
    change 0 < ENNReal.ofReal (sliceMass b (j + 1))
    rw [ENNReal.ofReal_pos]
    exact sliceMass_pos b hb (j + 1)
  have hαne : α ≠ 0 := hαpos.ne'
  have hβne : β ≠ 0 := hβpos.ne'
  have hαtop : α ≠ ⊤ := by simp [α]
  have hβtop : β ≠ ⊤ := by simp [β]
  have hαβ : α = 2 * β := by
    change ENNReal.ofReal (sliceMass b j) =
      2 * ENNReal.ofReal (sliceMass b (j + 1))
    rw [hslice, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcoeff : β⁻¹ * α = 2 := by
    rw [hαβ]
    calc
      β⁻¹ * (2 * β) = 2 * (β⁻¹ * β) := by ac_rfl
      _ = 2 := by rw [ENNReal.inv_mul_cancel hβne hβtop]; simp
  have hprev :
      (dyadicSlice η (j + 1)) univ = β := by
    simpa [b, β] using dyadicSlice_mass η (j + 1) (by omega)
  have hcurr : (dyadicSlice η j) univ = α := by
    simpa [b, α] using dyadicSlice_mass η j hj
  have hprev_top : (dyadicSlice η (j + 1)) univ < ⊤ := by
    rw [hprev]
    exact ENNReal.ofReal_lt_top
  have hcurr_top : (dyadicSlice η j) univ < ⊤ := by
    rw [hcurr]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure (dyadicSlice η (j + 1)) := ⟨hprev_top⟩
  letI : IsFiniteMeasure (dyadicSlice η j) := ⟨hcurr_top⟩
  have hprod :
      (dyadicSlice η (j + 1)).prod (dyadicSlice η j) univ = β * α := by
    rw [← univ_prod_univ, Measure.prod_prod, hprev, hcurr]
  have hμmass : (rectangleLaw η j) univ = α := by
    unfold rectangleLaw
    rw [Measure.smul_apply, smul_eq_mul, hprod]
    calc
      β⁻¹ * (β * α) = (β⁻¹ * β) * α := by ac_rfl
      _ = α := by rw [ENNReal.inv_mul_cancel hβne hβtop]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rectangleLaw
    rw [Measure.map_smul _ (measurable_snd.aemeasurable), Measure.map_snd_prod,
      hprev, smul_smul]
    rw [ENNReal.inv_mul_cancel hβne hβtop, one_smul]
  · unfold rectangleLaw
    rw [Measure.map_smul _ (measurable_fst.aemeasurable), Measure.map_fst_prod,
      hcurr, smul_smul, hcoeff]
  · simpa [b, α] using hμmass
  · rw [isProbabilityMeasure_iff]
    unfold normalizedRectangleLaw
    rw [Measure.smul_apply, smul_eq_mul, hμmass]
    rw [ENNReal.inv_mul_cancel hαne hαtop]

end SKPortable
