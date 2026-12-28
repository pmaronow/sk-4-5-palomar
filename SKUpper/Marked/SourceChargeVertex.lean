module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SKUpper.Marked

theorem freeMeasure_root_atom_real (D : Trial) :
    (freeMeasure D).real {(0 : Level)} = cdf D (0 : Level) - D.s := by
  have hset : {q : Level | (q : ℝ) ≤ 0} = {0} := by
    ext q
    exact ⟨fun h => Subtype.ext (le_antisymm h q.property.1),fun h => by
      rw [mem_singleton_iff.mp h]
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hc := QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s 0
    hs D.profile.property (left_mem_Icc.mpr (by norm_num))
  change (freeMeasure D).real {q : Level | (q : ℝ) ≤ 0} = cdf D (0 : Level) - D.s at hc
  rwa [hset] at hc

theorem freeMeasure_top_atom_real (D : Trial) :
    (freeMeasure D).real {(1 : Level)} = (D.profile.val : Measure Level).real {(1 : Level)} := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have heq := congrArg (fun M : Measure Level => M {(1 : Level)})
    (QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property)
  have hz : QuantitativePaper.zeroOverlap ∉ ({(1 : Level)} : Set Level) := by
    intro h
    have hval := congrArg Subtype.val (mem_singleton_iff.mp h)
    norm_num [QuantitativePaper.zeroOverlap] at hval
  have hd : (Measure.dirac QuantitativePaper.zeroOverlap) {(1 : Level)} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator_of_notMem hz]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hd, mul_zero, zero_add] at heq
  exact congrArg ENNReal.toReal heq

theorem profile_mass_left_top (D : Trial) :
    (D.profile.val : Measure Level).real (Iio 1) + (freeMeasure D).real {1} = 1 := by
  have hset : Ici (1 : Level) = {1} := by
    ext q
    exact ⟨fun h => Subtype.ext (le_antisymm q.property.2 h),
      fun h => by rw [mem_singleton_iff.mp h]; exact le_rfl⟩
  have hm := measureReal_add_measureReal_compl (μ := (D.profile.val : Measure Level))
    (s := Iio (1 : Level)) measurableSet_Iio
  simpa only [compl_Iio,hset,probReal_univ,← freeMeasure_top_atom_real D] using hm

theorem sourceVertex_charge_identities (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) :
    let q := T.level i
    let j := outgoingCount T i
    let atom := (freeMeasure D).real {q}
    vertexCharge D T i = (j : ℝ) * cdf D q - (cdf D q - atom) ∧
    (q = 0 → cdf D q - atom = D.s) ∧
    (q = 1 → vertexCharge D T i = (j : ℝ) - (D.profile.val : Measure Level).real (Iio q)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold vertexCharge
    ring
  · intro h
    rw [h,freeMeasure_root_atom_real]
    ring
  · intro h
    unfold vertexCharge
    rw [h]
    have hc : cdf D (1 : Level) = 1 := Paper.parisiCDF_eq_one_of_one_le _ (by norm_num)
    rw [hc,mul_one]
    linarith [profile_mass_left_top D]

theorem sourceVertex_atomless_endpoints (D : Trial) (q : Level)
    (ha : freeMeasure D {q} = 0) :
    (freeMeasure D).real {q} = 0 ∧ (q = 0 → cdf D q = D.s) ∧
      (q = 1 → (D.profile.val : Measure Level).real (Iio q) = 1) := by
  have hreal : (freeMeasure D).real {q} = 0 := by simp [measureReal_def,ha]
  refine ⟨hreal,?_,?_⟩
  · intro h
    rw [h,freeMeasure_root_atom_real] at hreal
    rw [h]
    linarith
  · intro h
    rw [h] at hreal ⊢
    linarith [profile_mass_left_top D]

end SKUpper.Marked
