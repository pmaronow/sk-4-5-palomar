module
public import SKUpper.Statements.III.RestrictedRanks

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

private theorem restrictedQuantile_monoOn (η : Measure Level) :
    MonotoneOn (restrictedQuantile η) (Iic (η.real univ)) := by
  intro u hu v hv huv
  rw [mem_Iic] at hu hv
  dsimp [restrictedQuantile]
  change max 0 (min 1 (sInf {x : ℝ | x ∈ Icc 0 1 ∧ u ≤ η.real {q : Level | (q : ℝ) ≤ x}})) ≤
    max 0 (min 1 (sInf {x : ℝ | x ∈ Icc 0 1 ∧ v ≤ η.real {q : Level | (q : ℝ) ≤ x}}))
  have hset : η.real {q : Level | (q : ℝ) ≤ 1} = η.real univ := by
    congr 1
    ext q
    change ((q : ℝ) ≤ 1) ↔ True
    exact ⟨fun _ => trivial, fun _ => q.property.2⟩
  have hinf :
      sInf {x : ℝ | x ∈ Icc 0 1 ∧ u ≤ η.real {q : Level | (q : ℝ) ≤ x}} ≤
      sInf {x : ℝ | x ∈ Icc 0 1 ∧ v ≤ η.real {q : Level | (q : ℝ) ≤ x}} := by
    apply csInf_le_csInf
    · refine ⟨0, ?_⟩
      rintro x ⟨hx, _⟩
      exact hx.1
    · refine ⟨1, ?_⟩
      constructor
      · norm_num
      · rw [hset]
        exact hv
    · intro x hx
      exact ⟨hx.1, le_trans huv hx.2⟩
  exact max_le_max le_rfl (min_le_min_left 1 hinf)

private theorem restrictedQuantile_aemeasurable_window
    (η : Measure Level) (a b : ℝ) (hab : a < b)
    (hb : b ≤ η.real univ) :
    AEMeasurable (restrictedQuantile η) (volume.restrict (Ioo a b)) := by
  let clamp : ℝ → ℝ := fun w => max a (min b w)
  have hclamp : Monotone clamp := by
    intro x y hxy
    dsimp [clamp]
    exact max_le_max le_rfl (min_le_min_left b hxy)
  have hclamp_bound (w : ℝ) : clamp w ≤ η.real univ := by
    dsimp [clamp]
    exact le_trans (max_le hab.le (min_le_left _ _)) hb
  have hmono : Monotone (fun w : ℝ => restrictedQuantile η (clamp w)) := by
    intro x y hxy
    apply restrictedQuantile_monoOn η
    · rw [mem_Iic]
      exact hclamp_bound x
    · rw [mem_Iic]
      exact hclamp_bound y
    · exact hclamp hxy
  have hmeas : Measurable (fun w : ℝ => restrictedQuantile η (clamp w)) :=
    hmono.measurable
  apply hmeas.aemeasurable.congr
  change ∀ᵐ w ∂volume.restrict (Ioo a b),
    restrictedQuantile η (clamp w) = restrictedQuantile η w
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [] with w hw
  dsimp [clamp]
  simp [max_eq_right hw.1.le, min_eq_right hw.2.le]

public theorem rankSliceProbability_of_deps : RankSliceProbabilityStatement := by
  intro η hfinite hpositive a b ha hab hb
  rw [isProbabilityMeasure_iff]
  have hq := restrictedQuantile_aemeasurable_window η a b hab hb
  have hlength : 0 < b - a := sub_pos.mpr hab
  have hcoeff0 : ENNReal.ofReal (b - a) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hlength)
  have hcoeffTop : ENNReal.ofReal (b - a) ≠ ∞ := ENNReal.ofReal_ne_top
  change ((ENNReal.ofReal (b - a))⁻¹ • rankSlice η a b) univ = 1
  rw [Measure.smul_apply, rankSlice,
    Measure.map_apply_of_aemeasurable hq MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
  change (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (b - a) = 1
  exact ENNReal.inv_mul_cancel hcoeff0 hcoeffTop

end SKUpper
end
