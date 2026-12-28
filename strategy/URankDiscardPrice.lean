module
public import URankScope
public import UClippedPhysical

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem scheduled_rank_discard_price {T : Type*} [MeasurableSpace T]
    {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ] {χ : Measure T} [IsFiniteMeasure χ]
    {x : T → ℝ} {f : T → ℝ} {r A v top C Δ : ℝ} {d j : ℕ} (F : CDFControls D top C Δ)
    (hx : Measurable x) (hχ : χ.map x ≤ volume.restrict (Ioo 0 (ζ.real univ)))
    (hf : AEStronglyMeasurable f χ)
    (hfClip : ∀ᵐ z ∂χ, |f z| ≤ (rankWidth r A)^2)
    (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v) (hΔ : Δ ≤ v)
    (hζ : ∀ᵐ q ∂ζ, q ∈ closedBand D top A v)
    (hEnd : 2*upperRankShift r A d ≤ v/upperGrowth A j) :
    (∫ z in x ⁻¹' (scheduledRanks ζ r A d j)ᶜ, |f z| ∂χ) ≤
      (1+6*C)*v*r^2*A^(-(6249/125:ℝ))/((j:ℝ)+1)^6 := by
  let R := (scheduledRanks ζ r A d j)ᶜ
  let E := x ⁻¹' R
  let μ := volume.restrict (Ioo 0 (ζ.real univ))
  let H := rankWidth r A
  have hR : MeasurableSet R := (scheduledRanks_measurable r A d j).compl
  have hE : MeasurableSet E := hx hR
  have hM : μ R ≠ ⊤ := by
    unfold μ
    rw [Measure.restrict_apply hR]
    exact ne_of_lt ((measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  have hMass : χ.real E ≤ μ.real R := by
    rw [← map_measureReal_apply hx hR]
    exact ENNReal.toReal_mono hM (hχ R)
  have hM' := (hMass.trans (scheduled_rank_discard F hr hA hv hΔ hζ hEnd))
  have hfI : Integrable f χ := Integrable.of_bound hf (H^2) (by simpa only [Real.norm_eq_abs] using hfClip)
  have hfClip' := hfClip.filter_mono (ae_mono (Measure.restrict_le_self : χ.restrict E ≤ χ))
  change (∫ z in E, |f z| ∂χ) ≤ _
  calc
    _ ≤ ∫ _z in E, H^2 ∂χ := integral_mono_ae (hfI.abs.mono_measure Measure.restrict_le_self)
      (integrable_const _) hfClip'
    _ = (H^2)*χ.real E := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ H^2*((1+6*C)*(v/upperGrowth A j)) := mul_le_mul_of_nonneg_left hM' (sq_nonneg H)
    _ = _ := by
      have hA₀ := zero_lt_one.trans_le hA
      have he : A^(-(6249/125:ℝ))*A^(50:ℝ) = A^(1/125:ℝ) := by rw [← Real.rpow_add hA₀]; norm_num
      unfold H rankWidth upperGrowth
      rw [mul_pow,← Real.rpow_mul_natCast hA₀.le,← Real.rpow_natCast A 50]
      field_simp
      norm_num at he ⊢
      rw [← he]
      ring

end
end SKSharp.UpperFlank
