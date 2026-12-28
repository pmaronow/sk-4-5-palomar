module
public import UWindowQuantile

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

theorem levelLength_map :
    levelLength.map (Subtype.val : Level → ℝ) = volume.restrict (Icc 0 1) :=
  map_comap_subtype_coe measurableSet_Icc volume

theorem level_length_dom {ζ : Measure Level} {K : ℝ} {a b : Level}
    (hζ : ζ ≤ ENNReal.ofReal K • levelLength) (hS : ∀ᵐ z ∂ζ, z ∈ Icc a b) :
    ζ.map (Subtype.val : Level → ℝ) ≤
      ENNReal.ofReal K • volume.restrict (Icc (a:ℝ) (b:ℝ)) := by
  have h := Measure.map_mono hζ measurable_subtype_coe
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,levelLength_map] at h
  have hglobal := h.trans (smul_le_smul_left _ Measure.restrict_le_self)
  have hs : ∀ᵐ z ∂ζ.map (Subtype.val : Level → ℝ), z ∈ Icc (a:ℝ) (b:ℝ) :=
    (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr hS
  have hh := Measure.restrict_mono (Subset.rfl : Icc (a:ℝ) (b:ℝ) ⊆ Icc (a:ℝ) (b:ℝ)) hglobal
  rwa [Measure.restrict_eq_self_of_ae_mem hs,Measure.restrict_smul] at hh

theorem lower_mass_exact {ζ : Measure Level} [IsFiniteMeasure ζ] {K u v : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ ζ.real univ) :
    ζ.real (Ioc (restrictedQuantile ζ u) (restrictedQuantile ζ v)) = v-u := by
  have ho := quantile_monoOn (ζ:=ζ) (huv.trans hv) hv huv
  have h := below_interval (ζ:=ζ) _ _ ho
  rw [quantile_below hK hζ ⟨hu,huv.trans hv⟩,quantile_below hK hζ ⟨hu.trans huv,hv⟩] at h
  exact h.symm

set_option maxHeartbeats 850000 in
theorem rank_window {D : Trial} {ζ : Measure Level} [IsFiniteMeasure ζ] {K u v : ℝ}
    {a b : Level} (hab : a ≤ b)
    (hK : 0 ≤ K) (hF : ζ ≤ freeMeasure D) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ ζ.real univ)
    (ha : a ≤ restrictedQuantile ζ u) (hb : restrictedQuantile ζ v ≤ b) :
    ∃ π : ProbabilityMeasure Level, (π : Measure Level).support ⊆
      Icc (restrictedQuantile ζ u) (restrictedQuantile ζ v) ∧
      Flank.DensityPair D a b π (1/(v-u)) (K/(v-u)) := by
  let S := Ioc (restrictedQuantile ζ u) (restrictedQuantile ζ v)
  let J := Icc (restrictedQuantile ζ u) (restrictedQuantile ζ v)
  let μ := ENNReal.ofReal (1/(v-u)) • ζ.restrict S
  have hMass : ζ S = ENNReal.ofReal (v-u) := by
    rw [← lower_mass_exact hK hζ hu huv.le hv,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hP : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [Measure.smul_apply,Measure.restrict_apply_univ,hMass,smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity),one_div_mul_cancel (sub_ne_zero.mpr huv.ne'),
      ENNReal.ofReal_one]
  have hSup : ∀ᵐ z ∂μ, z ∈ J :=
    Measure.ae_smul_measure ((ae_restrict_mem (μ:=ζ) measurableSet_Ioc).mono
      (fun _ hz => Ioc_subset_Icc_self hz)) _
  have hR : μ ≤ ENNReal.ofReal (1/(v-u)) • ζ :=
    smul_le_smul_left _ Measure.restrict_le_self
  have hFree : μ ≤ ENNReal.ofReal (1/(v-u)) • freeMeasure D :=
    hR.trans (smul_le_smul_left _ hF)
  have hLen : μ ≤ ENNReal.ofReal (K/(v-u)) • levelLength := by
    refine hR.trans ?_
    have h := smul_le_smul_left (ENNReal.ofReal (1/(v-u))) hζ
    rw [smul_smul,← ENNReal.ofReal_mul (by positivity),one_div_mul_eq_div] at h
    exact h
  have hLen' := level_length_dom hLen (hSup.mono fun _ hx => Icc_subset_Icc ha hb hx)
  exact ⟨⟨μ,hP⟩,Measure.support_subset_of_isClosed isClosed_Icc hSup,
    ⟨hab,by positivity,by positivity,hFree,hLen'⟩⟩

end
end SKSharp.UpperFlank
