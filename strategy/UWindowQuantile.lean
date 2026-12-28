module
public import SKUpper.W.K_5_4b_a37b45872c3e.Main
public import EnergyChain

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

variable {ζ : Measure Level} [IsFiniteMeasure ζ]

theorem levelLength_interval (x y : ℝ) :
    levelLength {z : Level | (z:ℝ) ∈ Ioc x y} ≤ ENNReal.ofReal (y-x) := by
  let h := MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))
  unfold levelLength
  rw [h.comap_apply,← Real.volume_Ioc]
  exact measure_mono (image_subset_iff.mpr (fun _ hz => hz))

theorem below_interval (x y : ℝ) (hxy : x ≤ y) :
    below ζ y - below ζ x = ζ.real {z : Level | (z:ℝ) ∈ Ioc x y} := by
  let X := {z : Level | (z:ℝ) ≤ x}
  let Y := {z : Level | (z:ℝ) ≤ y}
  have hyx : X ⊆ Y := fun _ hz => hz.trans hxy
  have hset : Y\X = {z : Level | (z:ℝ) ∈ Ioc x y} := by
    ext z
    exact ⟨fun hz => ⟨lt_of_not_ge hz.2,hz.1⟩,fun hz => ⟨hz.2,not_le.mpr hz.1⟩⟩
  rw [← hset,measureReal_sdiff hyx (measurableSet_levelLe x)]
  rfl

theorem below_lipschitz {K : ℝ} (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) :
    LipschitzWith ⟨K,hK⟩ (below ζ) := by
  have hBound {x y : ℝ} (hxy : x ≤ y) : below ζ y-below ζ x ≤ K*(y-x) := by
    rw [below_interval x y hxy]
    have h := hζ {z : Level | (z:ℝ) ∈ Ioc x y}
    rw [Measure.smul_apply,smul_eq_mul] at h
    have hp := (mul_le_mul_right (levelLength_interval x y) (ENNReal.ofReal K))
    rw [← ENNReal.ofReal_mul hK] at hp
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans hp)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hK (sub_nonneg.mpr hxy)))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with hxy|hyx
  · rw [dist_comm x y,dist_comm (below ζ x) (below ζ y),
      Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (below_mono ζ hxy))]
    exact hBound hxy
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (below_mono ζ hyx))]
    exact hBound hyx

omit [IsFiniteMeasure ζ] in
theorem below_zero {K : ℝ} (hζ : ζ ≤ ENNReal.ofReal K • levelLength) :
    below ζ 0 = 0 := by
  have hb : {z : Level | (z:ℝ) ≤ 0} = {(0:Level)} := by
    ext z
    exact ⟨fun hz => Subtype.ext (le_antisymm hz z.prop.1),fun hz => by rw [mem_singleton_iff.mp hz]; change (0:ℝ) ≤ 0; exact le_rfl⟩
  let h := MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))
  have h0 : levelLength {(0:Level)} = 0 := by
    unfold levelLength
    rw [h.comap_apply,image_singleton,measure_singleton]
  have hν := hζ {(0:Level)}
  rw [Measure.smul_apply,h0,smul_zero] at hν
  rw [below,hb,measureReal_def,nonpos_iff_eq_zero.mp hν,ENNReal.toReal_zero]

theorem quantile_below {K u : ℝ} (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hu : u ∈ Icc 0 (ζ.real univ)) :
    below ζ (restrictedQuantile ζ u) = u := by
  have hc := (below_lipschitz hK hζ).continuous
  have hu' : u ∈ Icc (below ζ 0) (below ζ 1) := by rwa [below_zero hζ,below_one ζ]
  obtain ⟨x,hx,hxu⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hu'
  have hq := (restrictedQuantile ζ u).prop
  have hq' := restrictedQuantile_le_iff ζ hu.2 hq
  refine le_antisymm ?_ (hq'.mp le_rfl)
  exact (below_mono ζ ((restrictedQuantile_le_iff ζ hu.2 hx).mpr hxu.ge)).trans_eq hxu

theorem quantile_monoOn :
    MonotoneOn (restrictedQuantile ζ) (Iic (ζ.real univ)) := by
  intro u hu v hv huv
  have hq := (restrictedQuantile ζ v).prop
  exact (restrictedQuantile_le_iff ζ hu hq).mpr
    (huv.trans ((restrictedQuantile_le_iff ζ hv hq).mp le_rfl))

theorem quantile_gap {K u v : ℝ} (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ ζ.real univ) :
    v-u ≤ K*((restrictedQuantile ζ v:ℝ)-(restrictedQuantile ζ u:ℝ)) := by
  have hq := (show (restrictedQuantile ζ u:ℝ) ≤ restrictedQuantile ζ v from
    quantile_monoOn (huv.trans hv) hv huv)
  have h := (below_lipschitz hK hζ).dist_le_mul (restrictedQuantile ζ v:ℝ) (restrictedQuantile ζ u:ℝ)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hq),
    quantile_below hK hζ ⟨hu,huv.trans hv⟩,quantile_below hK hζ ⟨hu.trans huv,hv⟩,
    abs_of_nonneg (sub_nonneg.mpr huv)] at h
  exact h

theorem quantile_in_cell {K u : ℝ} {a b : Level} (hK : 0 ≤ K)
    (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hCell : ∀ᵐ z ∂ζ, z ∈ Icc a b) (hu : u ∈ Ioc 0 (ζ.real univ)) :
    restrictedQuantile ζ u ∈ Icc a b := by
  have hB : below ζ b = ζ.real univ := by
    have h : {z : Level | (z:ℝ) ≤ b} =ᵐ[ζ] (univ : Set Level) :=
      hCell.mono (fun z hz => propext ⟨fun _ => mem_univ z,fun _ => hz.2⟩)
    exact congrArg ENNReal.toReal (measure_congr h)
  refine ⟨?_,(restrictedQuantile_le_iff ζ hu.2 b.prop).mpr (hB.symm ▸ hu.2)⟩
  by_contra! hq
  have hZero : ζ {z : Level | (z:ℝ) ≤ restrictedQuantile ζ u} = 0 := by
    have h : ∀ᵐ (z : Level) ∂ζ, ¬ (z:ℝ) ≤ restrictedQuantile ζ u :=
      hCell.mono fun _ hz => not_le.mpr (hq.trans_le hz.1)
    simpa only [not_not] using ae_iff.mp h
  have h := quantile_below hK hζ ⟨hu.1.le,hu.2⟩
  rw [below,measureReal_def,hZero,ENNReal.toReal_zero] at h
  exact hu.1.ne h

end
end SKSharp.UpperFlank
