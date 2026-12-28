module
public import URankScope

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

def retainedRank (ζ : Measure Level) (q : Level) : ℝ := ζ.real (Iic q)

theorem retainedRank_measurable {ζ : Measure Level} [IsFiniteMeasure ζ] {K : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) : Measurable (retainedRank ζ) :=
  (below_lipschitz hK hζ).continuous.measurable.comp measurable_subtype_coe

theorem retainedRank_push {ζ : Measure Level} [IsFiniteMeasure ζ] {K : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) :
    ζ.map (retainedRank ζ) = volume.restrict (Ioo 0 (ζ.real univ)) := by
  let μ := volume.restrict (Ioo 0 (ζ.real univ))
  have hRev : μ.map (restrictedQuantile ζ) = ζ := map_restrict_eq ζ _ rfl
  have hPoint : retainedRank ζ ∘ restrictedQuantile ζ =ᵐ[μ] id := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    exact quantile_below hK hζ ⟨hx.1.le,hx.2.le⟩
  calc
    _ = (μ.map (restrictedQuantile ζ)).map (retainedRank ζ) := congrArg (Measure.map (retainedRank ζ)) hRev.symm
    _ = μ.map (retainedRank ζ ∘ restrictedQuantile ζ) :=
      Measure.map_map (retainedRank_measurable hK hζ) (measurable_restrictedQuantile ζ)
    _ = μ := (Measure.map_congr hPoint).trans Measure.map_id

theorem rankMark_retainedRank {ζ : Measure Level} [IsFiniteMeasure ζ] {K : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) :
    ∀ᵐ q ∂ζ, retainedRank ζ q ∈ Ioo 0 (ζ.real univ) ∧ rankMark ζ 0 (retainedRank ζ q) = q := by
  let μ := volume.restrict (Ioo 0 (ζ.real univ))
  have hRev : μ.map (restrictedQuantile ζ) = ζ := map_restrict_eq ζ _ rfl
  have hPoint : ∀ᵐ x ∂μ, retainedRank ζ (restrictedQuantile ζ x) ∈ Ioo 0 (ζ.real univ) ∧
      rankMark ζ 0 (retainedRank ζ (restrictedQuantile ζ x)) = restrictedQuantile ζ x := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    have he : retainedRank ζ (restrictedQuantile ζ x) = x := quantile_below hK hζ ⟨hx.1.le,hx.2.le⟩
    rw [he]
    exact ⟨hx,by rw [rankMark,add_zero]⟩
  have hR := retainedRank_measurable hK hζ
  have hInv : Measurable (fun q : Level => rankMark ζ 0 (retainedRank ζ q)) :=
    (rankMark_measurable ζ 0).comp hR
  have hMeas : MeasurableSet {q : Level | retainedRank ζ q ∈ Ioo 0 (ζ.real univ) ∧
      rankMark ζ 0 (retainedRank ζ q) = q} := (hR measurableSet_Ioo).inter (measurableSet_eq_fun hInv measurable_id)
  have h : ∀ᵐ q ∂μ.map (restrictedQuantile ζ), retainedRank ζ q ∈ Ioo 0 (ζ.real univ) ∧
      rankMark ζ 0 (retainedRank ζ q) = q :=
    (ae_map_iff (measurable_restrictedQuantile ζ).aemeasurable hMeas).mpr hPoint
  exact h.filter_mono (by rw [hRev])

theorem baseRank_projection {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {ζ : Measure Level} [IsFiniteMeasure ζ] {K : ℝ} {p : T → Level} (hp : Measurable p)
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength) {U : ℝ≥0∞}
    (hDom : χ.map p ≤ U • ζ) :
    let x := retainedRank ζ ∘ p
    Measurable x ∧ χ.map x ≤ U • volume.restrict (Ioo 0 (ζ.real univ)) ∧
      ∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ) ∧ rankMark ζ 0 (x z) = p z := by
  let x := retainedRank ζ ∘ p
  have hR := retainedRank_measurable hK hζ
  refine ⟨hR.comp hp,?_,?_⟩
  · rw [← Measure.map_map hR hp]
    refine (Measure.map_mono hDom hR).trans_eq ?_
    rw [Measure.map_smul _ hR.aemeasurable,retainedRank_push hK hζ]
  · exact ae_of_ae_map hp.aemeasurable
      ((Measure.ae_smul_measure (rankMark_retainedRank hK hζ) U).filter_mono (ae_mono hDom))

end
end SKSharp.UpperFlank

namespace SKSharp.UpperFlank
noncomputable section

theorem map_restrict_rank {T : Type*} [MeasurableSpace T] {χ : Measure T} {x : T → ℝ}
    (hx : Measurable x) {S : Set ℝ} (hS : MeasurableSet S) :
    (χ.restrict (x ⁻¹' S)).map x = (χ.map x).restrict S := by
  ext A hA
  rw [Measure.map_apply hx hA,Measure.restrict_apply (hx hA),Measure.restrict_apply hA,
    Measure.map_apply hx (hA.inter hS),preimage_inter]

def selectedPairList {T : Type*} [MeasurableSpace T] (χ : Measure T) (x : T → ℝ)
    (ζ : Measure Level) (r A : ℝ) (d j : ℕ) : Measure T :=
  ((2:ℝ≥0∞)⁻¹) • χ.restrict (x ⁻¹' scheduledRanks ζ r A d j)

theorem selectedPairList_rank_dom {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {ζ : Measure Level} [IsFiniteMeasure ζ] {r A : ℝ} {d j : ℕ} {x : T → ℝ} (hx : Measurable x)
    (hEnd : 0 ≤ 2*upperRankShift r A d)
    (hχ : χ.map x ≤ (2:ℝ≥0∞) • volume.restrict (Ioo 0 (ζ.real univ))) :
    (selectedPairList χ x ζ r A d j).map x ≤ scheduledRankLaw ζ r A d j := by
  let S := scheduledRanks ζ r A d j
  have hS : MeasurableSet S := scheduledRanks_measurable r A d j
  have hIncl : S ⊆ Ioo 0 (ζ.real univ) := fun _ hz =>
    ⟨hz.1.1,hz.1.2.trans_le (sub_le_self _ hEnd)⟩
  unfold selectedPairList
  rw [Measure.map_smul _ hx.aemeasurable,map_restrict_rank hx hS]
  have h := Measure.restrict_mono (Subset.rfl : S ⊆ S) hχ
  rw [Measure.restrict_smul,Measure.restrict_restrict hS,inter_eq_left.mpr hIncl] at h
  exact (smul_le_smul_left ((2:ℝ≥0∞)⁻¹) h).trans_eq (by
    rw [smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]
    rfl)

theorem selectedPairList_le {T : Type*} [MeasurableSpace T] {χ : Measure T} (x : T → ℝ)
    (ζ : Measure Level) (r A : ℝ) (d j : ℕ) : selectedPairList χ x ζ r A d j ≤ χ := by
  unfold selectedPairList
  exact (smul_le_smul_left _ Measure.restrict_le_self).trans (by
    apply Measure.le_iff.mpr
    intro s _
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      (2:ℝ≥0∞)⁻¹ * χ s = χ s * (2:ℝ≥0∞)⁻¹ := mul_comm _ _
      _ ≤ χ s * 1 := mul_le_mul_right (by norm_num : (2:ℝ≥0∞)⁻¹ ≤ 1) (χ s)
      _ = χ s := mul_one _)

end
end SKSharp.UpperFlank
