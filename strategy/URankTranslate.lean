module
public import UWindowQuantile
public import RankShift

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

def rankMark (ζ : Measure Level) (u x : ℝ) : Level := restrictedQuantile ζ (x+u)

theorem rankMark_measurable (ζ : Measure Level) [IsFiniteMeasure ζ] (u : ℝ) :
    Measurable (rankMark ζ u) :=
  (measurable_restrictedQuantile ζ).comp (measurable_id.add_const _)

theorem rankMark_mono {ζ : Measure Level} [IsFiniteMeasure ζ] (u : ℝ) :
    MonotoneOn (rankMark ζ u) (Iic (ζ.real univ-u)) := by
  intro x hx y hy hxy
  exact quantile_monoOn (le_sub_iff_add_le.mp hx) (le_sub_iff_add_le.mp hy)
    (add_le_add_left hxy _)

theorem rankMark_marginal {ζ : Measure Level} [IsFiniteMeasure ζ]
    {χ : Measure ℝ} (hχ : χ ≤ volume) {u : ℝ}
    (hs : ∀ᵐ x ∂χ, x+u ∈ Ioo 0 (ζ.real univ)) :
    χ.map (rankMark ζ u) ≤ ζ := by
  let π := χ.map (fun x => x+u)
  have hm : Measurable (fun x : ℝ => x+u) := measurable_id.add_const u
  have hV : π ≤ volume := (Measure.map_mono hχ hm).trans_eq (map_add_right_eq_self volume u)
  have hS : ∀ᵐ v ∂π, v ∈ Ioo 0 (ζ.real univ) :=
    (ae_map_iff hm.aemeasurable measurableSet_Ioo).mpr hs
  have hR : π ≤ volume.restrict (Ioo 0 (ζ.real univ)) :=
    (Measure.restrict_eq_self_of_ae_mem hS).ge.trans (Measure.restrict_mono le_rfl hV)
  unfold rankMark
  rw [show (fun x => restrictedQuantile ζ (x+u)) = restrictedQuantile ζ ∘ (fun x => x+u) from rfl,
    ← Measure.map_map (measurable_restrictedQuantile ζ) hm]
  exact (Measure.map_mono hR (measurable_restrictedQuantile ζ)).trans_eq
    (map_restrict_eq ζ _ rfl)

theorem rankMark_ae {ζ : Measure Level} [IsFiniteMeasure ζ] {χ : Measure ℝ}
    (hχ : χ ≤ volume) {u : ℝ} (hs : ∀ᵐ x ∂χ, x+u ∈ Ioo 0 (ζ.real univ))
    {A : Set Level} (hA : ∀ᵐ q ∂ζ, q ∈ A) : ∀ᵐ x ∂χ, rankMark ζ u x ∈ A :=
  ae_of_ae_map (rankMark_measurable ζ u).aemeasurable (hA.filter_mono (ae_mono (rankMark_marginal hχ hs)))

theorem rankMark_list_marginal {T : Type*} [MeasurableSpace T]
    {ζ : Measure Level} [IsFiniteMeasure ζ] {χ : Measure T} {x : T → ℝ} (hx : Measurable x)
    (hχ : χ.map x ≤ volume) {u : ℝ} (hs : ∀ᵐ z ∂χ, x z+u ∈ Ioo 0 (ζ.real univ)) :
    χ.map (rankMark ζ u ∘ x) ≤ ζ := by
  have hm : Measurable (fun w : ℝ => w+u) := measurable_id.add_const u
  have hs' : ∀ᵐ w ∂χ.map x, w+u ∈ Ioo 0 (ζ.real univ) :=
    (ae_map_iff hx.aemeasurable (hm measurableSet_Ioo)).mpr hs
  rw [← Measure.map_map (rankMark_measurable ζ u) hx]
  exact rankMark_marginal hχ hs'

theorem rankMark_list_ae {T : Type*} [MeasurableSpace T] {ζ : Measure Level} [IsFiniteMeasure ζ]
    {χ : Measure T} {x : T → ℝ} (hx : Measurable x) (hχ : χ.map x ≤ volume) {u : ℝ}
    (hs : ∀ᵐ z ∂χ, x z+u ∈ Ioo 0 (ζ.real univ))
    {A : Set Level} (hA : ∀ᵐ q ∂ζ, q ∈ A) : ∀ᵐ w ∂χ, rankMark ζ u (x w) ∈ A :=
  ae_of_ae_map ((rankMark_measurable ζ u).comp hx).aemeasurable
    (hA.filter_mono (ae_mono (rankMark_list_marginal hx hχ hs)))

theorem rankMark_gap {ζ : Measure Level} [IsFiniteMeasure ζ] {K x u v : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (h₀ : 0 ≤ x+u) (huv : u ≤ v) (h₁ : x+v ≤ ζ.real univ) :
    v-u ≤ K*((rankMark ζ v x:ℝ)-(rankMark ζ u x:ℝ)) := by
  have h := quantile_gap hK hζ h₀ (add_le_add_right huv x) h₁
  have he : x+v-(x+u) = v-u := by ring
  rwa [he] at h

end
end SKSharp.UpperFlank
