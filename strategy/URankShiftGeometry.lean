module
public import URankTranslate
public import UCoarseBand

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

theorem scalar_rank_mass {ζ : Measure Level} [IsFiniteMeasure ζ] {K u w : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    {φ : Level → ℝ} (hφ : StrictMono φ) (hm : Measurable φ)
    (hu : 0 ≤ u) (huw : u ≤ w) (hw : w ≤ ζ.real univ) :
    (ζ.map φ).real (Ioc (φ (restrictedQuantile ζ u)) (φ (restrictedQuantile ζ w))) = w-u := by
  rw [map_measureReal_apply hm measurableSet_Ioc]
  have h : φ ⁻¹' Ioc (φ (restrictedQuantile ζ u)) (φ (restrictedQuantile ζ w)) =
      Ioc (restrictedQuantile ζ u) (restrictedQuantile ζ w) := by
    ext z
    exact ⟨fun hz => ⟨hφ.lt_iff_lt.mp hz.1,hφ.le_iff_le.mp hz.2⟩,
      fun hz => ⟨hφ hz.1,hφ.monotone hz.2⟩⟩
  rw [h]
  exact lower_mass_exact hK hζ hu huw hw

set_option maxHeartbeats 900000 in
theorem rank_shift_geometry {ν ζ : Measure Level} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]
    {φ : Level → ℝ} (hφ : StrictMono φ) (hm : Measurable φ)
    (hLip : ∀ p q : Level, p ≤ q → φ q-φ p ≤ 4*((q:ℝ)-(p:ℝ)))
    {K G H x s l h P : ℝ} (hK : 0 ≤ K) (hG : 0 < G)
    (hζ : ζ ≤ ENNReal.ofReal K • levelLength) (hν : ζ ≤ ν)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hl : s ≤ l/2) (hh : 2*h ≤ l)
    (hEnd : x+2*l ≤ ζ.real univ)
    (hCost : G*(h+H) ≤ l)
    (hCoarse : ∀ a b : ℝ, φ (rankMark ζ l x) ∈ Icc a b →
      (ν.map φ).real (Icc a b) ≤ G*(b-a+H))
    (hGood : (rankMark ζ (2*l) x:ℝ)-(rankMark ζ 0 x:ℝ) ≤ 2*P*l) :
    let q := rankMark ζ s x
    let p := rankMark ζ l x
    let p' := rankMark ζ (2*l) x
    h ≤ K*((p:ℝ)-(q:ℝ)) ∧
    h ≤ φ p'-φ p ∧
    (p':ℝ)-(q:ℝ) ≤ 2*P*l ∧
    φ p'-φ q ≤ 8*P*l := by
  let q := rankMark ζ s x
  let p := rankMark ζ l x
  let p' := rankMark ζ (2*l) x
  have hL₀ : 0 ≤ l := by linarith only [hs,hl]
  have hl' : l ≤ 2*l := by linarith only [hL₀]
  have hsl : s ≤ l := by linarith only [hL₀,hl]
  have hxs : 0 ≤ x+s := add_nonneg hx hs
  have hxl : x+l ≤ ζ.real univ := (add_le_add_right hl' _).trans hEnd
  have hxsl : x+s ≤ x+l := add_le_add_right hsl _
  have hq₀ : rankMark ζ 0 x ≤ q := quantile_monoOn
    ((add_le_add_right hs x).trans (hxsl.trans hxl)) (hxsl.trans hxl) (add_le_add_right hs _)
  have hpp : p ≤ p' := quantile_monoOn hxl hEnd (add_le_add_right hl' _)
  have hqp : q ≤ p := quantile_monoOn (hxsl.trans hxl) hxl hxsl
  have hEnd' : x+l ≤ x+2*l := add_le_add_right hl' _
  have hFine := rankMark_gap (K:=K) hK hζ hxs hsl hxl
  have hM := scalar_rank_mass hK hζ hφ hm (add_nonneg hx hL₀) hEnd' hEnd
  change (ζ.map φ).real (Ioc (φ p) (φ p')) = x+2*l-(x+l) at hM
  have hMass : l ≤ (ν.map φ).real (Icc (φ p) (φ p')) := by
    calc
      _ = (ζ.map φ).real (Ioc (φ p) (φ p')) := by rw [hM]; ring
      _ ≤ (ζ.map φ).real (Icc (φ p) (φ p')) := measureReal_mono Ioc_subset_Icc_self
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (Measure.map_mono hν hm _)
  have hB := hCoarse (φ p) (φ p') ⟨le_rfl,hφ.monotone hpp⟩
  have hδ := le_of_mul_le_mul_left (hCost.trans (hMass.trans hB)) hG
  have hSpan : (p':ℝ)-(q:ℝ) ≤ 2*P*l :=
    (sub_le_sub_left (show (rankMark ζ 0 x:ℝ) ≤ q from hq₀) _).trans hGood
  exact ⟨by linarith only [hh,hl,hFine],by linarith only [hδ],hSpan,
    (hLip q p' (hqp.trans hpp)).trans (by linarith only [hSpan])⟩

end
end SKSharp.UpperFlank
