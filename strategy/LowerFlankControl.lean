module
public import LowerFlanks
public import LowerWindowScore
public import LowerTailMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

structure FlankControl (D : Trial) (v h α : ℝ) (ε : ℝ≥0∞) : Prop where
  window : ∀ d : ℝ, h ≤ d → d+h ≤ v-h →
    ∃ π : ProbabilityMeasure Level,
      (∀ q ∈ (π : Measure Level).support, (q:ℝ) ∈ Icc d (d+h)) ∧
      (∫ q, expectedSelfOverlap D q ∂(π : Measure Level)) ∈ Icc (d-h) (d+2*h) ∧
      ∀ q : Level, (law D) {ω | α < |physicalProjection D q (windowScore D (π : Measure Level)) ω|} ≤ ε

theorem later_selfOverlap_tail {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v h α : ℝ} {ε : ℝ≥0∞}
    (F : FlankControl D v h α ε) (hh : 0 ≤ h) (q : Level) (hq : (q:ℝ) ≤ v-3*h) :
    (law D) {ω | (q:ℝ)+3*h+α < ‖x D q ω‖^2} ≤ ε := by
  obtain ⟨π,hπ,hm,hε⟩ := F.window ((q:ℝ)+h) (le_add_of_nonneg_left q.property.1)
    (by linarith only [hq])
  have hs (t : Level) (ht : t ∈ (π : Measure Level).support) : q ≤ t := by
    change (q:ℝ) ≤ t
    linarith only [(hπ t ht).1,hh]
  let P := law D
  let V := physicalProjection D q (windowScore D (π : Measure Level))
  have hm' : (∫ t, expectedSelfOverlap D t ∂(π : Measure Level)) ≤ (q:ℝ)+3*h := by
    linarith only [hm.2]
  have hsub : {ω : Point D | (q:ℝ)+3*h+α < ‖x D q ω‖^2} ≤ᵐ[P]
      {ω : Point D | α < |V ω|} := by
    filter_upwards [laterWindow_upper D hN hβ hρ π q hs] with ω hω
    intro hw
    change (q:ℝ)+3*h+α < ‖x D q ω‖^2 at hw
    rw [selfOverlap_eq_normSq D q ω] at hω
    have hle := le_abs_self (V ω)
    linarith only [hw,hω,hm',hle]
  exact (measure_mono_ae hsub).trans (hε q)

theorem earlier_selfOverlap_tail {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v h α : ℝ} {ε : ℝ≥0∞}
    (F : FlankControl D v h α ε) (hh : 0 ≤ h) (q : Level) (hq : 3*h ≤ min (q:ℝ) v) :
    (law D) {ω | ‖x D q ω‖^2 < min (q:ℝ) v-3*h-α} ≤ ε := by
  let u := min (q:ℝ) v
  obtain ⟨π,hπ,hm,hε⟩ := F.window (u-2*h) (by linarith only [hq])
    (by linarith only [min_le_right (q:ℝ) v])
  have hs (t : Level) (ht : t ∈ (π : Measure Level).support) : t ≤ q := by
    change (t:ℝ) ≤ q
    linarith only [(hπ t ht).2,min_le_left (q:ℝ) v,hh]
  let P := law D
  let V := physicalProjection D q (windowScore D (π : Measure Level))
  have hm' : u-3*h ≤ ∫ t, expectedSelfOverlap D t ∂(π : Measure Level) := by
    linarith only [hm.1]
  have hsub : {ω : Point D | ‖x D q ω‖^2 < u-3*h-α} ≤ᵐ[P]
      {ω : Point D | α < |V ω|} := by
    filter_upwards [earlierWindow_lower D hN hβ hρ π q hs] with ω hω
    intro hw
    change ‖x D q ω‖^2 < u-3*h-α at hw
    rw [selfOverlap_eq_normSq D q ω] at hω
    have hle := neg_le_abs (V ω)
    linarith only [hw,hω,hm',hle]
  exact (measure_mono_ae hsub).trans (hε q)

theorem expectedSelf_centered_flanks {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v h α C : ℝ} {ε : ℝ≥0∞}
    (F : FlankControl D v h α ε) (hh : 0 < h) (hC : 0 ≤ C)
    (hTop : ∀ q : Level, expectedSelfOverlap D q ≤ v+C*h) (q : Level) :
    |expectedSelfOverlap D q-min (q:ℝ) v| ≤ (C+3)*h := by
  let u := min (q:ℝ) v
  have h₀ : 0 ≤ expectedSelfOverlap D q :=
    (QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q).1
  have hLo : u-3*h ≤ expectedSelfOverlap D q := by
    by_cases hq : 3*h ≤ u
    · obtain ⟨π,hπ,hm,_⟩ := F.window (u-2*h) (by linarith only [hq])
        (by linarith only [min_le_right (q:ℝ) v])
      have hb := (expectedSelf_window_order D hN hβ hρ π q).2 (fun t ht => by
        change (t:ℝ) ≤ q
        linarith only [(hπ t ht).2,min_le_left (q:ℝ) v,hh])
      linarith only [hb,hm.1]
    · linarith only [lt_of_not_ge hq,h₀]
  have hHi : expectedSelfOverlap D q ≤ u+(C+3)*h := by
    by_cases hq : (q:ℝ) ≤ v-3*h
    · obtain ⟨π,hπ,hm,_⟩ := F.window ((q:ℝ)+h) (le_add_of_nonneg_left q.prop.1)
        (by linarith only [hq])
      have hb := (expectedSelf_window_order D hN hβ hρ π q).1 (fun t ht => by
        change (q:ℝ) ≤ t
        linarith only [(hπ t ht).1,hh])
      have he : u = (q:ℝ) := min_eq_left (by linarith only [hh,hq])
      rw [he]
      nlinarith only [hb,hm.2,mul_nonneg hC hh.le]
    · have hu' : v-3*h ≤ u := le_min (lt_of_not_ge hq).le (by linarith only [hh])
      linarith only [hu',hTop q]
  rw [abs_le]
  exact ⟨by nlinarith only [hLo,mul_nonneg hC hh.le],by linarith only [hHi]⟩

end
end SKSharp.Path
