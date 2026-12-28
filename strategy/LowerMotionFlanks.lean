module
public import LowerFlankControl
public import LowerForkEvents

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

theorem selfOverlap_centered_tail {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v h C : ℝ} {ε ε₀ : ℝ≥0∞}
    (F : FlankControl D v h h ε) (hh : 0 < h) (hC : 0 ≤ C)
    (hTop : ∀ q : Level, (law D) {ω | v+C*h < ‖x D q ω‖^2} ≤ ε₀) (q : Level) :
    (law D) {ω | (C+4)*h < |‖x D q ω‖^2-min (q:ℝ) v|} ≤ 2*ε+ε₀ := by
  let P := law D
  let u := min (q:ℝ) v
  let K := (C+4)*h
  let A : Set (Point D) := {ω | u+K < ‖x D q ω‖^2}
  let B : Set (Point D) := {ω | ‖x D q ω‖^2 < u-K}
  have hA : P A ≤ ε+ε₀ := by
    by_cases hq : (q:ℝ) ≤ v-3*h
    · have he : u = (q:ℝ) := min_eq_left (by linarith only [hq,hh])
      have hm : A ⊆ {ω | (q:ℝ)+3*h+h < ‖x D q ω‖^2} := by
        intro ω hw
        change (q:ℝ)+3*h+h < ‖x D q ω‖^2
        change u+(C+4)*h < ‖x D q ω‖^2 at hw
        rw [he] at hw
        nlinarith only [hw,mul_nonneg hC hh.le]
      exact ((measure_mono hm).trans (later_selfOverlap_tail hN hβ hρ F hh.le q hq)).trans
        (le_add_of_nonneg_right bot_le)
    · have hu : v-3*h ≤ u := le_min (lt_of_not_ge hq).le (by linarith only [hh])
      have hm : A ⊆ {ω | v+C*h < ‖x D q ω‖^2} := by
        intro ω hw
        change u+(C+4)*h < ‖x D q ω‖^2 at hw
        change v+C*h < ‖x D q ω‖^2
        nlinarith only [hw,hu,hh]
      exact ((measure_mono hm).trans (hTop q)).trans (le_add_of_nonneg_left bot_le)
  have hB : P B ≤ ε := by
    by_cases hq : 3*h ≤ u
    · have hm : B ⊆ {ω | ‖x D q ω‖^2 < u-3*h-h} := by
        intro ω hw
        change ‖x D q ω‖^2 < u-(C+4)*h at hw
        change ‖x D q ω‖^2 < u-3*h-h
        nlinarith only [hw,mul_nonneg hC hh.le]
      exact (measure_mono hm).trans (earlier_selfOverlap_tail hN hβ hρ F hh.le q hq)
    · have he : B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hw
        change ‖x D q ω‖^2 < u-(C+4)*h at hw
        nlinarith only [hw,lt_of_not_ge hq,sq_nonneg ‖x D q ω‖,mul_nonneg hC hh.le,hh]
      rw [he,measure_empty]
      exact bot_le
  have hsub : {ω : Point D | K < |‖x D q ω‖^2-u|} ⊆ A ∪ B := by
    intro ω hw
    change K < |‖x D q ω‖^2-u| at hw
    change (u+K < ‖x D q ω‖^2) ∨ ‖x D q ω‖^2 < u-K
    rw [lt_abs] at hw
    rcases hw with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hA hB).trans_eq (by rw [two_mul]; ac_rfl)))

theorem motion_tail_of_flanks {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    {v h K : ℝ} {ε ε₁ : ℝ≥0∞} (F : FlankControl D v h h ε) (hh : 0 < h)
    (_hK : 0 ≤ K) (a b : Level) (hab : a ≤ b) (hlag : (b:ℝ)-(a:ℝ) ≤ 4*h)
    (hS : ∀ q : Level, (law D) {ω | K*h < |‖x D q ω‖^2-min (q:ℝ) v|} ≤ ε₁) :
    (law D) {ω | atypicalMotion ((4*K+24)*h) (x D a ω) (x D b ω)} ≤ 2*ε₁+2*ε := by
  let P := law D
  let u := min (a:ℝ) v
  let w := min (b:ℝ) v
  let H := (4*K+24)*h
  let A : Set (Point D) := {ω | K*h < |‖x D a ω‖^2-u|}
  let B : Set (Point D) := {ω | K*h < |‖x D b ω‖^2-w|}
  let T : Set (Point D) := {ω | atypicalMotion H (x D a ω) (x D b ω)}
  have hwu : u ≤ w := min_le_min hab le_rfl
  have hwu' : w ≤ u+4*h := by
    by_cases h : (a:ℝ) ≤ v
    · have he : u = (a:ℝ) := min_eq_left h
      rw [he]
      exact (min_le_left _ _).trans (by linarith only [hlag])
    · have he : u = v := min_eq_right (le_of_not_ge h)
      rw [he]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have goodA (ω : Point D) (hω : ω ∉ A) : |‖x D a ω‖^2-u| ≤ K*h :=
    le_of_not_gt (show ¬ K*h < |‖x D a ω‖^2-u| from hω)
  have goodB (ω : Point D) (hω : ω ∉ B) : |‖x D b ω‖^2-w| ≤ K*h :=
    le_of_not_gt (show ¬ K*h < |‖x D b ω‖^2-w| from hω)
  have hs (ω : Point D) (h₁ : ω ∉ A) (h₂ : ω ∉ B) :
      |‖x D b ω‖^2-‖x D a ω‖^2| ≤ H := by
    have ha := abs_le.mp (goodA ω h₁)
    have hb := abs_le.mp (goodB ω h₂)
    rw [abs_le]
    dsimp [H]
    constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2,hwu,hwu',mul_nonneg _hK hh.le,hh]
  by_cases hlow : u < 3*h
  · have he : T ⊆ A ∪ B := by
      intro ω hω
      by_contra hn
      have h₁ : ω ∉ A := fun ha => hn (Or.inl ha)
      have h₂ : ω ∉ B := fun hb => hn (Or.inr hb)
      have ha := (abs_le.mp (goodA ω h₁)).2
      have hb := (abs_le.mp (goodB ω h₂)).2
      have hp : ‖x D b ω-x D a ω‖^2 ≤ H := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
        dsimp [H]
        nlinarith only [ha,hb,hwu',hlow,hh,mul_nonneg _hK hh.le,
          sq_nonneg (‖x D b ω‖-‖x D a ω‖)]
      exact hω.elim (not_lt.mpr hp) (not_lt.mpr (hs ω h₁ h₂))
    exact (measure_mono he).trans ((measure_union_le _ _).trans
      ((add_le_add (hS a) (hS b)).trans (by rw [two_mul]; exact le_add_of_nonneg_right bot_le)))
  · have hu : 3*h ≤ u := le_of_not_gt hlow
    obtain ⟨π,hπ,hm,hε⟩ := F.window (u-2*h) (by linarith only [hu])
      (by linarith only [min_le_right (a:ℝ) v])
    have hsa (q : Level) (hq : q ∈ (π : Measure Level).support) : q ≤ a := by
      change (q:ℝ) ≤ a
      linarith only [(hπ q hq).2,min_le_left (a:ℝ) v,hh]
    have hsb (q : Level) (hq : q ∈ (π : Measure Level).support) : q ≤ b := (hsa q hq).trans hab
    let Y := windowScore D (π : Measure Level)
    let C : Set (Point D) := {ω | h < |physicalProjection D a Y ω|}
    let E : Set (Point D) := {ω | h < |physicalProjection D b Y ω|}
    have he : T ≤ᵐ[P] A ∪ B ∪ (C ∪ E) := by
      filter_upwards [earlierWindow_identity D hN hβ hρ π a hsa,
        earlierWindow_identity D hN hβ hρ π b hsb] with ω ha hb
      intro hω
      by_contra hn
      simp only [mem_union,not_or] at hn
      have h₁ := (abs_le.mp (goodA ω hn.1.1)).2
      have h₂ := (abs_le.mp (goodB ω hn.1.2)).2
      have h₃ := (abs_le.mp (le_of_not_gt (show ¬ h < |physicalProjection D a Y ω| from hn.2.1))).1
      have h₄ := (abs_le.mp (le_of_not_gt (show ¬ h < |physicalProjection D b Y ω| from hn.2.2))).1
      rw [selfOverlap_eq_normSq D a ω] at ha
      rw [selfOverlap_eq_normSq D b ω] at hb
      have hp := earlierWindow_pair_disp D hN hρ π a b ω
      have hd : ‖x D b ω-x D a ω‖^2 ≤ H := by
        change -h ≤ physicalProjection D a Y ω at h₃
        change -h ≤ physicalProjection D b Y ω at h₄
        dsimp [Y] at h₃ h₄
        dsimp [H]
        nlinarith only [ha,hb,hp,h₁,h₂,h₃,h₄,hwu',hm.1]
      exact hω.elim (not_lt.mpr hd) (not_lt.mpr (hs ω hn.1.1 hn.1.2))
    exact (measure_mono_ae he).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add (hS a) (hS b)))
        ((measure_union_le _ _).trans (add_le_add (hε a) (hε b)))).trans_eq (by rw [two_mul,two_mul])))

end
end SKSharp.Path
