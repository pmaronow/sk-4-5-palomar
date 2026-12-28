module
public import HeatFarCover
public import PlacementInnerPrice
public import MovingMajorantSum

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

variable {a c x y : X} {T : CompactTree X} {n : ℕ} {q : Level}

open Placement
variable {L : List Level} {γ : Z × Times → Times} {lo hi : Z → Level} {m j : ℕ} {w : ℝ}

variable {U V e : ℝ} {o : Option Level} {σ : Times}

variable {ν : Measure Level} [IsFiniteMeasure ν] {F : Z × Times → ℝ} {C A B : ℝ}

def gateSlot (o : Option Level) (l r : Level) (F : Times → ℝ) : Times → ℝ :=
  {σ | maskHit o l r σ}.indicator F

theorem maskHit_measurable (o : Option Level) (hl : Measurable lo) (hr : Measurable hi) :
    MeasurableSet {z : Z × Times | maskHit o (lo z.1) (hi z.1) z.2} := by
  cases o with
  | none => simp [maskHit]
  | some v =>
    simp only [maskHit,Option.mem_some_iff,forall_eq',Set.mem_Icc]
    have hv : Measurable (fun z : Z×Times => z.2 v) := (measurable_pi_apply v).comp measurable_snd
    have h₁ := measurableSet_le (hl.comp measurable_fst) hv
    have h₂ := measurableSet_le hv (hr.comp measurable_fst)
    exact h₁.inter h₂

theorem gateSlot_bound (o : Option Level) {l r : Level} {G : Times → ℝ}
    (hC : 0≤C) (hG : ∀ σ, ‖G σ‖≤C) (σ : Times) :
    ‖gateSlot o l r G σ‖≤C := by
  unfold gateSlot
  by_cases hh : maskHit o l r σ
  · rw [Set.indicator_of_mem hh]; exact hG σ
  rw [Set.indicator_of_notMem hh,norm_zero]
  exact hC

theorem gateSlot_price (o : Option Level) {l r : Level} {G : Times → ℝ}
    (hν : ν.real (Icc l r) ≤ e) (hC : 0≤C) (σ : Times)
    (hB : ∀ q, maskHit o l r (maskTimes o σ q) → |G (maskTimes o σ q)| ≤ C) :
    |integrateSlots ν (gateSlot o l r G) o.toList σ| ≤ maskCost o e * C := by
  cases o with
  | none =>
    simpa [integrateSlots,gateSlot,maskHit,maskCost,maskTimes] using hB 0
  | some v =>
    change |∫ q, gateSlot (some v) l r G (Function.update σ v q) ∂ν| ≤ e*C
    have hm : Integrable ((Icc l r).indicator (fun _ => C)) ν := (integrable_const _).indicator measurableSet_Icc
    apply abs_integral_le_integral_abs.trans
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hm ?_).trans ?_
    · filter_upwards with q
      have hiff : maskHit (some v) l r (maskTimes (some v) σ q) ↔ q∈Icc l r := by
        simp [maskTimes,maskHit]
      change |gateSlot (some v) l r G (maskTimes (some v) σ q)| ≤ _
      unfold gateSlot
      by_cases h : q∈Icc l r
      · rw [Set.indicator_of_mem (hiff.mpr h),Set.indicator_of_mem h]
        exact hB q (hiff.mpr h)
      rw [Set.indicator_of_notMem (mt hiff.mp h),Set.indicator_of_notMem h,abs_zero]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hν hC

omit [IsFiniteMeasure χ] in
theorem gateSlot_majorant (o : Option Level) (he : 0≤e)
    (hν : ∀ᵐ z ∂χ, ν.real (Icc (lo z) (hi z))≤e)
    {g : Z → ℝ} (hg : Integrable g χ) (hgI : (∫ z, g z ∂χ)≤B) (σ : Times)
    (hB : ∀ᵐ z ∂χ, 0≤g z ∧ ∀ q, maskHit o (lo z) (hi z) (maskTimes o σ q) →
      |F (z,maskTimes o σ q)|≤g z) :
    Majorant χ (fun z => |integrateSlots ν (gateSlot o (lo z) (hi z) (fun τ => F (z,τ))) o.toList σ|)
      (maskCost o e * B) := by
  have hmg : Majorant χ g B := ⟨g,hg,hgI,hB.mono fun _ h => ⟨h.1,le_rfl⟩⟩
  refine (hmg.scale (maskCost_nonneg o he)).mono ?_
  filter_upwards [hν,hB] with z hz hb
  exact gateSlot_price o hz hb.1 σ hb.2

end
end SKSharp.Heat.Spine
