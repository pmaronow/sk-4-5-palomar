module
public import HeatFarMask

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

theorem inner_single_price (hF : Measurable F) (hC : 0≤C) (hB : ∀ z,‖F z‖≤C)
    (s : List Level) (p : Level) (σ : Times) (J : Level → ℝ) (hJ : Integrable J ν)
    (h : ∀ r, Majorant χ (fun z =>
      |integrateSlots ν (fun τ => F (z,τ)) s (Function.update σ p r)|) (J r)) :
    Majorant χ (fun z => |integrateSlots ν (fun τ => F (z,τ)) (p::s) σ|) (∫ r, J r ∂ν) := by
  let G (z : Z×Times) := integrateSlots ν (fun τ => F (z.1,τ)) s z.2
  have hG : Measurable G := measurable_integrateSlots_family ν s F hF
  have hg (z : Z×Times) : ‖G z‖≤ν.real univ^s.length*C :=
    integrateSlots_norm_le ν s _ hC (fun τ => hB (z.1,τ)) _
  have hi := (measurable_integrateSlots_family ν (p::s) F hF).comp
    ((measurable_id (α:=Z)).prodMk (measurable_const (a:=σ)))
  refine .of_abs (Integrable.of_bound hi.aestronglyMeasurable
      (ν.real univ^(p::s).length*C) (.of_forall fun z =>
        integrateSlots_norm_le ν (p::s) _ hC (fun τ => hB (z,τ)) σ)) ?_
  have hb := integrateSlots_abs_fubini (ν:=ν) χ [p] G hG (by positivity) hg σ
  simp only [integrateSlots,G] at hb
  exact hb.trans (integral_mono_of_nonneg (.of_forall fun _ =>
    integral_nonneg fun _ => abs_nonneg _) hJ
    (.of_forall fun r => (h r).bound (.of_forall fun _ => abs_nonneg _)))

theorem integrateSlots_masked_price (hm : ν.real univ≤1)
    (hF : Measurable F) (hC : 0≤C) (hB : ∀ z,‖F z‖≤C)
    (hl : Measurable lo) (hr : Measurable hi) (o : Option Level) (he : 0≤e)
    (hν : ∀ᵐ z ∂χ, ν.real (Icc (lo z) (hi z))≤e)
    (hd : L.Nodup) (ho : ∀ v∈o, v∈L) (q : Level)
    (hA : 0≤A) (J : Level → ℝ) (hJ : Integrable J ν) (hJ₀ : ∀ r, 0≤J r) (σ : Times)
    (h : ∀ τ : Times, ∃ g : Z → ℝ, Integrable g χ ∧
      (∫ z, g z ∂χ)≤A + (if q∈L ∧ q∉o then J (τ q) else 0) ∧
      ∀ᵐ z ∂χ, 0≤g z ∧ ∀ r, maskHit o (lo z) (hi z) (maskTimes o τ r) →
        |F (z,maskTimes o τ r)|≤g z) :
    (∫ z, |integrateSlots ν (gateSlot o (lo z) (hi z) (fun τ => F (z,τ))) L σ| ∂χ) ≤
      maskCost o e * (A + ∫ r, J r ∂ν) := by
  let G (z : Z × Times) := gateSlot o (lo z.1) (hi z.1) (fun τ => F (z.1,τ)) z.2
  have hG : Measurable G := hF.indicator (maskHit_measurable o hl hr)
  have hg (z : Z×Times) : ‖G z‖≤C := gateSlot_bound o hC (fun τ => hB (z.1,τ)) _
  have hS : o.toList.Nodup := by cases o <;> simp
  have hL : o.toList ⊆ L := by intro v hv; exact ho v (by simpa using hv)
  have hE := maskCost_nonneg o he
  by_cases hq : q∈L ∧ q∉o
  · have hnd : (q::o.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using hq.2,hS⟩
    have hsub : q::o.toList ⊆ L := List.cons_subset.mpr ⟨hq.1,hL⟩
    refine integrateSlots_inner_price hm hG hC hg hd hnd hsub σ (fun τ => ?_)
    have H (r : Level) : Majorant χ (fun z =>
        |integrateSlots ν (fun π => G (z,π)) o.toList (Function.update τ q r)|)
        (maskCost o e * (A + J r)) := by
      obtain ⟨g,hg',hi',hb'⟩ := h (Function.update τ q r)
      rw [ite_eq_left hq,Function.update_self] at hi'
      exact gateSlot_majorant (F:=F) o he hν hg' hi' _ hb'
    refine (inner_single_price hG hC hg _ q τ (fun r => maskCost o e * (A + J r))
      (((integrable_const _).add hJ).const_mul _) H).enlarge ?_
    rw [integral_const_mul,integral_add (integrable_const _) hJ,integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_of_le_one_left hA hm) _) hE
  refine integrateSlots_inner_price hm hG hC hg hd hS hL σ (fun τ => ?_)
  obtain ⟨g,hg',hi',hb'⟩ := h τ
  rw [ite_eq_right hq,add_zero] at hi'
  exact (gateSlot_majorant (F:=F) o he hν hg' hi' _ hb').enlarge
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (integral_nonneg hJ₀)) hE)

end
end SKSharp.Heat.Spine
