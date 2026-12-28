module
public import HeatCubicMaskedCharge
public import HeatCubicYoungTotal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

theorem integrateSlots_constant (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (C : ℝ) (σ : Times) :
    integrateSlots ν (fun _ => C) l σ=ν.real univ^l.length*C := by
  induction l generalizing σ with
  | nil => simp only [integrateSlots,List.length_nil,pow_zero,one_mul]
  | cons u l ih =>
    rw [integrateSlots]
    simp_rw [ih]
    rw [integral_const,smul_eq_mul,List.length_cons,pow_succ]
    ring

theorem regular_integrate_family {Z : Type*} [MeasurableSpace Z]
    (χ : Measure Z) [IsFiniteMeasure χ] (F : Z×Times → ℝ)
    (hF : Measurable F) {C : ℝ} (hC : 0≤C) (hB : ∀ z,‖F z‖≤C) :
    Regular (fun σ => ∫ x,F (x,σ) ∂χ) := by
  have hf : Measurable (fun z : Times×Z => F (z.2,z.1)) := hF.comp measurable_swap
  exact ⟨hf.stronglyMeasurable.integral_prod_right'.measurable,C*χ.real univ,
    mul_nonneg hC measureReal_nonneg,fun σ => norm_integral_le_of_norm_le_const (.of_forall fun x => hB (x,σ))⟩

set_option maxHeartbeats 1550000 in

theorem integrateSlots_panel_difference (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ≤1) (χ : Measure ℝ) [IsFiniteMeasure χ] (hχ : χ≤volume)
    (l : List ClockLevel) (σ : Times) {s r : ℝ} (hr : 0≤r)
    (F G : ℝ×Times → ℝ) (hF : Measurable F) (hG : Measurable G)
    {B₁ B₂ : ℝ} (hB₁ : 0≤B₁) (hB₂ : 0≤B₂) (hf : ∀ z,‖F z‖≤B₁) (hg : ∀ z,‖G z‖≤B₂)
    (P : Times → ℝ) (hP : Regular P) (hP₀ : ∀ τ,0≤P τ)
    {C E K T : ℝ} (hC : 0≤C) (hE : 0≤E) (hK : 0≤K) (hT : 0≤T)
    (hNear : ∀ x τ, x∈nearAnySlot l τ s r → |F (x,τ)|≤C*P τ)
    (hFar : ∀ x τ, x∉nearAnySlot l τ s r → |F (x,τ)|≤E*P τ+K*|G (x,τ)|+T) :
    (∫ x,integrateSlots ν (fun τ => |F (x,τ)|) l σ ∂χ) ≤
      (2*r*l.length*C+χ.real univ*E)*integrateSlots ν P l σ+
        K*(∫ x,integrateSlots ν (fun τ => |G (x,τ)|) l σ ∂χ)+χ.real univ*T := by
  let q (τ : Times) := ∫ x,|G (x,τ)| ∂χ
  let C₁ := 2*r*l.length*C+χ.real univ*E
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hq : Regular q := regular_integrate_family χ (fun z => |G z|) hG.abs hB₂
    (fun z => by simpa only [Real.norm_eq_abs,abs_abs] using hg z)
  have hReg : Regular (fun τ => C₁*P τ+K*q τ+χ.real univ*T) :=
    ((regular_mul (regular_const _) hP).add (regular_mul (regular_const _) hq)).add (regular_const _)
  have hPt (τ : Times) : (∫ x,|F (x,τ)| ∂χ)≤C₁*P τ+K*q τ+χ.real univ*T := by
    let I := nearAnySlot l τ s r
    let e (x : ℝ) := I.indicator (fun _ => C*P τ) x
    have hI : MeasurableSet I := nearAnySlot_measurable l τ s r
    have he : Integrable e χ := (integrable_const _).indicator hI
    have hGτ : Integrable (fun x => |G (x,τ)|) χ := Integrable.of_bound
      ((hG.comp (measurable_id.prodMk measurable_const)).abs.aestronglyMeasurable) B₂
      (.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_abs] using hg (x,τ))
    have hP' (x : ℝ) : |F (x,τ)|≤e x+E*P τ+K*|G (x,τ)|+T := by
      by_cases hx : x∈I
      · have h := hNear x τ hx
        unfold e
        rw [indicator_of_mem hx]
        exact h.trans (by linarith only [mul_nonneg hE (hP₀ τ),mul_nonneg hK (abs_nonneg (G (x,τ))),hT])
      · unfold e
        rw [indicator_of_notMem hx,zero_add]
        exact hFar x τ hx
    refine (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) (((he.add (integrable_const _)).add
      (hGτ.const_mul K)).add (integrable_const _)) (.of_forall hP')).trans ?_
    rw [integral_add' ((he.add (integrable_const _)).add (hGτ.const_mul K)) (integrable_const _),
      integral_add' (he.add (integrable_const _)) (hGτ.const_mul K),integral_add' he (integrable_const _),
      integral_const,integral_const,smul_eq_mul,smul_eq_mul]
    change (∫ x,e x ∂χ)+χ.real univ*(E*P τ)+ (∫ x,K*|G (x,τ)| ∂χ)+χ.real univ*T ≤ _
    rw [integral_const_mul]
    have hNearCost : (∫ x,e x ∂χ)≤(2*r*l.length)*(C*P τ) := by
      unfold e
      rw [integral_indicator hI,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
      exact mul_le_mul_of_nonneg_right (nearAnySlot_mass l τ s hr χ hχ) (by positivity [hP₀ τ])
    exact (add_le_add_left (add_le_add_left (add_le_add_left hNearCost _) _) _).trans_eq (by unfold C₁ q; ring)
  rw [integrateSlots_fubini ν χ l (fun z => |F z|) hF.abs hB₁ (fun z => by
    simpa only [Real.norm_eq_abs,abs_abs] using hf z)]
  refine (integrateSlots_mono ν l _ _ (fun τ => integral_nonneg fun x => abs_nonneg (F (x,τ)))
    hReg hPt σ).trans ?_
  rw [integrateSlots_add ν l _ _ ((regular_mul (regular_const _) hP).add (regular_mul (regular_const _) hq)) (regular_const _),
    integrateSlots_add ν l _ _ (regular_mul (regular_const _) hP) (regular_mul (regular_const _) hq),
    integrateSlots_factor ν l (fun _ => C₁) P (fun _ _ _ _ => rfl),
    integrateSlots_factor ν l (fun _ => K) q (fun _ _ _ _ => rfl),integrateSlots_constant,
    integrateSlots_fubini ν χ l (fun z => |G z|) hG.abs hB₂ (fun z => by
      simpa only [Real.norm_eq_abs,abs_abs] using hg z)]
  refine add_le_add_right ((mul_le_mul_of_nonneg_right (pow_le_one₀ measureReal_nonneg hm)
    (by positivity : 0≤χ.real univ*T)).trans_eq (one_mul _)) _

end
end SKSharp.Heat.Placement
