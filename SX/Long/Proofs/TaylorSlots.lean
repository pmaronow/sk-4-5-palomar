module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open MeasureTheory

private theorem slots_aux (ν : Measure SKSharp.Heat.ClockLevel) (w : SKSharp.Heat.ClockLevel → ℝ)
    (hw : Integrable w ν) (hw0 : ∀ x, 0 ≤ w x) (F : SKSharp.Heat.Placement.Times → ℝ) :
    ∀ (l : List SKSharp.Heat.ClockLevel), l.Nodup → ∀ (C : ℝ), 0 ≤ C →
      ∀ σ : SKSharp.Heat.Placement.Times,
      SKSharp.Heat.Placement.SlotsAE ν (fun τ => |F τ| ≤ C * (l.map (fun u => w (τ u))).prod) l σ →
      |SKSharp.Heat.Placement.integrateSlots ν F l σ| ≤ C * (∫ x, w x ∂ν) ^ l.length := by
  intro l
  induction l with
  | nil =>
    intro _ C _ σ h
    simp only [SKSharp.Heat.Placement.integrateSlots, List.length_nil, pow_zero, mul_one]
    simpa [SKSharp.Heat.Placement.SlotsAE] using h
  | cons u us ih =>
    intro hnd C hC σ h
    rw [List.nodup_cons] at hnd
    obtain ⟨hu, hnd'⟩ := hnd
    have h1 : ∀ᵐ r ∂ν, SKSharp.Heat.Placement.SlotsAE ν
        (fun τ => |F τ| ≤ C * ((u :: us).map (fun v => w (τ v))).prod) us
        (Function.update σ u r) := h
    have key : ∀ᵐ r ∂ν, ‖SKSharp.Heat.Placement.integrateSlots ν F us
        (Function.update σ u r)‖ ≤ (C * (∫ x, w x ∂ν) ^ us.length) * w r := by
      filter_upwards [h1] with r hr
      have hinv : SKSharp.Heat.Placement.SlotsAE ν (fun τ => τ u = r) us
          (Function.update σ u r) := by
        refine SKSharp.Heat.Placement.SlotsAE.if_invariant us _ _ (by simp) ?_
        intro v hv τ s hτ
        have hτ' : τ u = r := hτ
        have hne : u ≠ v := by
          rintro rfl
          exact hu hv
        show Function.update τ v s u = r
        rw [Function.update_of_ne hne]
        exact hτ'
      have hT : SKSharp.Heat.Placement.SlotsAE ν
          (fun τ => |F τ| ≤ (C * w r) * (us.map (fun v => w (τ v))).prod) us
          (Function.update σ u r) := by
        refine SKSharp.Heat.Placement.SlotsAE.mono us _
          (SKSharp.Heat.Placement.SlotsAE.and us _ hr hinv) ?_
        intro τ hτ
        have hF' : |F τ| ≤ C * ((u :: us).map (fun v => w (τ v))).prod := hτ.1
        have hτu : τ u = r := hτ.2
        simp only [List.map_cons, List.prod_cons, hτu] at hF'
        simpa only [mul_assoc] using hF'
      have h2 := ih hnd' (C * w r) (mul_nonneg hC (hw0 r)) (Function.update σ u r) hT
      rw [Real.norm_eq_abs]
      calc |SKSharp.Heat.Placement.integrateSlots ν F us (Function.update σ u r)|
          ≤ C * w r * (∫ x, w x ∂ν) ^ us.length := h2
        _ = (C * (∫ x, w x ∂ν) ^ us.length) * w r := by ring
    have hint := norm_integral_le_of_norm_le
      (hw.const_mul (C * (∫ x, w x ∂ν) ^ us.length)) key
    rw [integral_const_mul, Real.norm_eq_abs] at hint
    show |∫ r, SKSharp.Heat.Placement.integrateSlots ν F us (Function.update σ u r) ∂ν|
      ≤ C * (∫ x, w x ∂ν) ^ (us.length + 1)
    rw [pow_succ]
    exact hint.trans (le_of_eq (by ring))

public theorem TaylorSlots : SKSharp.Long.Taylor.SlotsStatement := by
  unfold SKSharp.Long.Taylor.SlotsStatement
  intro ν _ w hw hw0 F _ C hC l hl σ h
  exact slots_aux ν w hw hw0 F l hl C hC σ h

end SKSharp.Long.Proofs
