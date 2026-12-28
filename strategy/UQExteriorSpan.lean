module
public import UQExteriorEnergy
public import MovingPrice

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical SKSharp.Moving

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {Z : Type*} [MeasurableSpace Z]
  (χ : Measure Z) [IsFiniteMeasure χ] {q p : Z → Level}

theorem moving_interval_energy {L : StieltjesFunction Level}
    (hq : Measurable q) (hp : Measurable p) {H : ℝ}
    (hCover : ∀ t : Level, χ.real {x | q x < t ∧ t ≤ p x} ≤ H) :
    Integrable (fun x => L.measure.real (Ioc (q x) (p x))) χ ∧
      (∫ x, L.measure.real (Ioc (q x) (p x)) ∂χ) ≤ H*L.measure.real univ := by
  let μ := L.measure
  let E : Set (Z × Level) := {w | q w.1 < w.2 ∧ w.2 ≤ p w.1}
  let F : Z × Level → ℝ := E.indicator (fun _ => 1)
  have hS : Measurable (fun w : Z × Level => (w.2:ℝ)) := measurable_subtype_coe.comp measurable_snd
  have hQ : Measurable (fun w : Z × Level => (q w.1:ℝ)) := measurable_subtype_coe.comp (hq.comp measurable_fst)
  have hP : Measurable (fun w : Z × Level => (p w.1:ℝ)) := measurable_subtype_coe.comp (hp.comp measurable_fst)
  have hE : MeasurableSet E := (measurableSet_lt hQ hS).inter (measurableSet_le hS hP)
  have hI : Integrable F (χ.prod μ) :=
    (integrable_const 1).indicator hE
  have hrow (x : Z) : (∫ t, F (x,t) ∂μ) = μ.real (Ioc (q x) (p x)) := by
    exact integral_indicator_one (hE.preimage measurable_prodMk_left)
  have hcol (t : Level) : (∫ x, F (x,t) ∂χ) = χ.real {x | q x < t ∧ t ≤ p x} := by
    exact integral_indicator_one (hE.preimage measurable_prodMk_right)
  refine ⟨hI.integral_prod_left.congr (.of_forall hrow),?_⟩
  calc
    _ = ∫ x, ∫ t,F (x,t) ∂μ ∂χ := integral_congr_ae (.of_forall fun x => (hrow x).symm)
    _ = ∫ t, ∫ x,F (x,t) ∂χ ∂μ := integral_integral_swap hI
    _ ≤ ∫ _ : Level, H ∂μ :=
      integral_mono_of_nonneg (.of_forall fun t => by
        change 0 ≤ ∫ x, F (x,t) ∂χ
        rw [hcol]
        exact measureReal_nonneg)
        (integrable_const _) (.of_forall fun t => by
          change (∫ x, F (x,t) ∂χ) ≤ H
          rw [hcol]
          exact hCover t)
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

theorem repeated_exterior_span_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (z : Level) (hq : Measurable q) (hp : Measurable p) {H : ℝ} (hH : 0 ≤ H)
    (hSpan : ∀ t : Level, χ.real {x | q x < t ∧ t ≤ p x} ≤ H) :
    let E := exteriorEnergyClock D hN hρ z
    (∫ x, E.measure.real (Ioc (q x) (p x)) ∂χ) ≤ H*physicalThermalSquare D z :=
  (moving_interval_energy χ hq hp hSpan).2.trans
    (mul_le_mul_of_nonneg_left (exteriorEnergyClock_mass D hN hρ z) hH)

theorem repeated_exterior_majorant (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (z : Level) (hq : Measurable q) (hp : Measurable p)
    {H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hSpan : ∀ t : Level, χ.real {x | q x < t ∧ t ≤ p x} ≤ H)
    {F : Z → ℝ} (hF : ∀ᵐ x ∂χ, F x ≤ C*(exteriorEnergyClock D hN hρ z).measure.real (Ioc (q x) (p x))) :
    SKSharp.Moving.Majorant χ F (C*H*physicalThermalSquare D z) := by
  let E := exteriorEnergyClock D hN hρ z
  have hI := (moving_interval_energy χ (L := E) hq hp hSpan).1
  refine ⟨fun x => C*E.measure.real (Ioc (q x) (p x)), hI.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (repeated_exterior_span_price χ D hN hρ z hq hp hH hSpan) hC
  · exact hF.mono fun _ hw => ⟨mul_nonneg hC measureReal_nonneg,hw⟩

end
end SKSharp.UpperFlank
