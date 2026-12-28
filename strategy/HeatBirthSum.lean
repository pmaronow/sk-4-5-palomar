module
public import HeatChoiceEnvelopeAE
public import HeatFarFubini

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper
open scoped Classical BigOperators

namespace SKSharp.Heat.ChoiceChart
noncomputable section

variable {Y : Type*} [MeasurableSpace Y]

theorem boundedIntegral {ν : Measure ClockLevel} [IsFiniteMeasure ν] {F : Y → ClockLevel → ℝ}
    (hF : Measurable (Function.uncurry F)) {C : ℝ} (hC : ∀ y z, ‖F y z‖≤C) :
    Measurable (fun y => ∫ z,F y z ∂ν) ∧
      (∀ y, ‖∫ z,F y z ∂ν‖≤ν.real univ*C) ∧
      (∀ y, Integrable (F y) ν) := by
  refine ⟨(hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,?_,?_⟩
  · intro y
    exact (norm_integral_le_of_norm_le_const (μ := ν) (.of_forall (hC y))).trans_eq (mul_comm _ _)
  · intro y
    have h : Measurable (F y) := hF.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound h.aestronglyMeasurable C (.of_forall (hC y))

variable (ν : Measure ClockLevel) [IsFiniteMeasure ν]

def symmetricBudget (A : ℝ) (B : ClockLevel → ℝ) (K : ClockLevel → ClockLevel → ℝ) :
    Option ClockLevel → Option ClockLevel → ℝ
  | none, none => A
  | none, some s => A+B s
  | some q, none => A+B q
  | some q, some s => A+K q s+K s q

set_option maxHeartbeats 700000 in
theorem symmetricBudget_price (c A : ℝ) (B : ClockLevel → ℝ) (K : ClockLevel → ClockLevel → ℝ)
    (hB : Integrable B ν) (hK : Measurable (Function.uncurry K)) {C : ℝ} (hC : ∀ q s, ‖K q s‖≤C) :
    let E q s := c*symmetricBudget A B K q s
    (∀ q, Integrable (fun s => E q (some s)) ν) ∧
    Integrable (fun q => price ν (E (some q))) ν ∧
    price ν (fun q => price ν (E q)) =
      c*((1+ν.real univ)^2*A+2*(∫ q,B q ∂ν)+2*(∫ q,∫ s,K q s ∂ν ∂ν)) := by
  let E q s := c*symmetricBudget A B K q s
  let D₁ q := ∫ s,K q s ∂ν
  let D₂ q := ∫ s,K s q ∂ν
  let mass := ν.real univ
  have hRev : Measurable (Function.uncurry fun q s => K s q) := hK.comp measurable_swap
  have h₁ := boundedIntegral (ν := ν) hK hC
  have h₂ := boundedIntegral (ν := ν) hRev (fun q s => hC s q)
  have hD₁ : Integrable D₁ ν := Integrable.of_bound h₁.1.aestronglyMeasurable (mass*C) (.of_forall h₁.2.1)
  have hD₂ : Integrable D₂ ν := Integrable.of_bound h₂.1.aestronglyMeasurable (mass*C) (.of_forall h₂.2.1)
  have hCross : Integrable (Function.uncurry K) (ν.prod ν) :=
    Integrable.of_bound hK.aestronglyMeasurable C (.of_forall fun z => hC z.1 z.2)
  have hI (q : Option ClockLevel) : Integrable (fun s => E q (some s)) ν := by
    cases q with
    | none => exact ((integrable_const A).add hB).const_mul c
    | some q => exact (((integrable_const A).add (h₁.2.2 q)).add (h₂.2.2 q)).const_mul c
  have hNone : price ν (E none) = c*((1+mass)*A+(∫ q,B q ∂ν)) := by
    change c*A+(∫ q,c*(A+B q) ∂ν)=_
    rw [integral_const_mul,integral_add (integrable_const A) hB,integral_const,smul_eq_mul]
    unfold mass
    ring
  have hSome (q : ClockLevel) : price ν (E (some q))=c*((1+mass)*A+B q+D₁ q+D₂ q) := by
    change c*(A+B q)+(∫ s,c*(A+K q s+K s q) ∂ν)=_
    have hh := integral_add ((integrable_const A).add (h₁.2.2 q)) (h₂.2.2 q)
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul,hh,integral_add (integrable_const A) (h₁.2.2 q),integral_const,smul_eq_mul]
    unfold mass D₁ D₂
    ring
  have hI' : Integrable (fun q => price ν (E (some q))) ν :=
    ((((integrable_const ((1+mass)*A)).add hB).add hD₁).add hD₂).const_mul c |>.congr
      (.of_forall fun q => (hSome q).symm)
  refine ⟨hI,hI',?_⟩
  unfold price
  change price ν (E none)+(∫ q,price ν (E (some q)) ∂ν)=_
  simp_rw [hNone,hSome]
  have h₃ := integral_add (((integrable_const ((1+mass)*A)).add hB).add hD₁) hD₂
  have h₄ := integral_add ((integrable_const ((1+mass)*A)).add hB) hD₁
  simp only [Pi.add_apply] at h₃ h₄
  rw [integral_const_mul,h₃,h₄,integral_add (integrable_const _) hB,integral_const,smul_eq_mul]
  have hSwap : (∫ q, D₂ q ∂ν)=∫ q,D₁ q ∂ν := (integral_integral_swap hCross).symm
  rw [hSwap]
  unfold mass D₁
  ring

end
end SKSharp.Heat.ChoiceChart
