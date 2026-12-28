module
public import HeatRankVariation
public import HeatRankFubini
public import HeatBirthIntegrated
public import HeatBirthSum

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart

variable (D : Trial)

def rankedPaid (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (P J : ℝ) (r : Level → ℝ) : ℝ :=
  let ν := freeMeasure D
  let F (q s : Level) := r q*farEnvelope D hρ w m 4 t p q s
  restMultiplier D m*((1+ν.real univ)^2*localBirthBudget D w m P J+
    2*(∫ q,F q q ∂ν)+2*(∫ q,∫ s,F q s ∂ν ∂ν))

set_option maxHeartbeats 850000 in
theorem paidSingletonEnvelope_price_data (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level)
    (w : ℝ) (m : ℕ) (P J : ℝ) {r : Level → ℝ}
    (hr : Measurable r) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1) :
    let E := paidSingletonEnvelope D hρ t p w m P J r
    let ν := freeMeasure D
    (∀ z, Integrable (fun s => E z (some s)) ν) ∧
    Integrable (fun z => price ν (E (some z))) ν ∧
    price ν (fun z => price ν (E z))=rankedPaid D hρ t p w m P J r := by
  let ν := freeMeasure D
  let F (q s : Level) := r q*farEnvelope D hρ w m 4 t p q s
  let B (q : Level) := F q q
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  have hFM : Measurable (Function.uncurry F) := (hr.comp measurable_fst).mul
    (farEnvelope_measurable D hρ w m 4 (fun _ => t) (fun _ => p) Prod.fst Prod.snd
      measurable_const measurable_const measurable_fst measurable_snd)
  have hBM : Measurable B := hr.mul (farEnvelope_measurable D hρ w m 4
    (fun _ => t) (fun _ => p) id id measurable_const measurable_const measurable_id measurable_id)
  let C := 5*((2/|w|)^m*(2:ℝ)^4)
  have hF (q s : Level) : ‖F q s‖≤C := by
    have hh := farEnvelope_nonneg D hD hρ w m 4 t p q s
    rw [Real.norm_of_nonneg (mul_nonneg (hr₀ q) hh)]
    exact ((mul_le_mul_of_nonneg_right (hr₁ q) hh).trans_eq (one_mul _)).trans (farEnvelope_bound D hD hρ w m 4 t p q s)
  have hB : Integrable B ν := Integrable.of_bound hBM.aestronglyMeasurable C (.of_forall fun q => hF q q)
  have eq (z s : Option Level) :
      paidSingletonEnvelope D hρ t p w m P J r z s =
        restMultiplier D m*symmetricBudget (localBirthBudget D w m P J) B F z s := by
    cases z <;> cases s <;> simp only [paidSingletonEnvelope,paidPairEnvelope,paidBirthCost,symmetricBudget,Option.getD,
      localBirthBudget,B,F,add_zero] <;> ring
  have hEq := funext fun z => funext (eq z)
  change (∀ z, Integrable (fun s => paidSingletonEnvelope D hρ t p w m P J r z (some s)) ν) ∧
    Integrable (fun z => price ν (paidSingletonEnvelope D hρ t p w m P J r (some z))) ν ∧
    price ν (fun z => price ν (paidSingletonEnvelope D hρ t p w m P J r z))=rankedPaid D hρ t p w m P J r
  rw [hEq]
  exact symmetricBudget_price ν (restMultiplier D m) (localBirthBudget D w m P J) B F hB hFM hF

theorem rankedPaid_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) {w : ℝ} (hw : 0<w)
    (m : ℕ) {P : ℝ} (hP : 0≤P) (J : ℝ)
    {r : Level → ℝ} (hr : Measurable r) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1) :
    0 ≤ rankedPaid D hρ t p w m P J r := by
  rw [←(paidSingletonEnvelope_price_data D hD hρ t p w m P J hr hr₀ hr₁).2.2]
  exact price_nonneg _ fun z => price_nonneg _ (paidSingletonEnvelope_nonneg D hD hρ t p hw m hP J r hr₀ z)

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
  {t p : Y → Level}

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
theorem farEnvelope_paid_moving_integrable (hD : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m : ℕ)
    (ht : Measurable t) (hp : Measurable p)
    {r : Level → ℝ} (hr : Measurable r) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1) :
    let ν := freeMeasure D
    Integrable (fun z => ∫ q,r q*farEnvelope D hρ w m 4 (t z) (p z) q q ∂ν) χ ∧
    Integrable (fun z => ∫ q,∫ s,r q*farEnvelope D hρ w m 4 (t z) (p z) q s ∂ν ∂ν) χ := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let F (z : Y) (q s : Level) := r q*farEnvelope D hρ w m 4 (t z) (p z) q s
  let C := 5*((2/|w|)^m*(2:ℝ)^4)
  let mass := ν.real univ
  have hm₁ : Measurable (fun v : Y×Level => F v.1 v.2 v.2) :=
    (hr.comp measurable_snd).mul
      (farEnvelope_measurable D hρ w m 4 (t ∘ Prod.fst) (p ∘ Prod.fst) Prod.snd Prod.snd
        (ht.comp measurable_fst) (hp.comp measurable_fst) measurable_snd measurable_snd)
  have hm₂ : Measurable (fun v : (Y×Level)×Level => F v.1.1 v.1.2 v.2) :=
    (hr.comp measurable_fst.snd).mul
      (farEnvelope_measurable D hρ w m 4 (fun v : (Y×Level)×Level => t v.1.1) (fun v => p v.1.1) (fun v => v.1.2) Prod.snd
        (ht.comp measurable_fst.fst) (hp.comp measurable_fst.fst) measurable_fst.snd measurable_snd)
  have hF (z : Y) (q s : Level) : ‖F z q s‖≤C := by
    have hh := farEnvelope_nonneg D hD hρ w m 4 (t z) (p z) q s
    rw [Real.norm_of_nonneg (mul_nonneg (hr₀ q) hh)]
    exact ((mul_le_mul_of_nonneg_right (hr₁ q) hh).trans_eq (one_mul _)).trans
      (farEnvelope_bound D hD hρ w m 4 (t z) (p z) q s)
  let G (z : Y) (q : Level) := F z q q
  let H (z : Y×Level) (s : Level) := F z.1 z.2 s
  let J (z : Y) (q : Level) := ∫ s,F z q s ∂ν
  change Measurable (Function.uncurry G) at hm₁
  change Measurable (Function.uncurry H) at hm₂
  have h₁ := boundedIntegral (ν := ν) hm₁ (fun z q => hF z q q)
  have h₂ := boundedIntegral (ν := ν) hm₂ (fun z s => hF z.1 z.2 s)
  have hJM : Measurable (Function.uncurry J) := h₂.1
  have h₃ := boundedIntegral (ν := ν) hJM (fun z q => h₂.2.1 (z,q))
  exact ⟨Integrable.of_bound h₁.1.aestronglyMeasurable (mass*C) (.of_forall h₁.2.1),
    Integrable.of_bound h₃.1.aestronglyMeasurable (mass*(mass*C)) (.of_forall h₃.2.1)⟩

theorem rankedPaid_majorant (hρ : 0<D.ρ) {b : Budget} (d : b.Valid D χ t) (hw : 0<b.w)
    {u : ℝ} (hu : 0<u) (hh : 0≤b.h) (ht : Measurable t) (hp : Measurable p)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z)) {P : ℝ} (hP : 0≤P) (J : ℝ)
    {r : Level → ℝ} (hr : Measurable r) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1) :
    Majorant χ (fun z => rankedPaid D hρ (t z) (p z) b.w (b.j+1) P J r)
      (restMultiplier D (b.j+1)*((1+(freeMeasure D).real univ)^2*localBirthBudget D b.w (b.j+1) P J*χ.real univ+
        20*(primary b u*paidFourthIntegral D r+16*secondary b u))) := by
  let ν := freeMeasure D
  let m := b.j+1
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let c := restMultiplier D m
  let A := (1+ν.real univ)^2*localBirthBudget D b.w m P J
  let F (z : Y) (q s : Level) := r q*farEnvelope D hρ b.w m 4 (t z) (p z) q s
  let G (z : Y) := ∫ q,F z q q ∂ν
  let K (z : Y) := ∫ q,∫ s,F z q s ∂ν ∂ν
  let C := 5*(primary b u*paidFourthIntegral D r+16*secondary b u)
  have hData := farEnvelope_paid_moving_integrable D (χ := χ) d.localEstimates.hN hρ b.w m ht hp hr hr₀ hr₁
  have hG : Integrable G χ := hData.1
  have hK : Integrable K χ := hData.2
  have hb₁ : (∫ z,G z ∂χ)≤C := farEnvelope_paid_integral_aux D d hu hh ht hp hCut r hr hr₀ hr₁ id measurable_id
  have hb₂ : (∫ z,K z ∂χ)≤C := farEnvelope_paid_double_integral D d hu hh ht hp hCut r hr hr₀ hr₁
  have hPaidInt : Integrable (fun z => rankedPaid D hρ (t z) (p z) b.w m P J r) χ :=
    (((integrable_const A).add (hG.const_mul 2)).add (hK.const_mul 2)).const_mul c
  refine ⟨_,hPaidInt,?_,.of_forall fun z => ⟨rankedPaid_nonneg D d.localEstimates.hN hρ (t z) (p z)
    hw m hP J hr hr₀ hr₁,le_rfl⟩⟩
  change (∫ z,c*(A+2*G z+2*K z) ∂χ)≤_
  calc
    _ ≤ c*(A*χ.real univ+4*C) := by
      have h₁ := integral_add ((integrable_const A).add (hG.const_mul 2)) (hK.const_mul 2)
      simp only [Pi.add_apply] at h₁
      rw [integral_const_mul,h₁,integral_add (integrable_const A) (hG.const_mul 2),
        integral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
      linarith only [hb₁,hb₂]
    _ = _ := by unfold A C c ν m; ring

end
end SKSharp.Heat.Spine
