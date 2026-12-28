module
public import ShortThermalRetainedPhysical

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical NNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem scaledDoubleSum_bound {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → ℝ) {B : ℝ}
    (hf : ∀ i j, ‖f i j‖ ≤ B) : ‖(1/(n:ℝ))^2*(∑ i, ∑ j, f i j)‖ ≤ B := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hS : ‖∑ i, ∑ j, f i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B := by
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hf i j)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hS (sq_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem armLongitudinal_bound_ae (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (U : Option Level) :
    ∀ᵐ z ∂physicalLaw D, ‖armLongitudinalRead D p (retainedClip p U) z‖ ≤ 4 := by
  filter_upwards [retainedArm_bound D hN ht p U] with z hz
  unfold armLongitudinalRead
  exact scaledDoubleSum_bound (by omega) _ fun i j => by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul
      (spinProduct_abs_le_one (meanComponent_abs_le D p i) (meanComponent_abs_le D p j) z)
      (hz i j) (norm_nonneg _) zero_le_one

theorem armTrace_bound_ae (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (U V : Option Level) :
    ∀ᵐ z ∂physicalLaw D, ‖armTraceRead D p (retainedClip p U) (retainedClip p V) z‖ ≤ 16 := by
  filter_upwards [retainedArm_bound D hN ht p U,retainedArm_bound D hN ht p V] with z hUz hVz
  unfold armTraceRead entryProductSum
  simp only [Matrix.of_apply]
  exact scaledDoubleSum_bound (by omega) _ fun i j => by
    rw [norm_mul]
    exact (mul_le_mul (hUz i j) (hVz i j) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem armLongitudinal_measurable_of {X : Type*} [MeasurableSpace X]
    (D : Trial) (p : Level) {Z : X → Sample D} {U : X → Option Level} (hZ : Measurable Z)
    (hU : ∀ i j, Measurable (fun x => armCovariance D p (retainedClip p (U x)) (Z x) i j)) :
    Measurable (fun x => armLongitudinalRead D p (retainedClip p (U x)) (Z x)) := by
  unfold armLongitudinalRead
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (((meanComponent_measurable D p i).comp hZ).mul ((meanComponent_measurable D p j).comp hZ)).mul (hU i j)).const_mul _

theorem armTrace_measurable_of {X : Type*} [MeasurableSpace X]
    (D : Trial) (p : Level) {Z : X → Sample D} {U V : X → Option Level}
    (hU : ∀ i j, Measurable (fun x => armCovariance D p (retainedClip p (U x)) (Z x) i j))
    (hV : ∀ i j, Measurable (fun x => armCovariance D p (retainedClip p (V x)) (Z x) i j)) :
    Measurable (fun x => armTraceRead D p (retainedClip p (U x)) (retainedClip p (V x)) (Z x)) := by
  unfold armTraceRead entryProductSum
  simp only [Matrix.of_apply]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hU i j).mul (hV i j)).const_mul _

theorem retainedLong_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (U : Option Level)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    Integrable (fun z => H z * armLongitudinalRead D p (retainedClip p U) z) (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hm := hH.mul (armLongitudinal_measurable_of D p (U := fun _ => U) measurable_id (retainedArm_section_measurable D p U))
  apply Integrable.of_bound hm.aestronglyMeasurable (C*4)
  filter_upwards [hHb,armLongitudinal_bound_ae D hN ht p U] with z hz hAz
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul hz hAz (norm_nonneg _) hC

theorem retainedTrace_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (U V : Option Level)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    Integrable (fun z => H z * armTraceRead D p (retainedClip p U) (retainedClip p V) z) (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hm := hH.mul (armTrace_measurable_of D p (U := fun _ => U) (V := fun _ => V)
    (retainedArm_section_measurable D p U) (retainedArm_section_measurable D p V))
  apply Integrable.of_bound hm.aestronglyMeasurable (C*16)
  filter_upwards [hHb,armTrace_bound_ae D hN ht p U V] with z hz hAz
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul hz hAz (norm_nonneg _) hC

theorem retainedLong_section (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    SectionBounded (retainedLong D p H) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hm := (hH.comp measurable_snd).mul (armLongitudinal_measurable_of D p
    (U := fun x : Level × Sample D => some x.1) measurable_snd (retainedArm_fresh_measurable D p))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, C*4,fun U => ?_⟩
  unfold retainedLong
  have hb : ∀ᵐ z ∂physicalLaw D, ‖H z * armLongitudinalRead D p (retainedClip p U) z‖ ≤ C*4 := by
    filter_upwards [hHb,armLongitudinal_bound_ae D hN ht p U] with z hz hAz
    rw [norm_mul]
    exact mul_le_mul hz hAz (norm_nonneg _) hC
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

theorem integral_twoSectionsBounded {I Y : Type*} [MeasurableSpace I] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (F : Option I → Option I → Y → ℝ)
    (h₁ : Measurable (fun z : I×Y => F none (some z.1) z.2))
    (h₂ : Measurable (fun z : I×Y => F (some z.1) none z.2))
    (h₃ : Measurable (fun z : (I×I)×Y => F (some z.1.1) (some z.1.2) z.2))
    {C : ℝ} (hB : ∀ U V, ∀ᵐ z ∂μ, ‖F U V z‖ ≤ C) :
    TwoSectionsBounded (fun U V => ∫ z, F U V z ∂μ) := by
  refine ⟨(h₁.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    (h₂.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    (h₃.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,C,fun U V => ?_⟩
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (hB U V)

set_option backward.isDefEq.respectTransparency true in
theorem retainedTrace_section (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    TwoSectionsBounded (retainedTrace D p H) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hA := retainedArm_fresh_measurable D p
  have hO := retainedArm_section_measurable D p none
  let P := Level × Sample D
  let X := (Level×Level)×Sample D
  let P₁ : X → P := fun x => (x.1.1,x.2)
  let P₂ : X → P := fun x => (x.1.2,x.2)
  have hP₁ : Measurable P₁ := measurable_fst.fst.prodMk measurable_snd
  have hP₂ : Measurable P₂ := measurable_fst.snd.prodMk measurable_snd
  let g₁ : P → ℝ := fun x => H x.2*armTraceRead D p (retainedClip p none) (retainedClip p (some x.1)) x.2
  let g₂ : P → ℝ := fun x => H x.2*armTraceRead D p (retainedClip p (some x.1)) (retainedClip p none) x.2
  let g₃ : X → ℝ := fun x => H x.2*armTraceRead D p (retainedClip p (some x.1.1)) (retainedClip p (some x.1.2)) x.2
  have h₁ : Measurable g₁ := (hH.comp measurable_snd).mul (armTrace_measurable_of D p (Z := Prod.snd)
    (U := fun _ => none) (V := fun z : Level × Sample D => some z.1) (fun i j => (hO i j).comp measurable_snd) hA)
  have h₂ : Measurable g₂ := (hH.comp measurable_snd).mul (armTrace_measurable_of D p (Z := Prod.snd)
    (U := fun z : Level × Sample D => some z.1) (V := fun _ => none) hA (fun i j => (hO i j).comp measurable_snd))
  have hA₁ (i j : Fin D.N) : Measurable (fun z : X => armCovariance D p (retainedClip p (some z.1.1)) z.2 i j) := by
    change Measurable ((fun z : P => armCovariance D p (retainedClip p (some z.1)) z.2 i j) ∘ P₁)
    exact (hA i j).comp hP₁
  have hA₂ (i j : Fin D.N) : Measurable (fun z : X => armCovariance D p (retainedClip p (some z.1.2)) z.2 i j) := by
    change Measurable ((fun z : P => armCovariance D p (retainedClip p (some z.1)) z.2 i j) ∘ P₂)
    exact (hA i j).comp hP₂
  have hT : Measurable (fun z : X => armTraceRead D p (retainedClip p (some z.1.1)) (retainedClip p (some z.1.2)) z.2) :=
    armTrace_measurable_of D p (Z := Prod.snd) (U := fun z : X => some z.1.1) (V := fun z : X => some z.1.2) hA₁ hA₂
  have hHX : Measurable (fun z : X => H z.2) := hH.comp (measurable_snd : Measurable (Prod.snd : X → Sample D))
  have h₃ : Measurable g₃ := hHX.mul hT
  exact integral_twoSectionsBounded (physicalLaw D)
    (fun U V z => H z * armTraceRead D p (retainedClip p U) (retainedClip p V) z) h₁ h₂ h₃ (C := C*16) (by
      intro U V
      filter_upwards [hHb,armTrace_bound_ae D hN ht p U V] with z hz hAz
      rw [norm_mul]
      exact mul_le_mul hz hAz (norm_nonneg _) hC)

end
end SKSharp.Thermal
