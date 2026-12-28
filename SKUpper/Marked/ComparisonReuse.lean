module
public import SKUpper.Definitions.MarkedHistory
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

private theorem comparison_integrable_of_bound {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) : Integrable F P :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

private theorem comparison_integral_mul_zero {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F U : Ω → ℝ} (hF : StronglyMeasurable[m] F) {C : ℝ}
    (hC : ∀ ω, |F ω| ≤ C) (hU : Integrable U P) (hzero : P[U | m] =ᵐ[P] 0) :
    (∫ ω, F ω * U ω ∂P) = 0 := by
  change (∫ ω, (F * U) ω ∂P) = 0
  rw [← integral_condExp (f := F * U) hm]
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm hF hU C
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  calc
    (∫ ω, P[F * U | m] ω ∂P) = ∫ ω, F ω * P[U | m] ω ∂P := integral_congr_ae hpull
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (hzero.mono (fun ω hw => by simp [hw]))
    _ = 0 := integral_zero _ _

theorem reuse_product_increment {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (G A B U V : Ω → ℝ)
    (hG : StronglyMeasurable[m] G) (hA : StronglyMeasurable[m] A)
    (hB : StronglyMeasurable[m] B) (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V)
    (T C : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (bG : ∀ ω, |G ω| ≤ 2*T) (bA : ∀ ω, |A ω| ≤ C) (bB : ∀ ω, |B ω| ≤ C)
    (bU : ∀ ω, |U ω| ≤ C) (bV : ∀ ω, |V ω| ≤ C)
    (hUzero : P[U | m] =ᵐ[P] 0) (hVzero : P[V | m] =ᵐ[P] 0) :
    let diff := (∫ ω, G ω * ((A ω + U ω) * (B ω + V ω)) ∂P) -
      ∫ ω, G ω * (A ω * B ω) ∂P
    diff = (∫ ω, G ω * (U ω * V ω) ∂P) ∧
    |diff| ≤ T * ((∫ ω, (U ω)^2 ∂P) + ∫ ω, (V ω)^2 ∂P) := by
  dsimp only
  have hG' := (hG.mono hm).measurable
  have hA' := (hA.mono hm).measurable
  have hB' := (hB.mono hm).measurable
  have bmul (F X : Ω → ℝ) (R S : ℝ) (hS : 0 ≤ S)
      (hF : ∀ ω, |F ω| ≤ R) (hX : ∀ ω, |X ω| ≤ S) (ω : Ω) :
      |F ω * X ω| ≤ R * S := by
    rw [abs_mul]
    exact mul_le_mul (hF ω) (hX ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hF ω))
  have zeroV : (∫ ω, G ω * A ω * V ω ∂P) = 0 := by
    simpa only [Pi.mul_apply] using
      (@comparison_integral_mul_zero Ω mΩ P _ m hm _ _ (hG.mul hA) _ (bmul G A _ _ hC bG bA)
        (@comparison_integrable_of_bound Ω mΩ P inferInstance _ hV _ bV) hVzero)
  have zeroU : (∫ ω, G ω * B ω * U ω ∂P) = 0 := by
    simpa only [Pi.mul_apply] using
      (@comparison_integral_mul_zero Ω mΩ P _ m hm _ _ (hG.mul hB) _ (bmul G B _ _ hC bG bB)
        (@comparison_integrable_of_bound Ω mΩ P inferInstance _ hU _ bU) hUzero)
  have hterm (F X : Ω → ℝ) (hF : Measurable[mΩ] F) (hX : Measurable[mΩ] X)
      (bF : ∀ ω, |F ω| ≤ C) (bX : ∀ ω, |X ω| ≤ C) :
      Integrable (fun ω => G ω * F ω * X ω) P :=
    @comparison_integrable_of_bound Ω mΩ P inferInstance _ ((hG'.mul hF).mul hX) _
      (bmul (G * F) X _ _ hC (bmul G F _ _ hC bG bF) bX)
  have h₁ := hterm A B hA' hB' bA bB
  have h₂ := hterm A V hA' hV bA bV
  have h₃ := hterm B U hB' hU bB bU
  have h₄ := hterm U V hU hV bU bV
  have hid :
      (∫ ω, G ω * ((A ω + U ω) * (B ω + V ω)) ∂P) -
        (∫ ω, G ω * (A ω * B ω) ∂P) = ∫ ω, G ω * (U ω * V ω) ∂P := by
    have expand (ω : Ω) :
        G ω * ((A ω + U ω) * (B ω + V ω)) =
          G ω * A ω * B ω + G ω * A ω * V ω + G ω * B ω * U ω + G ω * U ω * V ω := by ring
    simp_rw [expand]
    have hsum₁ := integral_add' ((h₁.add h₂).add h₃) h₄
    have hsum₂ := integral_add' (h₁.add h₂) h₃
    simp only [Pi.add_apply] at hsum₁ hsum₂
    rw [hsum₁, hsum₂, integral_add h₁ h₂, zeroV, zeroU]
    simp [mul_assoc]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hU₂ : Integrable (fun ω => (U ω)^2) P := by
    apply @comparison_integrable_of_bound Ω mΩ P inferInstance _ (hU.pow_const 2) (C*C)
    simpa only [pow_two] using bmul U U C C hC bU bU
  have hV₂ : Integrable (fun ω => (V ω)^2) P := by
    apply @comparison_integrable_of_bound Ω mΩ P inferInstance _ (hV.pow_const 2) (C*C)
    simpa only [pow_two] using bmul V V C C hC bV bV
  calc
    |∫ ω, G ω * (U ω * V ω) ∂P| ≤ ∫ ω, |G ω * (U ω * V ω)| ∂P :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, T * ((U ω)^2 + (V ω)^2) ∂P := by
      apply integral_mono (by simpa [mul_assoc] using h₄.abs) ((hU₂.add hV₂).const_mul T)
      intro ω
      change |G ω * (U ω * V ω)| ≤ T * ((U ω)^2 + (V ω)^2)
      rw [abs_mul, abs_mul]
      have hsq : 2 * (|U ω| * |V ω|) ≤ (U ω)^2 + (V ω)^2 := by
        nlinarith [sq_nonneg (|U ω| - |V ω|), sq_abs (U ω), sq_abs (V ω)]
      calc
        |G ω| * (|U ω| * |V ω|) ≤ (2*T) * (|U ω| * |V ω|) :=
          mul_le_mul_of_nonneg_right (bG ω) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ T * ((U ω)^2 + (V ω)^2) := by
          linarith [mul_le_mul_of_nonneg_left hsq hT]
    _ = _ := by rw [integral_const_mul, integral_add hU₂ hV₂]

theorem reuse_reverse_strip_energy (π : Measure (Level × Level)) [IsFiniteMeasure π]
    (η : Measure Level) [IsFiniteMeasure η] (z : Level) (T : ℝ≥0∞)
    (hstrip : ∀ w : Level, π {x | x.2 ≤ w ∧ w ≤ x.1} ≤ T) :
    (∫⁻ x, η {w | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} ∂π) ≤
      T * η (Ioi z) := by
  let S : Set ((Level × Level) × Level) := {a | z < a.1.2 ∧ a.1.2 < a.2 ∧ a.2 ≤ a.1.1}
  have hS : MeasurableSet S := by
    refine (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst)).inter ?_
    exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le (f := fun a : (Level × Level) × Level => a.2)
        (g := fun a => a.1.1) measurable_snd (measurable_fst.comp measurable_fst))
  let f : (Level × Level) × Level → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  have sections (a : Level × Level) :
      (∫⁻ w, f (a,w) ∂η) = η {w | z < a.2 ∧ a.2 < w ∧ w ≤ a.1} := by
    have hs : MeasurableSet {w | z < a.2 ∧ a.2 < w ∧ w ≤ a.1} :=
      hS.preimage (measurable_prodMk_left (x := a))
    exact lintegral_indicator_one hs
  have revsections (w : Level) :
      (∫⁻ x, f (x,w) ∂π) = π {x | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} := by
    have hs : MeasurableSet {x : Level × Level | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} :=
      hS.preimage (measurable_prodMk_right (y := w))
    exact lintegral_indicator_one hs
  calc
    (∫⁻ x, η {w | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} ∂π) =
        ∫⁻ a, f a ∂π.prod η := by
      rw [lintegral_prod f hf.aemeasurable]
      simp_rw [sections]
    _ = ∫⁻ w, π {x | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} ∂η := by
      rw [lintegral_prod_symm f hf.aemeasurable]
      simp_rw [revsections]
    _ ≤ ∫⁻ w, (Ioi z).indicator (fun _ => T) w ∂η := by
      apply lintegral_mono
      intro w
      change π {x | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} ≤ _
      by_cases hw : z < w
      · rw [Set.indicator_of_mem (show w ∈ Ioi z from hw)]
        refine le_trans (measure_mono ?_) (hstrip w)
        exact fun x hx => ⟨hx.2.1.le,hx.2.2⟩
      · rw [Set.indicator_of_notMem (show w ∉ Ioi z from hw)]
        have he : {x : Level × Level | z < x.2 ∧ x.2 < w ∧ w ≤ x.1} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hx
          exact hw (lt_trans hx.1 hx.2.1)
        rw [he, measure_empty]
    _ = _ := by rw [lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply_univ]

theorem reuse_condExp_increment_zero {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m n : MeasurableSpace Ω}
    (hmn : m ≤ n) (hn : n ≤ mΩ) (Z : Ω → ℝ) :
    P[(fun ω => P[Z | n] ω - P[Z | m] ω) | m] =ᵐ[P] 0 := by
  have h1 := condExp_condExp_of_le (μ := P) (f := Z) hmn hn
  have h2 := condExp_condExp_of_le (μ := P) (f := Z) (le_refl m) (hmn.trans hn)
  have hsub := condExp_sub (μ := P) (f := P[Z | n]) (g := P[Z | m])
    integrable_condExp integrable_condExp m
  have hs : (fun ω => P[Z | n] ω - P[Z | m] ω) = P[Z | n] - P[Z | m] := by
    funext ω
    exact (Pi.sub_apply _ _ _).symm
  rw [hs]
  exact hsub.trans (by
    filter_upwards [h1,h2] with ω h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, sub_self, Pi.zero_apply])

end SKUpper
