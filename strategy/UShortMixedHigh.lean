module
public import UWindowEnvelope
public import PathBudget
public import UShortEnergyInterpolation

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem mixed_innovation_measurable {X : Type*} [MeasurableSpace X] (D : Trial)
    {u : X → Level} {z : X → Point D} (hu : Measurable u) (hz : Measurable z) :
    Measurable (fun a => innovation D (u a) (z a)) := by
  let F (a : X) : Level × Point D := (u a,z a)
  have hF : Measurable F := hu.prodMk hz
  change Measurable ((Function.uncurry (innovation D)) ∘ F)
  exact (innovation_meas D).comp hF

private theorem mixed_score_measurable {X : Type*} [MeasurableSpace X] (D : Trial)
    {u : X → Level} {z : X → Point D} (hu : Measurable u) (hz : Measurable z) (W : ℝ) :
    Measurable (fun a => Y D (u a) (z a)/W) := by
  let F (a : X) : Level × Point D := (u a,z a)
  have hF : Measurable F := hu.prodMk hz
  change Measurable (fun a => ((Function.uncurry (Y D)) ∘ F) a/W)
  exact ((Y_meas D).comp hF).div_const _

def weightedMixedMoment {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) (q t : T → Level) (W : ℝ) (j : ℕ) : ℝ :=
  ∫ z : T × Point D, innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^j ∂χ.prod (law D)

theorem mixedMoment_integrand {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) (W : ℝ) (j : ℕ) :
    let e := fun z : T × Point D => innovation D (q z.1) z.2
    let x := fun z : T × Point D => Y D (t z.1) z.2/W
    Measurable e ∧ Measurable x ∧ Integrable (fun z => e z*(x z)^j) (χ.prod (law D)) := by
  dsimp only
  let _ : IsProbabilityMeasure (law D) := by unfold Path.law; infer_instance
  let e := fun z : T × Point D => innovation D (q z.1) z.2
  let x := fun z : T × Point D => Y D (t z.1) z.2/W
  have he : Measurable e := mixed_innovation_measurable D (hq.comp measurable_fst) measurable_snd
  have hx : Measurable x := mixed_score_measurable D (ht.comp measurable_fst) measurable_snd W
  refine ⟨he,hx,?_⟩
  apply Integrable.of_bound (C:=4*(4/|W|)^j) (he.mul (hx.pow_const _)).aestronglyMeasurable
  refine .of_forall fun z => ?_
  change ‖innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^j‖ ≤ _
  rw [norm_mul,norm_pow,Real.norm_of_nonneg (innovation_nonneg D _ _),Real.norm_eq_abs,abs_div]
  exact mul_le_mul (innovation_le D _ _) (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Y_bound D _ _) (abs_nonneg _)) _) (by positivity) (by norm_num)

theorem weightedMixedMoment_iterated {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) (W : ℝ) (j : ℕ) :
    weightedMixedMoment D χ q t W j =
      ∫ ω, ∫ z, innovation D (q z) ω*(Y D (t z) ω/W)^j ∂χ ∂law D :=
  integral_prod_symm _ (mixedMoment_integrand D χ hq ht W j).2.2

set_option maxHeartbeats 1200000 in
theorem weighted_mixed_high {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {W : ℝ} (hW : 0 < W) (J : ℕ)
    {E L : ℝ} {U : Point D → ℝ}
    (hE : MomentBound (law D) 2 (collect χ q (innovation D)) E)
    (hU : MomentBound (law D) (4*J) U L)
    (hUdom : ∀ᵐ z ∂χ, ∀ ω, |Y D (t z) ω/W| ≤ U ω) :
    weightedMixedMoment D χ q t W (2*J) ≤ E*L^(2*J) := by
  let P := law D
  let _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  let e := collect χ q (innovation D)
  let f (ω : Point D) := ∫ z, innovation D (q z) ω*(Y D (t z) ω/W)^(2*J) ∂χ
  have he (ω : Point D) : 0 ≤ e ω := integral_nonneg fun z => innovation_nonneg D _ _
  have hU₂ : MomentBound P 2 (fun ω => U ω^(2*J)) (L^(2*J)) := by
    apply MomentBound.power
    convert hU using 1
    omega
  have hProd : MomentBound P 1 (fun ω => e ω*U ω^(2*J)) (E*L^(2*J)) :=
    MomentBound.mul hE hU₂
  have hPos (x : ℝ) : 0 ≤ x^(2*J) := (by rw [pow_mul]; positivity)
  have hPoint (ω : Point D) : f ω ≤ e ω*U ω^(2*J) := by
    unfold f e collect
    rw [← integral_mul_const]
    have hM : Measurable (fun z : T => innovation D (q z) ω) :=
      mixed_innovation_measurable D hq (show Measurable (fun _ : T => ω) from measurable_const)
    have hy : Measurable (fun z : T => Y D (t z) ω/W) := by
      exact mixed_score_measurable D ht (show Measurable (fun _ : T => ω) from measurable_const) W
    have hi : Integrable (fun z : T => innovation D (q z) ω*(Y D (t z) ω/W)^(2*J)) χ := by
      apply Integrable.of_bound (C:=4*(4/W)^(2*J)) (hM.mul (hy.pow_const _)).aestronglyMeasurable
      refine .of_forall fun z => ?_
      change ‖innovation D (q z) ω*(Y D (t z) ω/W)^(2*J)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (innovation_nonneg D _ _),norm_pow,Real.norm_eq_abs,abs_div,abs_of_pos hW]
      exact mul_le_mul (innovation_le D _ _) (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (Y_bound D _ _) hW.le) _) (by positivity) (by norm_num)
    have hI : Integrable (fun z : T => innovation D (q z) ω*U ω^(2*J)) χ :=
      (Integrable.of_bound hM.aestronglyMeasurable 4 (.of_forall fun z => by
        rw [Real.norm_of_nonneg (innovation_nonneg D _ _)]
        exact innovation_le D _ _)).mul_const _
    apply integral_mono_ae hi hI
    filter_upwards [hUdom] with z hz
    apply mul_le_mul_of_nonneg_left _ (innovation_nonneg D _ _)
    have h := pow_le_pow_left₀ (abs_nonneg _) (hz ω) (2*J)
    rwa [pow_mul,pow_mul,sq_abs,← pow_mul,← pow_mul] at h
  have hf : Integrable f P :=
    (mixedMoment_integrand D χ hq ht W (2*J)).2.2.integral_prod_right
  have hI := hProd.bounded.integrable le_top
  have hB : (∫ ω,e ω*U ω^(2*J) ∂P) ≤ E*L^(2*J) := by
    simpa only [abs_of_nonneg (mul_nonneg (he _) (hPos _)),pow_one] using hProd.bound
  rw [weightedMixedMoment_iterated D χ hq ht W (2*J)]
  exact (integral_mono hf hI hPoint).trans hB

theorem weighted_mixed_interpolate {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {W : ℝ} (hW : 0 < W) {J : ℕ} (hJ : 1 < J) :
    weightedMixedMoment D χ q t W 2 ≤
      (weightedMixedMoment D χ q t W 0)^(1-1/(J:ℝ))*
        (weightedMixedMoment D χ q t W (2*J))^(1/(J:ℝ)) := by
  let _ : IsProbabilityMeasure (law D) := by unfold Path.law; infer_instance
  obtain ⟨he,hx,_⟩ := mixedMoment_integrand D χ hq ht W 2
  have hX (z : T×Point D) : |Y D (t z.1) z.2/W| ≤ 4/W := by
    rw [abs_div,abs_of_pos hW]
    exact div_le_div_of_nonneg_right (Y_bound D _ _) hW.le
  have h := weighted_power_interpolation (χ.prod (law D)) J hJ he hx
    (fun z => innovation_nonneg D (q z.1) z.2) (fun z => innovation_le D (q z.1) z.2) hX
  simpa only [weightedMixedMoment,pow_zero,mul_one] using h

end
end SKSharp.UpperFlank
