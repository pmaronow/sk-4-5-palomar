module
public import Mathlib

@[expose] public section

open MeasureTheory Set

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency true in
theorem survivor_variance_ledger {L : Type*} [MeasurableSpace L]
    {ρ H : ℝ} (hρ : 0 < ρ)
    (η : Measure L) [IsFiniteMeasure η] (π : Measure (L × L)) [IsFiniteMeasure π]
    (hEarlier : π.map Prod.snd ≤ η) {w : L → ℝ} (hw : Measurable w)
    (hWeight : ∀ᵐ z ∂π, ρ/2 ≤ w z.2 ∧ w z.2 ≤ 2*ρ ∧ |w z.1| ≤ 2*ρ)
    (V T U : L → ℝ) (cov : L → L → ℝ)
    (hV : ∀ q, 0 ≤ V q) (hTherm : ∀ q, 0 ≤ T q) (hTail : ∀ q, 0 ≤ U q)
    (hVI : Integrable V η) (hTI : Integrable T η) (hUI : Integrable U η)
    (hCo : Measurable (fun z : L × L => cov z.1 z.2)) (hCov : ∀ p q, |cov p q| ≤ 2*H)
    (hVarCov : ∀ q, V q ≤ cov q q+2*T q+2*U q) (hVarClip : ∀ q, V q ≤ H^2+U q) :
    let omitted := η-π.map Prod.snd
    ρ/2*(∫ q, V q ∂η) ≤
      (∫ z, w z.2*cov z.2 z.2-w z.1*cov z.1 z.2 ∂π) +
      |∫ z, w z.1*cov z.1 z.2 ∂π| + 4*ρ*(∫ q, T q ∂η) +
      5*ρ*(∫ q, U q ∂η) + ρ/2*H^2*omitted.real univ := by
  let earlier := π.map Prod.snd
  let omitted := η-earlier
  let C (q : L) := w q*cov q q
  let O (z : L × L) := w z.1*cov z.1 z.2
  have hEfin : IsFiniteMeasure earlier := isFiniteMeasure_of_le η hEarlier
  have hOfin : IsFiniteMeasure omitted := isFiniteMeasure_of_le η Measure.sub_le
  have hVIe : Integrable V earlier := hVI.mono_measure hEarlier
  have hVIo : Integrable V omitted := hVI.mono_measure Measure.sub_le
  have hDiag : Measurable (fun q : L => (q,q)) := measurable_id.prodMk measurable_id
  have hCoDiag : Measurable (fun q : L => cov q q) := hCo.comp hDiag
  have hC : Measurable C := hw.mul hCoDiag
  have hWeight₁ : Measurable (fun z : L × L => w z.1) := hw.comp measurable_fst
  have hO : Measurable O := hWeight₁.mul hCo
  have hEarlierWeight : ∀ᵐ q ∂earlier, ρ/2 ≤ w q ∧ w q ≤ 2*ρ := by
    exact (ae_map_iff measurable_snd.aemeasurable
      ((measurableSet_le measurable_const hw).inter (measurableSet_le hw measurable_const))).mpr
      (hWeight.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hCI : Integrable C earlier := by
    refine Integrable.of_bound hC.aestronglyMeasurable ((2*ρ)*(2*H)) ?_
    filter_upwards [hEarlierWeight] with q hq
    unfold C
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul ((abs_of_nonneg ((half_pos hρ).le.trans hq.1)).trans_le hq.2)
      (hCov q q) (abs_nonneg _) (by positivity)
  have hOI : Integrable O π := by
    refine Integrable.of_bound hO.aestronglyMeasurable ((2*ρ)*(2*H)) ?_
    filter_upwards [hWeight] with z hz
    unfold O
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hz.2.2 (hCov z.1 z.2) (abs_nonneg _) (by positivity)
  have hCπ : Integrable (fun z : L × L => C z.2) π := hCI.comp_measurable measurable_snd
  have hDπ : (∫ q, C q ∂earlier) = (∫ z, w z.2*cov z.2 z.2-O z ∂π)+(∫ z, O z ∂π) := by
    rw [integral_map measurable_snd.aemeasurable hC.aestronglyMeasurable]
    change _ = (∫ z, C z.2-O z ∂π)+_
    rw [integral_sub hCπ hOI,sub_add_cancel]
  have hMain₀ : ρ/2*(∫ q, V q ∂earlier) ≤
      (∫ q, C q ∂earlier)+4*ρ*(∫ q, T q ∂earlier)+4*ρ*(∫ q, U q ∂earlier) := by
    have hTE : Integrable (fun q => 4*ρ*T q) earlier := (hTI.mono_measure hEarlier).const_mul _
    have hUE : Integrable (fun q => 4*ρ*U q) earlier := (hUI.mono_measure hEarlier).const_mul _
    have hCE : Integrable (fun q => C q+4*ρ*T q) earlier := hCI.add hTE
    have hSum : Integrable (fun q => C q+4*ρ*T q+4*ρ*U q) earlier := hCE.add hUE
    calc
      _ = ∫ q, ρ/2*V q ∂earlier := (integral_const_mul _ V).symm
      _ ≤ ∫ q, C q+4*ρ*T q+4*ρ*U q ∂earlier := by
        apply integral_mono_ae (hVIe.const_mul _) hSum
        filter_upwards [hEarlierWeight] with q hq
        have h1 := mul_le_mul_of_nonneg_right hq.1 (hV q)
        have h2 := mul_le_mul_of_nonneg_left (hVarCov q) ((half_pos hρ).le.trans hq.1)
        have h3 := mul_le_mul_of_nonneg_right hq.2 (hTherm q)
        have h4 := mul_le_mul_of_nonneg_right hq.2 (hTail q)
        change ρ/2*V q ≤ w q * cov q q + (4*ρ)*(T q)+(4*ρ)*(U q)
        linarith only [h1,h2,h3,h4]
      _ = _ := by rw [integral_add hCE hUE,integral_add hCI hTE,integral_const_mul,integral_const_mul]
  have hRest : ∫ q, V q ∂omitted ≤ H^2*omitted.real univ + ∫ q, U q ∂η := by
    have hUo : Integrable U omitted := hUI.mono_measure Measure.sub_le
    have hConst : Integrable (fun _ : L => H^2) omitted := integrable_const _
    have hSum : Integrable (fun q : L => H^2+U q) omitted := hConst.add hUo
    calc
      _ ≤ ∫ q, H^2+U q ∂omitted := integral_mono hVIo hSum hVarClip
      _ = H^2*omitted.real univ + ∫ q, U q ∂omitted := by
        rw [integral_add hConst hUo,integral_const,smul_eq_mul,mul_comm (omitted.real univ)]
      _ ≤ _ := add_le_add_right (integral_mono_measure Measure.sub_le (.of_forall hTail) hUI) _
  have hAdd : earlier+omitted = η := by rw [add_comm,Measure.sub_add_cancel_of_le hEarlier]
  have hSum : (∫ q, V q ∂η) = (∫ q, V q ∂earlier)+(∫ q, V q ∂omitted) := by
    rw [← hAdd,integral_add_measure hVIe hVIo]
  have hTE := mul_le_mul_of_nonneg_left (integral_mono_measure hEarlier (.of_forall hTherm) hTI)
    (by positivity : 0 ≤ 4*ρ)
  have hUE := mul_le_mul_of_nonneg_left (integral_mono_measure hEarlier (.of_forall hTail) hUI)
    (by positivity : 0 ≤ 4*ρ)
  have hUE₀ : 0 ≤ ρ*(∫ q, U q ∂η) := mul_nonneg hρ.le (integral_nonneg hTail)
  change ρ/2*(∫ q, V q ∂η) ≤ (∫ z, C z.2-O z ∂π) +
    |∫ z, O z ∂π| + 4*ρ*(∫ q, T q ∂η)+5*ρ*(∫ q, U q ∂η)+ρ/2*H^2*omitted.real univ
  rw [hSum,mul_add]
  rw [hDπ] at hMain₀
  linarith only [hMain₀,hTE,hUE,hUE₀,mul_le_mul_of_nonneg_left hRest (half_pos hρ).le,le_abs_self (∫ z, O z ∂π)]

end
end SKSharp.UpperFlank
