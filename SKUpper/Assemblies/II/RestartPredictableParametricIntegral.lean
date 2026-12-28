module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SKUpper

private theorem oneIndicator_mul {Ω : Type} (S : Set Ω) (f : Ω → ℝ) :
    (S.indicator (fun _ => (1 : ℝ))) * f = S.indicator f := by
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

private theorem conditional_pairing_indicator {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {B : Set Ω} (hB : MeasurableSet[m] B) {f : Ω → ℝ}
    (hf : Integrable f P) (hfG : AEStronglyMeasurable[G] f P) :
    (∫ x in B, f x ∂P) = ∫ x, P[B.indicator (fun _ => (1 : ℝ)) | G] x * f x ∂P := by
  have hi : Integrable (B.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const _).indicator hB
  have hm : Integrable (B.indicator (fun _ => (1 : ℝ)) * f) P := by
    rw [oneIndicator_mul]
    exact hf.indicator hB
  calc
    _ = ∫ x, (B.indicator (fun _ => (1 : ℝ)) * f) x ∂P := by
      rw [oneIndicator_mul, integral_indicator hB]
    _ = ∫ x, P[B.indicator (fun _ => (1 : ℝ)) * f | G] x ∂P :=
      (integral_condExp hG).symm
    _ = _ := integral_congr_ae (condExp_mul_of_aestronglyMeasurable_right hfG hm hi)

theorem aeStronglyMeasurable_parametricIntegral {Ω A : Type} [m : MeasurableSpace Ω]
    [mA : MeasurableSpace A] (P : Measure Ω) (ν : Measure A)
    [IsFiniteMeasure P] [IsFiniteMeasure ν] {G : MeasurableSpace Ω} (hG : G ≤ m)
    (f : A × Ω → ℝ) (hf : @Measurable (A × Ω) ℝ (mA.prod m) inferInstance f)
    (K : ℝ) (hK : ∀ q, ‖f q‖ ≤ K)
    (hsec : ∀ᵐ t ∂ν, AEStronglyMeasurable[G] (fun x => f (t, x)) P) :
    AEStronglyMeasurable[G] (fun x => ∫ t, f (t, x) ∂ν) P := by
  let : MeasurableSpace Ω := m
  let u (x : Ω) := ∫ t, f (t, x) ∂ν
  have hfi (Q : Measure Ω) [IsFiniteMeasure Q] : Integrable f (ν.prod Q) :=
    (integrable_const K).mono' hf.aestronglyMeasurable (.of_forall hK)
  have hu : Integrable u P := (hfi P).integral_prod_right
  suffices he : u =ᵐ[P] P[u | G] by
    exact stronglyMeasurable_condExp.aestronglyMeasurable.congr he.symm
  refine hu.ae_eq_of_forall_setIntegral_eq _ _ integrable_condExp fun B hB _ => ?_
  let ψ := P[B.indicator (fun _ => (1 : ℝ)) | G]
  have hψ : StronglyMeasurable[G] ψ := stronglyMeasurable_condExp
  have hψm : Measurable ψ := (hψ.mono hG).measurable
  have hψbd : ∀ᵐ x ∂P, ‖ψ x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall fun x => by
      by_cases hx : x ∈ B <;> simp [hx])
  have hψprod : Integrable (fun q : A × Ω => ψ q.2 * f q) (ν.prod P) := by
    refine (integrable_const K).mono' ((hψm.comp measurable_snd).mul hf).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P)).ae hψbd] with q hq
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (by simpa using hK q)
  calc
    (∫ x in B, u x ∂P) = ∫ t, ∫ x in B, f (t, x) ∂P ∂ν := by
      dsimp only [u]
      exact (integral_integral_swap (f := fun (t : A) (x : Ω) => f (t, x))
        (hfi (P.restrict B))).symm
    _ = ∫ t, ∫ x, ψ x * f (t, x) ∂P ∂ν := by
      apply integral_congr_ae
      filter_upwards [hsec] with t ht
      exact conditional_pairing_indicator P hG hB
        ((integrable_const K).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
          (.of_forall fun x => hK (t, x))) ht
    _ = ∫ x, ψ x * u x ∂P := by
      rw [integral_integral_swap hψprod]
      simp_rw [u, integral_const_mul]
    _ = ∫ x, ψ x * P[u | G] x ∂P := by
      change (∫ x, (ψ * u) x ∂P) = _
      rw [← integral_condExp (μ := P) (m := G) (f := ψ * u) hG]
      exact integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hG hψ hu 1 hψbd)
    _ = ∫ x in B, P[u | G] x ∂P :=
      (conditional_pairing_indicator P hG hB integrable_condExp
        stronglyMeasurable_condExp.aestronglyMeasurable).symm

end SKUpper
