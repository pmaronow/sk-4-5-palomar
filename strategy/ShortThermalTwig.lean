module
public import ShortThermalParallel
public import ShortThermalEarlyRead
public import ShortThermalPayoffTransport
public import ShortThermalLaterRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat.CompactShape
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

set_option maxHeartbeats 900000 in
theorem twig_raw_payoff (D : Trial) (ht : 0 < D.ρ) {p t q : Level}
    (hpt : p ≤ t) (htq : t ≤ q) :
    (∫ σ, (overlap D.N (parallelAnchor σ) (parallelNewU σ)-expectedSelfOverlap D q) *
      (overlap D.N (parallelNewQ σ) (parallelC σ) - overlap D.N (parallelD σ) (parallelC σ))
        ∂parallelTrialLaw D ht p t q) =
      ∫ z, (overlapRead D q z-expectedSelfOverlap D q) *
        (crossMeanRead D p t z-selfRead D p z) ∂physicalLaw D := by
  let T := parallelTrialLaw D ht p t q
  let P := physicalLaw D
  let _ : IsProbabilityMeasure T := leafSpineLaw_probability D ht 0 [2] [1] [3,4,5] p t q
  let _ := outcomeSingleton (S := Configuration D.N) parallelShape
  let U := fun i z => spinComponent D i z * meanComponent D q i z
  let V₁ := fun j z => meanComponent D p j z*meanComponent D t j z
  let V₂ := fun j z => meanComponent D p j z*meanComponent D p j z
  have hMean₁ (k) : (∫ σ, spinProduct parallelNewQ parallelC k σ ∂T) = ∫ z, V₁ k z ∂P := by
    simpa only [spinProduct, V₁, optionalSpin, physicalOptionalMean, one_mul, mul_one, mul_comm] using
      parallelTrialLaw_monomial D ht hpt htq (fun _ => 1) (some k) none none (some k) none
  have hMean₂ (k) : (∫ σ, spinProduct parallelD parallelC k σ ∂T) = ∫ z, V₂ k z ∂P := by
    simpa only [spinProduct, V₂, optionalSpin, physicalOptionalMean, one_mul, mul_one, mul_comm] using
      parallelTrialLaw_monomial D ht hpt htq (fun _ => 1) none none none (some k) (some k)
  have hPair₁ (i k) :
      (∫ σ, spinProduct parallelAnchor parallelNewU i σ*spinProduct parallelNewQ parallelC k σ ∂T) =
        ∫ z, U i z*V₁ k z ∂P := by
    have H := parallelTrialLaw_monomial D ht hpt htq (fun σ => Paper.spinSign (σ i))
      (some k) (some i) none (some k) none
    simp only [optionalSpin, physicalOptionalMean, mul_one] at H
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (H.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · unfold spinProduct; ring
    · unfold U V₁ spinComponent; ring
  have hPair₂ (i k) :
      (∫ σ, spinProduct parallelAnchor parallelNewU i σ*spinProduct parallelD parallelC k σ ∂T) =
        ∫ z, U i z*V₂ k z ∂P := by
    have H := parallelTrialLaw_monomial D ht hpt htq (fun σ => Paper.spinSign (σ i))
      none (some i) none (some k) (some k)
    simp only [optionalSpin, physicalOptionalMean, mul_one] at H
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (H.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · unfold spinProduct; ring
    · unfold U V₂ spinComponent; ring
  have transport := overlap_payoff_transport (expectedSelfOverlap D q)
    parallelAnchor parallelNewU parallelNewQ parallelC parallelD U V₁ V₂
    (fun i => (spinComponent_measurable D i).mul (meanComponent_measurable D q i))
    (fun k => (meanComponent_measurable D p k).mul (meanComponent_measurable D t k))
    (fun k => (meanComponent_measurable D p k).mul (meanComponent_measurable D p k))
    (fun i => spinProduct_abs_le_one (spinComponent_abs_le D i) (meanComponent_abs_le D q i))
    (fun k => spinProduct_abs_le_one (meanComponent_abs_le D p k) (meanComponent_abs_le D t k))
    (fun k => spinProduct_abs_le_one (meanComponent_abs_le D p k) (meanComponent_abs_le D p k))
    hMean₁ hMean₂ hPair₁ hPair₂
  exact transport.trans <| integral_congr_ae (.of_forall fun z => by
    simp only [U,V₁,V₂,overlapRead,crossMeanRead,selfRead,pow_two])

theorem twig_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p t q : Level}
    (hpt : p ≤ t) (htq : t ≤ q) :
    (∫ σ, (overlap D.N (parallelAnchor σ) (parallelNewU σ)-expectedSelfOverlap D q) *
      (overlap D.N (parallelNewQ σ) (parallelC σ) - overlap D.N (parallelD σ) (parallelC σ))
        ∂parallelTrialLaw D ht p t q) = laterTwig D p t q := by
  rw [twig_raw_payoff D ht hpt htq]
  have hm : Measurable (fun z => (overlapRead D q z-expectedSelfOverlap D q) *
        (crossMeanRead D p t z-selfRead D p z)) :=
    ((overlapRead_measurable D q).sub_const _).mul
      ((crossMeanRead_measurable D p t).sub (selfRead_measurable D p))
  rw [← integralCompletion (physicalLaw D) hm]
  let P := Path.law D
  let Z := P[longitudinalResidual D p | Path.past D t]
  let X := longitudinalResidual D q
  have hz : (fun ω : Path.Point D => crossMeanRead D p t ω - selfRead D p ω) =ᵐ[P] Z := by
    filter_upwards [parallelBranch_read hN ht hpt] with ω hω
    change ⟪Path.x D p ω,Path.x D t ω⟫_ℝ - expectedSelfOverlap D p =
      centeredSelf D p ω+Z ω at hω
    rw [centeredSelf_eq_inner] at hω
    rw [crossMeanRead_eq_inner D p t, selfRead_eq_inner D p]
    linarith only [hω]
  have h1 (ω : Path.Point D) :
      overlapRead D q ω-expectedSelfOverlap D q = centeredSelf D q ω + X ω := by
    rw [overlapRead_eq_inner D q, oldNewBranch_read D q, planted_eq_residual D q]
    change centeredSelf D q ω + 2*X ω-X ω = _
    ring
  calc
    _ = ∫ ω, Z ω*(centeredSelf D q ω+X ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [hz] with ω hω
      rw [h1, hω, mul_comm]
    _ = ∫ ω, Z ω*centeredSelf D q ω ∂P := by
      have hZm : StronglyMeasurable[Path.past D q] Z :=
        stronglyMeasurable_condExp.mono (Path.pastMono D htq)
      have hZi : MemLp Z 2 P := (directionMemLp hN ht p p 2).condExp (by norm_num)
      have hx : MemLp X 2 P := directionMemLp hN ht q q 2
      have hBs : Integrable (fun ω => Z ω*centeredSelf D q ω) P :=
        hZi.integrable_mul (centeredSelf_memLp D q 2)
      have hXs : Integrable (fun ω => Z ω*X ω) P := hZi.integrable_mul hx
      have h0 : (∫ ω, Z ω*X ω ∂P) = 0 := longitudinal_pair_adapted_zero hN ht hZm hZi
      simp_rw [mul_add]
      rw [integral_add hBs hXs, h0, add_zero]
    _ = _ := commonTwig_read hN ht htq

theorem coincidentParallel_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q : Level} (hpq : p ≤ q) :
    (∫ σ, (overlap D.N (parallelNewQ σ) (parallelNewU σ)-expectedSelfOverlap D q) *
      (overlap D.N (parallelAnchor σ) (parallelC σ) - overlap D.N (parallelD σ) (parallelC σ))
        ∂parallelTrialLaw D ht p q q) = centeredCovariance D p q := by
  rw [parallel_sharedLeaf_payoff D hN ht hpq le_rfl]
  unfold centeredCovariance
  apply integral_congr_ae
  filter_upwards [longitudinal_projection_zero hN ht q] with ω hω
  change (Path.law D)[longitudinalResidual D q | Path.past D q] ω = 0 at hω
  rw [hω, add_zero]

end
end SKSharp.Thermal
