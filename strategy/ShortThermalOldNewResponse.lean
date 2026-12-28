module
public import ShortThermalCompactOldNew

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

theorem oldNewTrialLaw_probability (ht : 0 < D.ρ) (p q : Level) :
    IsProbabilityMeasure (oldNewTrialLaw D ht p q) :=
  spinLaw_probability _ _ _ _ _

def overlapRead (q : Level) (z : Sample D) : ℝ :=
  (1/(D.N:ℝ)) * ∑ i, spinComponent D i z * meanComponent D q i z

def selfRead (p : Level) (z : Sample D) : ℝ :=
  (1/(D.N:ℝ)) * ∑ i, (meanComponent D p i z)^2

theorem overlapRead_eq_inner (q : Level) (ω : Path.Point D) :
    overlapRead D q ω = ⟪Path.x D q ω,Path.spin D ω⟫_ℝ := by
  change _ = ⟪(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q ω.1,
    (Real.sqrt (D.N : ℝ))⁻¹ • spinVector ω.2⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [overlapRead, spinComponent, meanComponent, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, spinVector, one_div]

theorem selfRead_eq_inner (p : Level) (ω : Path.Point D) :
    selfRead D p ω = ⟪Path.x D p ω,Path.x D p ω⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq]
  change (1/(D.N:ℝ))*(∑ i, (spinMean D p ω.1 i)^2) =
    ‖(Real.sqrt (D.N:ℝ))⁻¹ • spinMean D p ω.1‖^2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq, one_div]

theorem overlapRead_measurable (q : Level) : Measurable (overlapRead D q) :=
  (Finset.measurable_sum _ fun i _ => (spinComponent_measurable D i).mul
    (meanComponent_measurable D q i)).const_mul _

theorem selfRead_measurable (q : Level) : Measurable (selfRead D q) :=
  (Finset.measurable_sum _ fun i _ => (meanComponent_measurable D q i).pow_const 2).const_mul _

private theorem readProduct_integrable {k : ℕ} (f : Fin k → Sample D → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, ‖f i z‖ ≤ 1) :
    Integrable (fun z => ∏ i, f i z) (physicalLaw D) :=
  Integrable.of_bound (Finset.measurable_prod _ fun i _ => hm i).aestronglyMeasurable 1 <|
    .of_forall fun z => by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i z)).trans_eq (Finset.prod_const_one)

private theorem finiteTwoProducts {ι : Type*} [Fintype ι] (c : ℝ) (f g h : ι → ℝ) :
    c*(∑ i, f i)*(c*(∑ j, g j)-c*(∑ j, h j)) =
      c^2*(∑ i, ∑ j, (f i*g j-f i*h j)) := by
  simp only [Finset.sum_sub_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  ring

set_option maxHeartbeats 850000 in
theorem oldNew_unweighted_products (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q) :
    (∫ σ, overlap D.N (oldNewOldSpin σ) (oldNewNewSpin σ) *
      (overlap D.N (oldNewOldSpin σ) (oldNewCSpin σ) - overlap D.N (oldNewDSpin σ) (oldNewCSpin σ))
      ∂oldNewTrialLaw D ht p q) =
    ∫ z, overlapRead D q z*(overlapRead D p z-selfRead D p z) ∂physicalLaw D := by
  let P := physicalLaw D
  let T := oldNewTrialLaw D ht p q
  let _ : IsProbabilityMeasure T := oldNewTrialLaw_probability D ht p q
  let _ := outcomeSingleton (S := Configuration D.N) oldNewShape
  let a := fun i (σ : OldNewOutcome D.N) => Paper.spinSign (oldNewOldSpin σ i)
  let b := fun i (σ : OldNewOutcome D.N) => Paper.spinSign (oldNewNewSpin σ i)
  let c := fun j (σ : OldNewOutcome D.N) => Paper.spinSign (oldNewCSpin σ j)
  let d := fun j (σ : OldNewOutcome D.N) => Paper.spinSign (oldNewDSpin σ j)
  let U := fun i j σ => a i σ*b i σ*a j σ*c j σ
  let V := fun i j σ => a i σ*b i σ*d j σ*c j σ
  let S₁ := fun i j z => spinComponent D i z * meanComponent D q i z *
    (spinComponent D j z*meanComponent D p j z)
  let S₂ := fun i j z => spinComponent D i z * meanComponent D q i z * (meanComponent D p j z)^2
  have hm₁ (i j : Fin D.N) : (∫ σ, U i j σ ∂T) = ∫ z, S₁ i j z ∂P := by
    have h := oldNewTrialLaw_monomial D ht hpq (fun σ => Paper.spinSign (σ i)*Paper.spinSign (σ j))
      (some i) none (some j) none
    simp only [optionalSpin, physicalOptionalMean, one_mul, mul_one] at h
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (h.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · change a i σ*b i σ*a j σ*c j σ = a i σ*a j σ*b i σ*c j σ
      ring
    · change meanComponent D p j z * meanComponent D q i z *
        (spinComponent D i z*spinComponent D j z) = _
      unfold S₁
      ring
  have hm₂ (i j : Fin D.N) : (∫ σ, V i j σ ∂T) = ∫ z, S₂ i j z ∂P := by
    have h := oldNewTrialLaw_monomial D ht hpq (fun σ => Paper.spinSign (σ i))
      (some i) none (some j) (some j)
    simp only [optionalSpin, physicalOptionalMean, one_mul] at h
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (h.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · change a i σ*b i σ*d j σ*c j σ = a i σ*b i σ*(c j σ*d j σ)
      ring
    · change (meanComponent D p j z * meanComponent D p j z) * meanComponent D q i z *
        spinComponent D i z = _
      unfold S₂
      ring
  have hi₁ (i j : Fin D.N) : Integrable (S₁ i j) P := by
    convert readProduct_integrable D
      (![spinComponent D i,meanComponent D q i,spinComponent D j,meanComponent D p j]) ?_ ?_ using 1
    · funext z; simp [S₁, Fin.prod_univ_succ]; ring
    · intro k; fin_cases k <;> exact (by first | exact spinComponent_measurable D _ | exact meanComponent_measurable D _ _)
    · intro k z; fin_cases k <;>
        exact (by first | exact spinComponent_abs_le D _ _ | exact meanComponent_abs_le D _ _ _)
  have hi₂ (i j : Fin D.N) : Integrable (S₂ i j) P := by
    convert readProduct_integrable D
      (![spinComponent D i,meanComponent D q i,meanComponent D p j,meanComponent D p j]) ?_ ?_ using 1
    · funext z; simp [S₂, Fin.prod_univ_succ, pow_two]; ring
    · intro k; fin_cases k <;> exact (by first | exact spinComponent_measurable D _ | exact meanComponent_measurable D _ _)
    · intro k z; fin_cases k <;>
        exact (by first | exact spinComponent_abs_le D _ _ | exact meanComponent_abs_le D _ _ _)
  have hImport : (∫ z, ∑ i, ∑ j, (U i j z - V i j z) ∂T) =
      ∫ z, ∑ i, ∑ j, (S₁ i j z - S₂ i j z) ∂P := by
    have hi (i : Fin D.N) :
        Integrable (fun z => ∑ j, (S₁ i j z - S₂ i j z)) P :=
      integrable_finsetSum _ fun j _ => (hi₁ i j).sub (hi₂ i j)
    rw [integral_finsetSum _ (fun i _ => (Integrable.of_finite : Integrable _ T)),
      integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    have hj (j : Fin D.N) : Integrable (fun z => S₁ i j z - S₂ i j z) P :=
      (hi₁ i j).sub (hi₂ i j)
    rw [integral_finsetSum _ (fun j _ => (Integrable.of_finite : Integrable _ T)),
      integral_finsetSum _ (fun j _ => hj j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_sub (hi₁ i j) (hi₂ i j), hm₁, hm₂]
  calc
    _ = (1/(D.N:ℝ))^2 * (∫ σ, ∑ i, ∑ j, (U i j σ - V i j σ) ∂T) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with σ
      unfold overlap
      rw [finiteTwoProducts]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change a i σ*b i σ*(a j σ*c j σ) - a i σ*b i σ*(d j σ*c j σ) = _
      unfold U V
      ring
    _ = (1/(D.N:ℝ))^2 * (∫ z, ∑ i, ∑ j, (S₁ i j z - S₂ i j z) ∂P) := by rw [hImport]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      unfold overlapRead selfRead
      rw [finiteTwoProducts]

theorem oldNew_observation_mean (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q) :
    (∫ σ, overlap D.N (oldNewOldSpin σ) (oldNewCSpin σ) -
      overlap D.N (oldNewDSpin σ) (oldNewCSpin σ) ∂oldNewTrialLaw D ht p q) =
      ∫ z, overlapRead D p z - selfRead D p z ∂physicalLaw D := by
  let P := physicalLaw D
  let T := oldNewTrialLaw D ht p q
  let _ : IsProbabilityMeasure T := oldNewTrialLaw_probability D ht p q
  let _ := outcomeSingleton (S := Configuration D.N) oldNewShape
  let U := fun (i : Fin D.N) (σ : OldNewOutcome D.N) =>
    Paper.spinSign (oldNewOldSpin σ i)*Paper.spinSign (oldNewCSpin σ i)
  let V := fun (i : Fin D.N) (σ : OldNewOutcome D.N) =>
    Paper.spinSign (oldNewDSpin σ i)*Paper.spinSign (oldNewCSpin σ i)
  let B₁ := fun i z => spinComponent D i z*meanComponent D p i z
  let B₂ := fun i z => (meanComponent D p i z)^2
  have hU (i : Fin D.N) : (∫ σ, U i σ ∂T) = ∫ z, B₁ i z ∂P := by
    have h := oldNewTrialLaw_monomial D ht hpq (fun σ => Paper.spinSign (σ i)) none none (some i) none
    simp only [optionalSpin, one_mul, mul_one, physicalOptionalMean] at h
    simpa only [U, B₁, spinComponent, mul_comm] using h
  have hV (i : Fin D.N) : (∫ σ, V i σ ∂T) = ∫ z, B₂ i z ∂P := by
    have h := oldNewTrialLaw_monomial D ht hpq (fun _ => 1) none none (some i) (some i)
    simp only [optionalSpin, one_mul, mul_one, physicalOptionalMean] at h
    simpa only [V, B₂, pow_two, mul_comm] using h
  have hi₁ (i : Fin D.N) : Integrable (B₁ i) P := by
    apply Integrable.of_bound ((spinComponent_measurable D i).mul
      (meanComponent_measurable D p i)).aestronglyMeasurable 1
    filter_upwards with z
    change ‖spinComponent D i z*meanComponent D p i z‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (spinComponent_abs_le D i z) (meanComponent_abs_le D p i z)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hi₂ (i : Fin D.N) : Integrable (B₂ i) P := by
    apply Integrable.of_bound ((meanComponent_measurable D p i).pow_const 2).aestronglyMeasurable 1
    filter_upwards with z
    change ‖(meanComponent D p i z)^2‖ ≤ 1
    rw [norm_pow, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (meanComponent_abs_le D p i z) 2).trans_eq (one_pow _)
  have he : (∫ σ, ∑ i, (U i σ - V i σ) ∂T) = ∫ z, ∑ i, (B₁ i z - B₂ i z) ∂P := by
    have hi (i : Fin D.N) : Integrable (fun z => B₁ i z - B₂ i z) P := (hi₁ i).sub (hi₂ i)
    rw [integral_finsetSum _ (fun _ _ => (Integrable.of_finite : Integrable _ T)),
      integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_sub (hi₁ i) (hi₂ i), hU, hV]
  unfold overlap overlapRead selfRead
  change (∫ σ, (1/(D.N:ℝ))*(∑ i, U i σ) - (1/(D.N:ℝ))*(∑ i, V i σ) ∂T) =
    ∫ z, (1/(D.N:ℝ))*(∑ i, B₁ i z) - (1/(D.N:ℝ))*(∑ i, B₂ i z) ∂P
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, integral_const_mul]
  rw [he]

theorem oldNew_sharedLeaf_payoff (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q) :
    (∫ σ, (overlap D.N (oldNewOldSpin σ) (oldNewNewSpin σ)-expectedSelfOverlap D q) *
      (overlap D.N (oldNewOldSpin σ) (oldNewCSpin σ) - overlap D.N (oldNewDSpin σ) (oldNewCSpin σ))
      ∂oldNewTrialLaw D ht p q) = laterOldNew D p q := by
  let T := oldNewTrialLaw D ht p q
  let P := physicalLaw D
  let X := fun σ => overlap D.N (oldNewOldSpin σ) (oldNewNewSpin σ)
  let F := fun σ => overlap D.N (oldNewOldSpin σ) (oldNewCSpin σ) - overlap D.N (oldNewDSpin σ) (oldNewCSpin σ)
  let c := expectedSelfOverlap D q
  let W := fun z => overlapRead D p z - selfRead D p z
  let _ : IsProbabilityMeasure T := oldNewTrialLaw_probability D ht p q
  let _ := outcomeSingleton (S := Configuration D.N) oldNewShape
  have hF : Integrable F T := Integrable.of_finite
  have hX : Integrable (fun σ => X σ*F σ) T := Integrable.of_finite
  have hR1 : ∀ r z, ‖overlapRead D r z‖ ≤ 1 := by
    intro r z
    rw [overlapRead_eq_inner D r (show Path.Point D from z)]
    exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul (Path.meanNorm D r z)
      (Path.spinNorm D z).le (norm_nonneg _) zero_le_one)).trans_eq (mul_one _)
  have hR2 : ∀ r z, ‖selfRead D r z‖ ≤ 1 := by
    intro r z
    rw [selfRead_eq_inner D r (show Path.Point D from z)]
    exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul (Path.meanNorm D r z)
      (Path.meanNorm D r z) (norm_nonneg _) zero_le_one)).trans_eq (mul_one _)
  have hW : Measurable W := (overlapRead_measurable D p).sub (selfRead_measurable D p)
  have hWi : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable 2 <| .of_forall fun z =>
    (norm_sub_le _ _).trans ((add_le_add (hR1 p z) (hR2 p z)).trans (by norm_num))
  have hUi : Integrable (fun z => overlapRead D q z * W z) P := hWi.bdd_mul
    (overlapRead_measurable D q).aestronglyMeasurable (.of_forall (hR1 q))
  have hRaw : (∫ σ, (X σ-c)*F σ ∂T) = ∫ z, (overlapRead D q z-c)*W z ∂P := by
    simp only [sub_mul]
    rw [integral_sub hX (hF.const_mul c), integral_sub hUi (hWi.const_mul c)]
    simp only [integral_const_mul]
    rw [oldNew_unweighted_products D ht hpq, oldNew_observation_mean D ht hpq]
  exact hRaw.trans ((integralCompletion P ((overlapRead_measurable D q).sub_const c |>.mul hW)).symm.trans (by
    unfold laterOldNew
    apply integral_congr_ae
    filter_upwards with ω
    change (overlapRead D q ω-c)*(overlapRead D p ω-selfRead D p ω) = _
    rw [overlapRead_eq_inner D q, overlapRead_eq_inner D p, selfRead_eq_inner D p, oldNewBranch_read]
    unfold longitudinalResidual direction Path.residual
    simp only [inner_sub_right]
    ring))

end
end SKSharp.Thermal
