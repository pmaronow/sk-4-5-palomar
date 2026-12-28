module
public import SKUpper.Statements.II.IntegratedFourth

open MeasureTheory QuantitativeFollowup QuantitativePaper SKUpper

private theorem abs_sub_le_two {x y : ℝ} (hx : |x| ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) : |x - y| ≤ 2 := by
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem cubicIntegral_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ x, |f x| ≤ 2) :
    0 ≤ (∫ x, |f x| ^ (3 : ℕ) ∂μ) ∧ (∫ x, |f x| ^ (3 : ℕ) ∂μ) ≤ 8 := by
  have hnonneg : 0 ≤ (∫ x, |f x| ^ (3 : ℕ) ∂μ) :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hbound : ∀ᵐ x ∂μ, ‖|f x| ^ (3 : ℕ)‖ ≤ 8 :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      calc
        _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (hf x) _
        _ = 8 := by norm_num
  refine ⟨hnonneg, ?_⟩
  simpa only [Real.norm_of_nonneg hnonneg, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hbound

private theorem momentPower_three_bounds (D : Trial) (q : Level) (test : MomentTest) :
    0 ≤ momentPower D q test 3 ∧ momentPower D q test 3 ≤ 8 := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hm : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hs (z : Sample D) : 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
    vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  cases test <;> simp only [momentPower]
  case overlap =>
    apply cubicIntegral_bounds (replicaLaw D q)
    intro z
    exact abs_sub_le_two (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2) hm
  case self =>
    apply cubicIntegral_bounds (physicalLaw D)
    intro z
    exact abs_sub_le_two (by simpa only [abs_of_nonneg (hs z).1] using (hs z).2) hm
  case thermal =>
    apply cubicIntegral_bounds (replicaLaw D q)
    intro z
    exact abs_sub_le_two (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2) (hs z.1)

private theorem integral_rpow_le_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} {C a : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C) (ha₀ : 0 < a) (ha₁ : a < 1) :
    (∫ x, f x ^ a ∂μ) ≤
      μ.real Set.univ ^ (1 - a) * (∫ x, f x ∂μ) ^ a := by
  by_cases h : Integrable (fun x => f x ^ a) μ
  · have hg (x : Ω) : 0 ≤ f x ^ a := Real.rpow_nonneg (hf x).1 _
    have hLp : MemLp (fun x => f x ^ a) (ENNReal.ofReal (a⁻¹)) μ :=
      MemLp.of_bound h.aestronglyMeasurable (C ^ a)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (hg x)]
          exact Real.rpow_le_rpow (hf x).1 (hf x).2 ha₀.le)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
      (Real.HolderConjugate.one_sub_inv_inv ha₀ ha₁)
      (f := fun _ : Ω => (1 : ℝ))
      (Filter.Eventually.of_forall fun _ => zero_le_one)
      (Filter.Eventually.of_forall hg) (memLp_const (1 : ℝ)) hLp
    have hpow (x : Ω) : (f x ^ a) ^ (a⁻¹) = f x := by
      rw [← Real.rpow_mul (hf x).1, mul_inv_cancel₀ ha₀.ne', Real.rpow_one]
    simpa only [one_mul, mul_one, one_div, inv_inv, hpow, Real.one_rpow, integral_const,
      smul_eq_mul] using hholder
  ·
    rw [integral_undef h]
    exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun x => (hf x).1) _)

public theorem SKUpper.W.K_5_5c_creation_0e50256c54a7.main :
    SKUpper.IntegratedFourthCreationStatement := by
  intro D _ _ test j i hi
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have ha₀ : 0 < (i : ℝ) / 3 := by rcases hi with rfl | rfl <;> norm_num
  have ha₁ : (i : ℝ) / 3 < 1 := by rcases hi with rfl | rfl <;> norm_num
  exact integral_rpow_le_of_bounded ((freeMeasure D).restrict (cdfBand D j))
    (fun q => momentPower_three_bounds D q test) ha₀ ha₁
