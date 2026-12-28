module
public import SKUpper.Statements.V.OrderedWindowFlankProjectionsV2
public import SKUpper.Leaves.V.OrderedWindowFlankFixedMark
public import SKUpper.Leaves.V.OrderedWindowPastFlankMeasurability

open MeasureTheory Set
open scoped Topology BigOperators

set_option maxHeartbeats 1500000

namespace SKUpperEarlierFlank

abbrev Ωd (D : SKUpper.Trial) := NullMeasurableSpace (SKUpper.Sample D) (SKUpper.physicalLaw D)

theorem norm_sq_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (hy : ∀ i, |y i| ≤ 1) :
    ‖y‖ ^ 2 ≤ n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hy i)
    _ = n := by simp

theorem disp_eq {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ‖(Real.sqrt n)⁻¹ • a - (Real.sqrt n)⁻¹ • b‖ ^ 2 =
      (‖a‖ ^ 2 - 2 * ∑ i, b i * a i + ‖b‖ ^ 2) / n := by
  rw [← smul_sub, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, div_eq_inv_mul]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply]
  ring

theorem disp_bound {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (ha : ∀ i, |a i| ≤ 1)
    (hb : ∀ i, |b i| ≤ 1) :
    |‖(Real.sqrt n)⁻¹ • a - (Real.sqrt n)⁻¹ • b‖ ^ 2| ≤ 4 := by
  have hA : ∀ c : EuclideanSpace ℝ (Fin n), (∀ i, |c i| ≤ 1) →
      ‖(Real.sqrt n)⁻¹ • c‖ ≤ 1 := by
    intro c hc
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hc' : ‖c‖ ≤ Real.sqrt n :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (norm_sq_le c hc))
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h | h
    · rw [← h]; simp
    · rw [inv_mul_le_iff₀ h, mul_one]; exact hc'
  rw [abs_of_nonneg (by positivity)]
  have h1 := norm_sub_le ((Real.sqrt n)⁻¹ • a) ((Real.sqrt n)⁻¹ • b)
  have h2 := hA a ha
  have h3 := hA b hb
  nlinarith [norm_nonneg ((Real.sqrt n)⁻¹ • a - (Real.sqrt n)⁻¹ • b)]

theorem integrable_of_abs_le {α : Type*} {mα : MeasurableSpace α} (ν : Measure α)
    [IsFiniteMeasure ν] (g : α → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ p, |g p| ≤ C) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC p)

theorem integrable_left_slice {Q Ω : Type*} [MeasurableSpace Q] [MeasurableSpace Ω]
    (π : Measure Q) [IsFiniteMeasure π] (f : Q × Ω → ℝ)
    (hf : Measurable f) (C : ℝ) (hb : ∀ p, |f p| ≤ C) (z : Ω) :
    Integrable (fun q => f (q, z)) π :=
  integrable_of_abs_le π _ (hf.comp (measurable_id.prodMk measurable_const))
    C (fun q => hb (q, z))

theorem average_const_sub {L : Type*} [MeasurableSpace L] (π : Measure L)
    [IsProbabilityMeasure π] (c : ℝ) (d e : L → ℝ)
    (hd : Integrable d π) (he : Integrable e π) :
    c - (∫ q, e q ∂π) - (∫ q, d q ∂π) =
      ∫ q, c - d q + -e q ∂π := by
  calc
    _ = (∫ q, c - d q ∂π) + ∫ q, -e q ∂π := by
      rw [integral_sub (integrable_const c) hd, integral_const, integral_neg]
      simp only [probReal_univ, one_smul]
      ring
    _ = _ := (integral_add ((integrable_const c).sub hd) he.neg).symm

theorem setIntegral_param_swap {Ω L : Type*} {mΩ : MeasurableSpace Ω} {mL : MeasurableSpace L}
    (μ : Measure Ω) [IsFiniteMeasure μ] (π : Measure L) [IsFiniteMeasure π]
    (f : L → Ω → ℝ) (hf : Measurable (fun p : L × Ω => f p.1 p.2)) (C : ℝ)
    (hC : ∀ q z, |f q z| ≤ C) (s : Set Ω) :
    ∫ z in s, (∫ q, f q z ∂π) ∂μ = ∫ q, (∫ z in s, f q z ∂μ) ∂π := by
  have hint : Integrable (Function.uncurry fun z q => f q z) ((μ.restrict s).prod π) :=
    integrable_of_abs_le _ _ (hf.comp measurable_swap) C (fun p => hC p.2 p.1)
  exact integral_integral_swap hint

theorem setIntegral_affine_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ) (a b : ℝ)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ z in s, (a * f z + b) ∂μ = ∫ z in s, (a * μ[f | m] z + b) ∂μ := by
  rw [integral_add ((hf.restrict (s := s)).const_mul a) (integrable_const b),
    integral_add (((integrable_condExp (m := m) (μ := μ) (f := f)).restrict (s := s)).const_mul a)
      (integrable_const b),
    integral_const_mul, integral_const_mul, setIntegral_condExp hm hf hs]

theorem ae_eq_condExp_param {Ω L : Type*} {m mΩ : MeasurableSpace Ω}
    {mL : MeasurableSpace L} (hm : m ≤ mΩ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (π : Measure L) [IsFiniteMeasure π] (f g : L → Ω → ℝ)
    (hf : Measurable (fun p : L × Ω => f p.1 p.2)) (Cf : ℝ)
    (hfb : ∀ q z, |f q z| ≤ Cf)
    (hg : Measurable (fun p : L × Ω => g p.1 p.2)) (Cg : ℝ)
    (hgb : ∀ q z, |g q z| ≤ Cg)
    (hG : Measurable[m] (fun z => ∫ q, g q z ∂π))
    (h : ∀ s, MeasurableSet[m] s →
      ∀ᵐ q ∂π, (∫ z in s, g q z ∂μ) = ∫ z in s, f q z ∂μ) :
    (fun z => ∫ q, g q z ∂π) =ᵐ[μ] μ[(fun z => ∫ q, f q z ∂π) | m] := by
  have hfi : Integrable (fun z => ∫ q, f q z ∂π) μ :=
    (integrable_of_abs_le (μ.prod π) _ (hf.comp measurable_swap) Cf
      (fun p => hfb p.2 p.1)).integral_prod_left
  have hgi : Integrable (fun z => ∫ q, g q z ∂π) μ :=
    (integrable_of_abs_le (μ.prod π) _ (hg.comp measurable_swap) Cg
      (fun p => hgb p.2 p.1)).integral_prod_left
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfi
    (fun _ _ _ => hgi.integrableOn) ?_ hG.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_param_swap μ π g hg Cg hgb s, setIntegral_param_swap μ π f hf Cf hfb s]
  exact integral_congr_ae (h s hs)

end SKUpperEarlierFlank

public theorem SKUpper.orderedWindowEarlierFlankProjectionV2_of_spinMomentsBrackets :
    SKUpper.SpinMomentsBracketsStatement → SKUpper.OrderedWindowEarlierFlankProjectionV2Statement := by
  intro h D hN _ hρ πminus πplus l hcore
  have hm := h.2.2.1 D hN hρ
  obtain ⟨F, hF, _, _, _, hMart, _, _⟩ := h.2.2.2 D hN hρ
  have hDistF : Measurable[F l]
      (fun z : SKUpperEarlierFlank.Ωd D => windowFlankDistance D πminus l z) := by
    rw [hF l]
    exact (orderedFlankPastMeasurable_of_spinMomentsBrackets h D hN hρ πminus πplus l hcore).2
  have hSuppMinus : ∀ᵐ q ∂(πminus : Measure Level), q ≤ l := by
    filter_upwards [(πminus : Measure Level).support_mem_ae] with q hq
    exact hcore.1 q hq
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let μ : Measure (SKUpperEarlierFlank.Ωd D) := (physicalLaw D).completion
  have : IsProbabilityMeasure μ :=
    ⟨(Measure.completion_apply (physicalLaw D) Set.univ).trans measure_univ⟩
  have hPP (f : Sample D → ℝ) : physicalProjection D l f = μ[f | F l] := by
    rw [hF l]
    rfl
  have hid : @Measurable (SKUpperEarlierFlank.Ωd D) (Sample D) _
      Prod.instMeasurableSpace (fun z => z) :=
    fun _ hs => MeasurableSet.nullMeasurableSet (μ := physicalLaw D) hs
  have hXb (q : Level) (z : SKUpperEarlierFlank.Ωd D) (i : Fin D.N) :
      |spinMean D q z.1 i| ≤ 1 :=
    QuantitativePaper.vectorMeasureSpinMean_component_bound _ _ _ _ q z.1 i
  have hScoreCE (q : Level) (hq : q ≤ l) :
      μ[(fun z : SKUpperEarlierFlank.Ωd D => spinScore D q z) | F l] =ᵐ[μ]
        fun z => (∑ i, spinMean D q z.1 i * spinMean D l z.1 i -
          ‖spinMean D q z.1‖ ^ 2 / 2) / D.N := by
    have hp := orderedFlankScoreProjection_of_spinMomentsBrackets h D hN hρ q l hq
    rw [hPP, ← Measure.ae_completion] at hp
    exact hp
  have hXjoint : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D => spinMean D p.1 p.2.1) :=
    (QuantitativePaper.measurable_vectorMeasureSpinMean_joint (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D)).comp (measurable_fst.prodMk (hid.comp measurable_snd))
  have hScoreJoint : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D => spinScore D p.1 p.2) :=
    (QuantitativePaper.measurable_vectorMeasureOverlapScore_joint (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D)).comp (measurable_fst.prodMk (hid.comp measurable_snd))
  have hXl : Measurable (fun z : SKUpperEarlierFlank.Ωd D => spinMean D l z.1) :=
    ((hMart.stronglyAdapted l).mono (F.le l)).measurable
  have hSm : Measurable (fun z : SKUpperEarlierFlank.Ωd D => selfOverlap D l z) :=
    (hXl.norm.pow_const 2).div_const _
  have hE : Measurable (expectedSelfOverlap D) := hm.2.1.measurable
  let one : Level := ⟨1, zero_le_one, le_rfl⟩
  have hEb : ∀ q : Level, |expectedSelfOverlap D q| ≤ expectedSelfOverlap D one := by
    intro q
    have h0q : (0 : Level) ≤ q := Subtype.coe_le_coe.mp (by simp [q.2.1])
    have hq1 : q ≤ one := Subtype.coe_le_coe.mp q.2.2
    have a1 := hm.2.1 h0q
    have a2 := hm.2.1 hq1
    rw [hm.2.2.1] at a1
    rw [abs_le]; constructor <;> linarith
  set CE := expectedSelfOverlap D one with hCE
  have hSb (q : Level) (z : SKUpperEarlierFlank.Ωd D) : |spinScore D q z| ≤ 2 := by
    have hbound := QuantitativePaper.vectorMeasureOverlapScore_bound
      D.profile.val D.β (oldTime D) (oldTimeBound D) q z
    exact hbound.trans (by norm_num)
  have hSOb (z : SKUpperEarlierFlank.Ωd D) : |selfOverlap D l z| ≤ 1 := by
    obtain ⟨hzero, hone⟩ := QuantitativeFollowup.vectorSelfOverlap_bounds (by omega : 0 < D.N)
      D.profile.val D.β (oldTime D) (oldTimeBound D) l z
    exact (abs_of_nonneg hzero).trans_le hone
  have hDispEq : ∀ (q : Level) (z : SKUpperEarlierFlank.Ωd D), windowDisplacement D l q z =
      (‖spinMean D l z.1‖ ^ 2 - 2 * ∑ i, spinMean D q z.1 i * spinMean D l z.1 i +
        ‖spinMean D q z.1‖ ^ 2) / D.N :=
    fun q z => SKUpperEarlierFlank.disp_eq _ _
  have hDispB : ∀ (q : Level) (z : SKUpperEarlierFlank.Ωd D), |windowDisplacement D l q z| ≤ 4 :=
    fun q z => SKUpperEarlierFlank.disp_bound _ _ (hXb l z) (hXb q z)
  have hSamplePart : Measurable
      (Prod.snd : Level × SKUpperEarlierFlank.Ωd D → SKUpperEarlierFlank.Ωd D) := measurable_snd
  have hExpectedPart : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D =>
      expectedSelfOverlap D p.1) :=
    hE.comp (measurable_fst : Measurable (Prod.fst : Level × SKUpperEarlierFlank.Ωd D → Level))
  have hDispJoint : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D =>
      windowDisplacement D l p.1 p.2) := by
    let scale : ℝ := (Real.sqrt (D.N : ℝ))⁻¹
    have hleft : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D => spinMean D l p.2.1) :=
      hXl.comp hSamplePart
    change Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D =>
      ‖scale • spinMean D l p.2.1 - scale • spinMean D p.1 p.2.1‖ ^ 2)
    exact ((hleft.const_smul scale).sub (hXjoint.const_smul scale)).norm.pow_const 2

  have hW : ∀ (π : Measure Level) (z : SKUpperEarlierFlank.Ωd D),
      windowScore D π z = ∫ q, (2 * spinScore D q z + -expectedSelfOverlap D q) ∂π := by
    intro π z; simp only [windowScore, sub_eq_add_neg]
  have hf1J : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D =>
      2 * spinScore D p.1 p.2 + -expectedSelfOverlap D p.1) :=
    (measurable_const.mul hScoreJoint).add hExpectedPart.neg
  have hf1B : ∀ (q : Level) (z : SKUpperEarlierFlank.Ωd D),
      |2 * spinScore D q z + -expectedSelfOverlap D q| ≤ 4 + CE := by
    intro q z
    have hs := hSb q z
    have he := hEb q
    calc |2 * spinScore D q z + -expectedSelfOverlap D q|
        ≤ |2 * spinScore D q z| + |-expectedSelfOverlap D q| := abs_add_le _ _
      _ ≤ 4 + CE := by rw [abs_mul, abs_neg, abs_two]; linarith
  let mM := ∫ q, expectedSelfOverlap D q ∂(πminus : Measure Level)
  have hf2J : Measurable (fun p : Level × SKUpperEarlierFlank.Ωd D =>
      selfOverlap D l p.2 - windowDisplacement D l p.1 p.2 + -expectedSelfOverlap D p.1) :=
    ((hSm.comp hSamplePart).sub hDispJoint).add hExpectedPart.neg
  have hf2B : ∀ (q : Level) (z : SKUpperEarlierFlank.Ωd D),
      |selfOverlap D l z - windowDisplacement D l q z + -expectedSelfOverlap D q| ≤
        1 + 4 + CE := by
    intro q z
    have a1 := hSOb z
    have a2 := hDispB q z
    have a3 := hEb q
    calc _ ≤ |selfOverlap D l z - windowDisplacement D l q z| +
          |-expectedSelfOverlap D q| := abs_add_le _ _
      _ ≤ |selfOverlap D l z| + |windowDisplacement D l q z| +
          |-expectedSelfOverlap D q| := by
            gcongr; exact abs_sub _ _
      _ ≤ 1 + 4 + CE := by rw [abs_neg]; linarith
  have hL : ∀ z : SKUpperEarlierFlank.Ωd D,
      selfOverlap D l z - mM - windowFlankDistance D πminus l z =
        ∫ q, (selfOverlap D l z - windowDisplacement D l q z + -expectedSelfOverlap D q)
          ∂(πminus : Measure Level) := by
    intro z
    have iD : Integrable (fun q => windowDisplacement D l q z) (πminus : Measure Level) :=
      SKUpperEarlierFlank.integrable_left_slice (Ω := SKUpperEarlierFlank.Ωd D)
        (πminus : Measure Level) (fun p => windowDisplacement D l p.1 p.2)
        hDispJoint 4 (fun p => hDispB p.1 p.2) z
    have iE : Integrable (fun q => expectedSelfOverlap D q) (πminus : Measure Level) :=
      SKUpperEarlierFlank.integrable_of_abs_le _ _ hE CE hEb
    exact SKUpperEarlierFlank.average_const_sub (πminus : Measure Level)
      (selfOverlap D l z) (fun q => windowDisplacement D l q z) (expectedSelfOverlap D) iD iE
  have hG : Measurable[F l] (fun z : SKUpperEarlierFlank.Ωd D =>
      selfOverlap D l z - mM - windowFlankDistance D πminus l z) := by
    let _ : MeasurableSpace (SKUpperEarlierFlank.Ωd D) := F l
    have hSelfF : Measurable[F l] (fun z : SKUpperEarlierFlank.Ωd D => selfOverlap D l z) :=
      ((hMart.stronglyAdapted l).measurable.norm.pow_const 2).div_const _
    exact (hSelfF.sub measurable_const).sub hDistF
  have hmain : (fun z : SKUpperEarlierFlank.Ωd D =>
      selfOverlap D l z - mM - windowFlankDistance D πminus l z) =ᵐ[μ]
        μ[(fun z : SKUpperEarlierFlank.Ωd D => windowScore D πminus z) | F l] := by
    rw [funext hL] at hG ⊢
    rw [funext (hW (πminus : Measure Level))]
    refine SKUpperEarlierFlank.ae_eq_condExp_param (F.le l) μ (πminus : Measure Level)
      (fun q z => 2 * spinScore D q z + -expectedSelfOverlap D q)
      (fun q z => selfOverlap D l z - windowDisplacement D l q z + -expectedSelfOverlap D q)
      hf1J _ hf1B hf2J _ hf2B hG ?_
    intro s hs
    filter_upwards [hSuppMinus] with q hq
    have hScoreMeas : Measurable (fun z : SKUpperEarlierFlank.Ωd D => spinScore D q z) :=
      (QuantitativePaper.measurable_vectorMeasureOverlapScore (n := D.N)
        D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp hid
    have hScoreInt : Integrable (fun z : SKUpperEarlierFlank.Ωd D => spinScore D q z) μ :=
      SKUpperEarlierFlank.integrable_of_abs_le μ _ hScoreMeas 2 (hSb q)
    rw [SKUpperEarlierFlank.setIntegral_affine_condExp (F.le l) μ _ hScoreInt 2 _ hs]
    symm
    apply setIntegral_congr_ae (F.le l s hs)
    filter_upwards [hScoreCE q hq] with z hz _
    rw [hz, hDispEq]
    change _ = ‖spinMean D l z.1‖ ^ 2 / (D.N : ℝ) - _ + _
    ring
  have hmain' : ∀ᵐ z ∂physicalLaw D,
      selfOverlap D l z - mM - windowFlankDistance D πminus l z =
        μ[(fun z : SKUpperEarlierFlank.Ωd D => windowScore D πminus z) | F l] z := by
    rw [← Measure.ae_completion]; exact hmain
  filter_upwards [hmain'] with z hz
  rw [hPP]
  change windowFlankDistance D πminus l z = selfOverlap D l z - mM -
    μ[(fun z : SKUpperEarlierFlank.Ωd D => windowScore D πminus z) | F l] z
  rw [← hz]
  ring
