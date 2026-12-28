module
public import SKUpper.Statements.V.OrderedWindowFlankProjectionsV2
public import SKUpper.Leaves.V.OrderedWindowFlankFixedMark

open MeasureTheory Set
open scoped Topology BigOperators

namespace SKUpper

private abbrev CompletedFlankSample (D : Trial) := NullMeasurableSpace (Sample D) (physicalLaw D)

private theorem integrableOfAbsBound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb z)

private theorem averageConditionalLowerBound {Ω Q : Type*}
    {m mΩ : MeasurableSpace Ω} [MeasurableSpace Q] (hm : m ≤ mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Q) [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (hf : StronglyMeasurable[m] f) (hfi : Integrable f P)
    (g : Q × Ω → ℝ) (hg : Measurable g) (C : ℝ) (hb : ∀ p, |g p| ≤ C)
    (e : Q → ℝ) (he : Integrable e ν)
    (hcomparison : ∀ s, MeasurableSet[m] s →
      ∀ᵐ q ∂ν, ∫ z in s, f z ∂P ≤ ∫ z in s, g (q, z) ∂P) :
    f ≤ᵐ[P] fun z => (∫ q, e q ∂ν) +
      P[fun z => ∫ q, (g (q, z) - e q) ∂ν | m] z := by
  let a := ∫ q, e q ∂ν
  let H : Ω → ℝ := fun z => ∫ q, g (q, z) ∂ν
  let W : Ω → ℝ := fun z => ∫ q, (g (q, z) - e q) ∂ν
  have hH : Integrable H P :=
    (integrableOfAbsBound (P.prod ν) (hg.comp measurable_swap) (fun p => hb (p.2, p.1))).integral_prod_left
  have hW : W = fun z => H z - a := by
    funext z
    exact integral_sub (integrableOfAbsBound ν (hg.comp (measurable_id.prodMk measurable_const))
      (fun q => hb (q, z))) he
  have hWi : Integrable W P := hW.symm ▸ hH.sub (integrable_const a)
  let b : Ω → ℝ := fun z => a + P[W | m] z
  have hbs : StronglyMeasurable[m] b := stronglyMeasurable_const.add stronglyMeasurable_condExp
  have hbi : Integrable b P := (integrable_const a).add integrable_condExp
  have htest (s : Set Ω) (hs : MeasurableSet[m] s) :
      ∫ z in s, f z ∂P ≤ ∫ z in s, b z ∂P := by
    have hsame : ∫ z in s, b z ∂P = ∫ z in s, H z ∂P := by
      change ∫ z in s, (a + P[W | m] z) ∂P = _
      rw [integral_add (integrable_const a) integrable_condExp.integrableOn,
        setIntegral_condExp hm hWi hs]
      rw [← integral_add (integrable_const a) hWi.integrableOn]
      exact integral_congr_ae (ae_of_all _ fun z => by change a + W z = H z; rw [hW]; ring)
    rw [hsame]
    have hprod : Integrable (fun p : Q × Ω => g p) (ν.prod (P.restrict s)) :=
      integrableOfAbsBound _ hg hb
    have hswap : ∫ z in s, H z ∂P = ∫ q, (∫ z in s, g (q,z) ∂P) ∂ν :=
      (integral_integral_swap hprod).symm
    rw [hswap]
    have hconst : ∫ _q, (∫ z in s, f z ∂P) ∂ν = ∫ z in s, f z ∂P := by simp
    rw [← hconst]
    exact integral_mono_ae (integrable_const _) hprod.integral_prod_left (hcomparison s hs)
  have htrim : f ≤ᵐ[P.trim hm] b := by
    refine ae_le_of_forall_setIntegral_le (hfi.trim hm hf) (hbi.trim hm hbs) ?_
    intro s hs _
    rw [← setIntegral_trim hm hf hs, ← setIntegral_trim hm hbs hs]
    exact htest s hs
  exact ae_le_of_ae_le_trim htrim

private theorem spinMeanNormSqLe (D : Trial) (q : Level) (z : Sample D) :
    ‖spinMean D q z.1‖ ^ 2 ≤ D.N := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin D.N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (QuantitativePaper.vectorMeasureSpinMean_component_bound _ _ _ _ q z.1 i)
    _ = D.N := by simp

private theorem twoSpinScoreBound (D : Trial) (q : Level) (z : Sample D)
    (hN : (0 : ℝ) < D.N) : |2 * spinScore D q z| ≤ 4 := by
  change |2 * ((∑ i, spinMean D q z.1 i * Paper.spinSign (z.2 i) -
    ‖spinMean D q z.1‖ ^ 2 / 2) / (D.N : ℝ))| ≤ 4
  have hs : |∑ i, spinMean D q z.1 i * Paper.spinSign (z.2 i)| ≤ D.N := by
    calc
      _ ≤ ∑ i, |spinMean D q z.1 i * Paper.spinSign (z.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin D.N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, Paper.abs_spinSign, mul_one]
        exact QuantitativePaper.vectorMeasureSpinMean_component_bound _ _ _ _ q z.1 i
      _ = D.N := by simp
  rw [abs_mul, abs_two, abs_div, abs_of_pos hN]
  calc
    _ ≤ 2 * ((|∑ i, spinMean D q z.1 i * Paper.spinSign (z.2 i)| +
        ‖spinMean D q z.1‖ ^ 2 / 2) / (D.N : ℝ)) := by
      gcongr
      have hb := abs_sub (∑ i, spinMean D q z.1 i * Paper.spinSign (z.2 i)) (‖spinMean D q z.1‖ ^ 2 / 2)
      rw [abs_of_nonneg (show 0 ≤ ‖spinMean D q z.1‖ ^ 2 / 2 by positivity)] at hb
      exact hb
    _ ≤ 2 * (((D.N : ℝ) + (D.N : ℝ) / 2) / (D.N : ℝ)) := by gcongr; exact spinMeanNormSqLe D q z
    _ ≤ 4 := by field_simp; linarith

set_option maxHeartbeats 800000 in
public theorem orderedWindowLaterFlankProjectionV2_of_deps :
    SpinMomentsBracketsStatement → OrderedWindowLaterFlankProjectionV2Statement := by
  intro h D hN _ hρ πminus πplus l hcore
  obtain ⟨F, hF, _, _, _, hMart, _, _⟩ := h.2.2.2 D hN hρ
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let P : Measure (CompletedFlankSample D) := (physicalLaw D).completion
  have : IsProbabilityMeasure P :=
    ⟨(Measure.completion_apply (physicalLaw D) Set.univ).trans measure_univ⟩
  have hProjection (q : Level) (f : Sample D → ℝ) : physicalProjection D q f = P[f | F q] := by
    rw [hF q]; rfl
  have hid : @Measurable (CompletedFlankSample D) (Sample D) inferInstance Prod.instMeasurableSpace (fun z => z) :=
    fun s hs => MeasurableSet.nullMeasurableSet (μ := physicalLaw D) hs
  have hscore : Measurable (fun p : Level × CompletedFlankSample D => spinScore D p.1 p.2) :=
    (QuantitativePaper.measurable_vectorMeasureOverlapScore_joint (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D)).comp (measurable_fst.prodMk (hid.comp measurable_snd))
  have hN' : (0 : ℝ) < D.N := by exact_mod_cast (by omega : 0 < D.N)
  have hself : StronglyMeasurable[F l] (fun z : CompletedFlankSample D => selfOverlap D l z) := by
    let _ : MeasurableSpace (CompletedFlankSample D) := F l
    exact ((hMart.stronglyAdapted l).measurable.norm.pow_const 2 |>.div_const _).stronglyMeasurable
  have hselfInt : Integrable (fun z : CompletedFlankSample D => selfOverlap D l z) P := by
    apply integrableOfAbsBound P (hself.mono (F.le l)).measurable (C := 1)
    intro z
    change |‖spinMean D l z.1‖ ^ 2 / (D.N : ℝ)| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hN').2 (spinMeanNormSqLe D l z)
  let ν : Measure Level := (πplus : Measure Level)
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (πplus : Measure Level))
  let one : Level := ⟨1, zero_le_one, le_rfl⟩
  have hexpMono := (h.2.2.1 D hN hρ).2.1
  have hexpInt : Integrable (expectedSelfOverlap D) ν := by
    apply integrableOfAbsBound ν hexpMono.measurable (C := expectedSelfOverlap D one)
    intro q
    have lo := hexpMono (show (0 : Level) ≤ q from Subtype.coe_le_coe.mp (by simp [q.2.1]))
    have hi := hexpMono (show q ≤ one from Subtype.coe_le_coe.mp q.2.2)
    rw [(h.2.2.1 D hN hρ).2.2.1] at lo
    exact abs_le.2 ⟨by linarith, hi⟩
  have hle := averageConditionalLowerBound (F.le l) P ν _ hself hselfInt
    (fun p : Level × CompletedFlankSample D => 2 * spinScore D p.1 p.2) (measurable_const.mul hscore) 4
    (fun p => twoSpinScoreBound D p.1 p.2 hN') _ hexpInt ?_
  · have hleRaw : ∀ᵐ z ∂physicalLaw D, selfOverlap D l z ≤
        (∫ q, expectedSelfOverlap D q ∂ν) + P[windowScore D ν | F l] z := hle
    rw [hProjection l (windowScore D ν)]
    exact hleRaw
  · intro s hs
    filter_upwards [ν.support_mem_ae] with q hq
    have hlq : l ≤ q := hcore.2 q hq
    have hcond : ∀ᵐ z : CompletedFlankSample D ∂P, 2 * P[spinScore D q | F q] z = selfOverlap D q z := by
      have hraw := orderedFlankScoreProjection_of_spinMomentsBrackets h D hN hρ q q le_rfl
      rw [hProjection q] at hraw
      have hc : ∀ᵐ z : CompletedFlankSample D ∂P, P[spinScore D q | F q] z =
          (∑ i, spinMean D q z.1 i * spinMean D q z.1 i - ‖spinMean D q z.1‖ ^ 2 / 2) / D.N := hraw
      filter_upwards [hc] with z hz
      rw [hz]
      change _ = ‖spinMean D q z.1‖ ^ 2 / (D.N : ℝ)
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [← pow_two]
      ring
    have hscoreInt : Integrable (spinScore D q : CompletedFlankSample D → ℝ) P := by
      apply integrableOfAbsBound P (hscore.comp (measurable_const.prodMk measurable_id)) (C := 2)
      have hb (z : CompletedFlankSample D) := twoSpinScoreBound D q z hN'
      simp only [abs_mul, abs_two] at hb
      intro z
      change |spinScore D q z| ≤ 2
      linarith [hb z]
    have hs' : MeasurableSet[F q] s := F.mono hlq s hs
    have hswap : ∫ z in s, (2 * spinScore D q z) ∂P = ∫ z in s, selfOverlap D q z ∂P := by
      calc
        _ = 2 * (∫ z in s, spinScore D q z ∂P) :=
          integral_const_mul (μ := P.restrict s) 2 (fun z : CompletedFlankSample D => spinScore D q z)
        _ = 2 * (∫ z in s, P[spinScore D q | F q] z ∂P) :=
          congrArg (2 * ·) (setIntegral_condExp (F.le q) hscoreInt hs').symm
        _ = ∫ z in s, (2 * P[spinScore D q | F q] z) ∂P :=
          (integral_const_mul (μ := P.restrict s) 2 (P[spinScore D q | F q])).symm
        _ = _ := setIntegral_congr_ae (F.le q s hs') (hcond.mono fun _ hz _ => hz)
    rw [hswap]
    exact orderedFlankConditionalSelfOverlap_of_spinMomentsBrackets h D hN hρ hlq (hF l ▸ hs)

end SKUpper
