module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set SKUpper QuantitativePaper ProbabilityTheory
open scoped InnerProductSpace

private theorem integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hC] with ω hω
  simpa [Real.norm_eq_abs] using hω

private theorem smeas_of {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) : StronglyMeasurable[m] f := by
  let _ : MeasurableSpace Ω := m
  exact hf.stronglyMeasurable

private theorem scoreEqInner (D : Trial) (V : SKSharp.Path.Point D → Field D.N)
    (ω : SKSharp.Path.Point D) :
    SKSharp.Path.score D V ω = inner ℝ (V ω) (SKSharp.Path.spin D ω) := by
  have hs : SKSharp.Path.spin D ω = (Real.sqrt (D.N : ℝ))⁻¹ •
      (WithLp.toLp 2 (fun i : Fin D.N => Paper.spinSign (ω.2 i))) := rfl
  rw [hs, real_inner_smul_right, PiLp.inner_apply]
  simp [SKSharp.Path.score, fieldDot, div_eq_inv_mul, mul_comm]

private theorem residualMeas (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    Measurable (SKSharp.Path.residual D q) := by
  obtain ⟨F, _, hF⟩ := SKSharp.Path.martingale hN ht
  have hx := (hF.stronglyMeasurable q).mono (F.le q)
  have hs : Measurable (SKSharp.Path.spin D) := by
    have h : Measurable (fun z : SKSharp.Path.Point D => (show Sample D from z)) :=
      fun _ h => h.nullMeasurableSet
    exact (measurable_of_finite (fun σ : Configuration D.N =>
      (Real.sqrt D.N)⁻¹ • spinVector σ)).comp (measurable_snd.comp h)
  exact hs.sub hx.measurable

private theorem bridgeEq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {V : SKSharp.Path.Point D → Field D.N} (hv : ∀ ω, ‖V ω‖ ≤ 1) {q : Level}
    (hV : Measurable[SKSharp.Path.past D q] V) :
    (fun ω => inner ℝ (V ω) (SKSharp.Path.residual D q ω)) =ᵐ[SKSharp.Path.law D]
      (SKSharp.Path.score D V -
        (SKSharp.Path.law D)[SKSharp.Path.score D V | SKSharp.Path.past D q]) := by
  filter_upwards [SKSharp.Path.bridge hN ht hV hv] with ω hω
  simp only [Pi.sub_apply]
  exact hω.symm

private theorem condExpScore (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {V : SKSharp.Path.Point D → Field D.N} (hv : ∀ ω, ‖V ω‖ ≤ 1) {q : Level}
    (hV : Measurable[SKSharp.Path.past D q] V) :
    (SKSharp.Path.law D)[SKSharp.Path.score D V | SKSharp.Path.past D q] =ᵐ[SKSharp.Path.law D]
      fun ω => inner ℝ (V ω) (SKSharp.Path.x D q ω) := by
  filter_upwards [bridgeEq D hN ht hv hV] with ω hω
  simp only [Pi.sub_apply] at hω
  have h1 : inner ℝ (V ω) (SKSharp.Path.residual D q ω)
      = SKSharp.Path.score D V ω - inner ℝ (V ω) (SKSharp.Path.x D q ω) := by
    unfold SKSharp.Path.residual
    rw [inner_sub_right, ← scoreEqInner]
  linarith

private theorem abs_mul_sq_le {y h c : ℝ} (hy : 0 ≤ y) (hyc : y ≤ c) (hh : |h| ≤ 2) :
    |y * h ^ 2| ≤ c * 4 := by
  have h4 : h ^ 2 ≤ 4 := by nlinarith [sq_abs h, abs_nonneg h]
  rw [abs_of_nonneg (mul_nonneg hy (sq_nonneg h))]
  exact mul_le_mul hyc h4 (sq_nonneg h) (hy.trans hyc)

private theorem abs_triple_le {y h b c : ℝ} (hy : 0 ≤ y) (hyc : y ≤ c) (hh : |h| ≤ 2)
    (hb : |b| ≤ 2) : |y * h * b| ≤ c * 2 * 2 := by
  have hc : 0 ≤ c := hy.trans hyc
  rw [abs_mul, abs_mul, abs_of_nonneg hy]
  exact mul_le_mul (mul_le_mul hyc hh (abs_nonneg h) hc) hb (abs_nonneg b)
    (mul_nonneg hc (by norm_num))

private theorem condSquare {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {Y B : Ω → ℝ} {c : ℝ}
    (hY : StronglyMeasurable[m] Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hYc : ∀ ω, Y ω ≤ c)
    (hBm : Measurable B) (hB : ∀ ω, |B ω| ≤ 2) :
    ∫ ω, Y ω * (μ[B|m] ω) ^ 2 ∂μ ≤ ∫ ω, Y ω * B ω ^ 2 ∂μ := by
  have hHb : ∀ᵐ ω ∂μ, |μ[B|m] ω| ≤ 2 := by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := m) (R := (2:ℝ)) (f := B)
      (Eventually.of_forall fun ω => hB ω)
    exact h
  have hHsm : StronglyMeasurable[m] (μ[B|m]) := stronglyMeasurable_condExp
  have hHm : Measurable (μ[B|m]) := (hHsm.mono hm).measurable
  have hYm : Measurable Y := (hY.mono hm).measurable
  have hBi : Integrable B μ := integrable_of_bdd hBm (Eventually.of_forall hB)
  have hQi : Integrable (fun ω => Y ω * (μ[B|m] ω) ^ 2) μ :=
    integrable_of_bdd (hYm.mul (hHm.pow_const 2))
      (hHb.mono fun ω hω => abs_mul_sq_le (hY0 ω) (hYc ω) hω)
  have hPi : Integrable (fun ω => Y ω * B ω ^ 2) μ :=
    integrable_of_bdd (hYm.mul (hBm.pow_const 2))
      (Eventually.of_forall fun ω => abs_mul_sq_le (hY0 ω) (hYc ω) (hB ω))
  have hTi : Integrable (fun ω => Y ω * μ[B|m] ω * B ω) μ :=
    integrable_of_bdd ((hYm.mul hHm).mul hBm)
      (hHb.mono fun ω hω => abs_triple_le (hY0 ω) (hYc ω) hω (hB ω))
  have hf : StronglyMeasurable[m] (fun ω => Y ω * μ[B|m] ω) := hY.mul hHsm
  have hfg : Integrable ((fun ω => Y ω * μ[B|m] ω) * B) μ := hTi
  have hcond : μ[fun ω => Y ω * μ[B|m] ω * B ω | m]
      =ᵐ[μ] fun ω => Y ω * μ[B|m] ω * μ[B|m] ω :=
    condExp_mul_of_stronglyMeasurable_left hf hfg hBi
  have hJ2 : ∫ ω, Y ω * μ[B|m] ω * B ω ∂μ = ∫ ω, Y ω * (μ[B|m] ω) ^ 2 ∂μ := by
    calc ∫ ω, Y ω * μ[B|m] ω * B ω ∂μ
        = ∫ ω, μ[fun ω => Y ω * μ[B|m] ω * B ω | m] ω ∂μ :=
          (integral_condExp (f := fun ω => Y ω * μ[B|m] ω * B ω) hm).symm
      _ = ∫ ω, Y ω * μ[B|m] ω * μ[B|m] ω ∂μ := integral_congr_ae hcond
      _ = ∫ ω, Y ω * (μ[B|m] ω) ^ 2 ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have hpt : ∀ ω, 2 * (Y ω * μ[B|m] ω * B ω)
      ≤ Y ω * (μ[B|m] ω) ^ 2 + Y ω * B ω ^ 2 := by
    intro ω
    nlinarith [mul_nonneg (hY0 ω) (sq_nonneg (μ[B|m] ω - B ω))]
  have hint : ∫ ω, 2 * (Y ω * μ[B|m] ω * B ω) ∂μ
      ≤ ∫ ω, (Y ω * (μ[B|m] ω) ^ 2 + Y ω * B ω ^ 2) ∂μ :=
    integral_mono (hTi.const_mul 2) (hQi.add hPi) hpt
  rw [integral_const_mul, integral_add hQi hPi] at hint
  linarith [hJ2]

private theorem jensenStep (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {t p p' : Level} (htp : t < p) (hpp : p ≤ p')
    {V : SKSharp.Path.Point D → Field D.N} (hV : Measurable[SKSharp.Path.past D t] V)
    (hv : ∀ ω, ‖V ω‖ ≤ 1)
    {Y : SKSharp.Path.Point D → ℝ} (hY : Measurable[SKSharp.Path.past D t] Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) {c : ℝ} (hYc : ∀ ω, Y ω ≤ c) :
    ∫ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2
        ∂SKSharp.Path.law D
      ≤ ∫ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.residual D p ω)) ^ 2
        ∂SKSharp.Path.law D := by
  have htp' : SKSharp.Path.past D t ≤ SKSharp.Path.past D p := SKSharp.Path.pastMono D htp.le
  have hpp' : SKSharp.Path.past D p ≤ SKSharp.Path.past D p' := SKSharp.Path.pastMono D hpp
  have hta' : SKSharp.Path.past D t ≤ SKSharp.Path.past D p' := htp'.trans hpp'
  have hamb : SKSharp.Path.past D p' ≤ (inferInstance : MeasurableSpace (SKSharp.Path.Point D)) :=
    SKSharp.Path.pastLe hN ht p'
  have hVp : Measurable[SKSharp.Path.past D p] V := hV.mono htp' le_rfl
  have hVp' : Measurable[SKSharp.Path.past D p'] V := hV.mono hta' le_rfl
  have hYp' : Measurable[SKSharp.Path.past D p'] Y := hY.mono hta' le_rfl
  have hYs : StronglyMeasurable[SKSharp.Path.past D p'] Y := smeas_of hYp'

  have hSm : Measurable (SKSharp.Path.score D V) := SKSharp.Path.scoreMeas hN ht hVp
  have hSi : Integrable (SKSharp.Path.score D V) (SKSharp.Path.law D) :=
    integrable_of_bdd hSm (SKSharp.Path.scoreBound (Eventually.of_forall hv))

  have hVamb : Measurable V := hV.mono (SKSharp.Path.pastLe hN ht t) le_rfl
  have hBm : Measurable (fun ω => inner ℝ (V ω) (SKSharp.Path.residual D p ω)) :=
    hVamb.inner (𝕜 := ℝ) (residualMeas D hN ht p)
  have hBb : ∀ ω, |inner ℝ (V ω) (SKSharp.Path.residual D p ω)| ≤ 2 := fun ω =>
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hv ω) (SKSharp.Path.residualNorm D p ω) (norm_nonneg _) zero_le_one).trans
        (by norm_num))

  have hA2 : (SKSharp.Path.law D)[fun ω => inner ℝ (V ω) (SKSharp.Path.residual D p ω)
      | SKSharp.Path.past D p']
      =ᵐ[SKSharp.Path.law D]
      (SKSharp.Path.law D)[SKSharp.Path.score D V - (SKSharp.Path.law D)[SKSharp.Path.score D V
        | SKSharp.Path.past D p] | SKSharp.Path.past D p'] :=
    condExp_congr_ae (bridgeEq D hN ht hv hVp)
  have hA3 := condExp_sub (μ := SKSharp.Path.law D) hSi
    (integrable_condExp (μ := SKSharp.Path.law D) (f := SKSharp.Path.score D V)
      (m := SKSharp.Path.past D p)) (SKSharp.Path.past D p')
  have hA4 : (SKSharp.Path.law D)[(SKSharp.Path.law D)[SKSharp.Path.score D V
      | SKSharp.Path.past D p] | SKSharp.Path.past D p']
      = (SKSharp.Path.law D)[SKSharp.Path.score D V | SKSharp.Path.past D p] :=
    condExp_of_stronglyMeasurable (μ := SKSharp.Path.law D) hamb
      ((stronglyMeasurable_condExp (m := SKSharp.Path.past D p)).mono hpp')
      (integrable_condExp (μ := SKSharp.Path.law D) (f := SKSharp.Path.score D V)
        (m := SKSharp.Path.past D p))
  have hA : (SKSharp.Path.law D)[fun ω => inner ℝ (V ω) (SKSharp.Path.residual D p ω)
      | SKSharp.Path.past D p']
      =ᵐ[SKSharp.Path.law D]
      fun ω => inner ℝ (V ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) := by
    filter_upwards [hA2, hA3, condExpScore D hN ht hv hVp', condExpScore D hN ht hv hVp]
      with ω e2 e3 e4 e5
    rw [e2, e3, hA4, Pi.sub_apply, e4, e5, inner_sub_right]

  have hmain := condSquare (SKSharp.Path.law D) hamb hYs hY0 hYc hBm hBb
  calc ∫ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2
        ∂SKSharp.Path.law D
      = ∫ ω, Y ω * ((SKSharp.Path.law D)[fun ω => inner ℝ (V ω) (SKSharp.Path.residual D p ω)
          | SKSharp.Path.past D p'] ω) ^ 2 ∂SKSharp.Path.law D :=
        integral_congr_ae (hA.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
    _ ≤ ∫ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.residual D p ω)) ^ 2
        ∂SKSharp.Path.law D := hmain

private theorem layerCake {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X g : Ω → ℝ} {c K : ℝ}
    (hX : Integrable X μ) (hX0 : ∀ ω, 0 ≤ X ω)
    (hg : StronglyMeasurable[m] g) (hg0 : ∀ ω, 0 ≤ g ω) (hgK : ∀ ω, |g ω| ≤ K)
    (hE : ∀ E, MeasurableSet[m] E → ∫ ω in E, X ω ∂μ ≤ c * μ.real E) :
    ∫ ω, g ω * X ω ∂μ ≤ c * ∫ ω, g ω ∂μ := by
  have hgm : Measurable g := (hg.mono hm).measurable
  have hgi : Integrable g μ := integrable_of_bdd hgm (Eventually.of_forall hgK)
  have hgX : Integrable (fun ω => g ω * X ω) μ := by
    refine Integrable.mono' (hX.const_mul K) ?_ (Eventually.of_forall fun ω => ?_)
    · exact hgm.aestronglyMeasurable.mul hX.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hX0 ω)]
      exact mul_le_mul_of_nonneg_right (hgK ω) (hX0 ω)
  have hcle : ∀ᵐ ω ∂μ, μ[X|m] ω ≤ c := by
    have hAm : MeasurableSet[m] {ω | c < μ[X|m] ω} :=
      measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
    have hA : MeasurableSet {ω | c < μ[X|m] ω} := hm _ hAm
    have hI1 : ∫ ω in {ω | c < μ[X|m] ω}, μ[X|m] ω ∂μ
        = ∫ ω in {ω | c < μ[X|m] ω}, X ω ∂μ :=
      setIntegral_condExp hm hX hAm
    have hI2 := hE _ hAm
    have hI3 : ∫ ω in {ω | c < μ[X|m] ω}, (μ[X|m] ω - c) ∂μ
        = ∫ ω in {ω | c < μ[X|m] ω}, μ[X|m] ω ∂μ - μ.real {ω | c < μ[X|m] ω} * c := by
      rw [integral_sub (integrable_condExp (μ := μ) (m := m) (f := X)).integrableOn
          (integrableOn_const), setIntegral_const, smul_eq_mul]
    have hnn : 0 ≤ ∫ ω in {ω | c < μ[X|m] ω}, (μ[X|m] ω - c) ∂μ :=
      setIntegral_nonneg hA fun ω hω => sub_nonneg.mpr (show c < μ[X|m] ω from hω).le
    have hzero : μ {ω | c < μ[X|m] ω} = 0 := by
      by_contra hne
      have hpos : 0 < μ {ω | c < μ[X|m] ω} := pos_iff_ne_zero.mpr hne
      have hfpos : 0 < ∫ ω in {ω | c < μ[X|m] ω}, (μ[X|m] ω - c) ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · refine lt_of_lt_of_le hpos (measure_mono ?_)
          intro ω hω
          exact ⟨(sub_pos.mpr (show c < μ[X|m] ω from hω)).ne', hω⟩
        · exact (ae_restrict_iff' hA).mpr
            (Eventually.of_forall fun ω hω => sub_nonneg.mpr (show c < μ[X|m] ω from hω).le)
        · exact ((integrable_condExp (μ := μ) (m := m) (f := X)).sub
            (integrable_const c)).integrableOn
      linarith
    exact ae_iff.mpr (measure_mono_null (fun ω hω => not_le.mp hω) hzero)
  have hcond : μ[fun ω => g ω * X ω | m] =ᵐ[μ] fun ω => g ω * μ[X|m] ω :=
    condExp_mul_of_stronglyMeasurable_left hg hgX hX
  have hL : ∫ ω, g ω * X ω ∂μ = ∫ ω, g ω * μ[X|m] ω ∂μ :=
    calc ∫ ω, g ω * X ω ∂μ
        = ∫ ω, μ[fun ω => g ω * X ω | m] ω ∂μ :=
          (integral_condExp (f := fun ω => g ω * X ω) hm).symm
      _ = ∫ ω, g ω * μ[X|m] ω ∂μ := integral_congr_ae hcond
  have hint : Integrable (fun ω => g ω * μ[X|m] ω) μ :=
    (integrable_condExp (μ := μ) (m := m) (f := fun ω => g ω * X ω)).congr hcond
  calc ∫ ω, g ω * X ω ∂μ = ∫ ω, g ω * μ[X|m] ω ∂μ := hL
    _ ≤ ∫ ω, g ω * c ∂μ :=
        integral_mono_ae hint (hgi.mul_const c)
          (hcle.mono fun ω hω => mul_le_mul_of_nonneg_left hω (hg0 ω))
    _ = c * ∫ ω, g ω ∂μ := by rw [integral_mul_const, mul_comm]

private theorem weightedMoment (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {t p : Level} (htp : t < p)
    {V : SKSharp.Path.Point D → Field D.N} (hV : Measurable[SKSharp.Path.past D t] V)
    {g : SKSharp.Path.Point D → ℝ} (hg : Measurable[SKSharp.Path.past D t] g)
    (hg0 : ∀ ω, 0 ≤ g ω) {K : ℝ} (hgK : ∀ ω, |g ω| ≤ K) :
    ∫ ω, g ω * SKSharp.Exit.proj (V ω) (SKSharp.Path.residual D p ω) ∂SKSharp.Path.law D
      ≤ 4320 / SKUpper.elapsedClock D t p * ∫ ω, g ω ∂SKSharp.Path.law D := by
  have hX : Integrable (fun ω => SKSharp.Exit.proj (V ω) (SKSharp.Path.residual D p ω))
      (SKSharp.Path.law D) := by
    have h := SKSharp.Path.projIntegrable hN ht hV p 1
    simpa only [pow_one] using h
  have hX0 : ∀ ω, 0 ≤ SKSharp.Exit.proj (V ω) (SKSharp.Path.residual D p ω) := fun ω => by
    unfold SKSharp.Exit.proj
    positivity
  have hgs : StronglyMeasurable[SKSharp.Path.past D t] g := smeas_of hg
  refine layerCake (SKSharp.Path.law D) (SKSharp.Path.pastLe hN ht t) hX hX0 hgs hg0 hgK ?_
  intro E hE
  have h := SKSharp.Path.projectedMoment hN ht htp hV hE 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h
  exact h.trans (le_of_eq (by ring))

private theorem sqInnerEqProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : ℝ) (u R : E) :
    y * (inner ℝ u R) ^ 2 = (y * ‖u‖ ^ 2) * SKSharp.Exit.proj u R := by
  unfold SKSharp.Exit.proj
  by_cases hu : u = 0
  · subst hu
    simp
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    rw [div_pow, sq_abs]
    field_simp

private theorem elapsedLower (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {t p : Level} (htp : t < p) {v : ℝ} (hv0 : 0 < v) (hvt : v ≤ SKUpper.cdf D t) :
    0 < SKUpper.clockMass D.N D.β D.ρ ∧
      SKUpper.clockMass D.N D.β D.ρ * v ^ 2 * ((p : ℝ) - t)
        ≤ SKUpper.elapsedClock D t p := by
  have hβ : 0 < D.β := D.positiveBeta
  have hMpos : 0 < SKUpper.clockMass D.N D.β D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (pow_pos hβ 2) ht)
  refine ⟨hMpos, ?_⟩
  have htp' : (t : ℝ) ≤ (p : ℝ) := htp.le
  have hmono : Monotone (fun r : ℝ => SKUpper.cdf D r ^ 2) := fun x y hxy =>
    pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hI : v ^ 2 * ((p : ℝ) - t) ≤ ∫ r in (t : ℝ)..(p : ℝ), SKUpper.cdf D r ^ 2 := by
    have h := intervalIntegral.integral_mono_on htp'
      (intervalIntegrable_const (μ := volume))
      (hmono.intervalIntegrable (μ := volume))
      (fun r hr => pow_le_pow_left₀ hv0.le (hvt.trans (Paper.parisiCDF_monotone _ hr.1)) 2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc v ^ 2 * ((p : ℝ) - t) = ((p : ℝ) - t) * v ^ 2 := mul_comm _ _
      _ ≤ _ := h
  unfold SKUpper.elapsedClock
  calc SKUpper.clockMass D.N D.β D.ρ * v ^ 2 * ((p : ℝ) - t)
      = SKUpper.clockMass D.N D.β D.ρ * (v ^ 2 * ((p : ℝ) - t)) := by ring
    _ ≤ SKUpper.clockMass D.N D.β D.ρ * ∫ r in (t : ℝ)..(p : ℝ), SKUpper.cdf D r ^ 2 :=
        mul_le_mul_of_nonneg_left hI hMpos.le

public theorem TwigResolution : SKSharp.Twig.ResolutionStatement := by
  unfold SKSharp.Twig.ResolutionStatement SKSharp.Twig.Resolution
  intro f b t p p' htp hpp hvt u Y hu hY hu2 hY0 hYb
  obtain ⟨c, hYc⟩ := hYb
  have hN : 2 ≤ b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  have ht : 0 < b.D.ρ := b.ht.1
  have hvpos : 0 < b.v := by
    have hs : (0:ℝ) < b.D.s := b.D.floorRange.1
    show 0 < SKUpper.bandValue b.D.s b.h
    unfold SKUpper.bandValue
    exact mul_pos (pow_pos (by norm_num) _) hs
  obtain ⟨V, hVdef⟩ : ∃ V : SKSharp.Path.Point b.D → Field b.D.N,
      V = fun ω => (1/2 : ℝ) • u ω := ⟨_, rfl⟩
  have hVω : ∀ ω, V ω = (1/2 : ℝ) • u ω := fun ω => by rw [hVdef]
  have hVm : Measurable[SKSharp.Path.past b.D t] V := by
    rw [hVdef]
    let _ : MeasurableSpace (SKSharp.Path.Point b.D) := SKSharp.Path.past b.D t
    exact hu.const_smul (1/2 : ℝ)
  have hv1 : ∀ ω, ‖V ω‖ ≤ 1 := by
    intro ω
    have h12 : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num
    rw [hVω, norm_smul, h12]
    linarith [hu2 ω]
  have hu_eq : ∀ ω, u ω = (2:ℝ) • V ω := by
    intro ω
    rw [hVω, smul_smul]
    norm_num
  have hLHS : ∫ ω, Y ω * (inner ℝ (u ω)
        (SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω)) ^ 2 ∂SKSharp.Path.law b.D
      = 4 * ∫ ω, Y ω * (inner ℝ (V ω)
        (SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω)) ^ 2 ∂SKSharp.Path.law b.D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hu_eq ω, real_inner_smul_left]
    ring
  have hRHS : ∫ ω, Y ω * ‖u ω‖ ^ 2 ∂SKSharp.Path.law b.D
      = 4 * ∫ ω, Y ω * ‖V ω‖ ^ 2 ∂SKSharp.Path.law b.D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h2 : ‖(2:ℝ)‖ = 2 := by norm_num
    dsimp only
    rw [hu_eq ω, norm_smul, h2]
    ring
  have hJ := jensenStep b.D hN ht htp hpp hVm hv1 hY hY0 hYc
  have hPt : ∀ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.residual b.D p ω)) ^ 2
      = (Y ω * ‖V ω‖ ^ 2) * SKSharp.Exit.proj (V ω) (SKSharp.Path.residual b.D p ω) :=
    fun ω => sqInnerEqProj _ _ _
  have hstep : ∫ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.residual b.D p ω)) ^ 2
        ∂SKSharp.Path.law b.D
      = ∫ ω, (Y ω * ‖V ω‖ ^ 2) * SKSharp.Exit.proj (V ω) (SKSharp.Path.residual b.D p ω)
        ∂SKSharp.Path.law b.D :=
    integral_congr_ae (Eventually.of_forall hPt)
  have hgm : Measurable[SKSharp.Path.past b.D t] (fun ω => Y ω * ‖V ω‖ ^ 2) := by
    let _ : MeasurableSpace (SKSharp.Path.Point b.D) := SKSharp.Path.past b.D t
    exact hY.mul (hVm.norm.pow_const 2)
  have hgK : ∀ ω, |Y ω * ‖V ω‖ ^ 2| ≤ c := by
    intro ω
    have h1 : ‖V ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hv1 ω)
    rw [abs_of_nonneg (mul_nonneg (hY0 ω) (sq_nonneg _))]
    calc Y ω * ‖V ω‖ ^ 2 ≤ c * 1 :=
          mul_le_mul (hYc ω) h1 (sq_nonneg _) (le_trans (hY0 ω) (hYc ω))
      _ = c := mul_one c
  have hWM := weightedMoment b.D hN ht htp hVm hgm
    (fun ω => mul_nonneg (hY0 ω) (sq_nonneg _)) hgK
  have hpt : (t : ℝ) < (p : ℝ) := htp
  have hEL := elapsedLower b.D hN ht htp hvpos hvt
  have hm_pos : 0 < SKUpper.clockMass b.D.N b.D.β b.D.ρ * b.v ^ 2 * ((p : ℝ) - t) :=
    mul_pos (mul_pos hEL.1 (pow_pos hvpos 2)) (sub_pos.mpr hpt)
  have hcoef : 4320 / SKUpper.elapsedClock b.D t p
      ≤ 4320 / (SKUpper.clockMass b.D.N b.D.β b.D.ρ * b.v ^ 2 * ((p : ℝ) - t)) :=
    div_le_div_of_nonneg_left (by norm_num) hm_pos hEL.2
  have hnonneg : 0 ≤ ∫ ω, Y ω * ‖u ω‖ ^ 2 ∂SKSharp.Path.law b.D :=
    integral_nonneg fun ω => mul_nonneg (hY0 ω) (sq_nonneg _)
  calc ∫ ω, Y ω * (inner ℝ (u ω)
        (SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω)) ^ 2 ∂SKSharp.Path.law b.D
      = 4 * ∫ ω, Y ω * (inner ℝ (V ω)
        (SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω)) ^ 2 ∂SKSharp.Path.law b.D := hLHS
    _ ≤ 4 * ∫ ω, Y ω * (inner ℝ (V ω) (SKSharp.Path.residual b.D p ω)) ^ 2
        ∂SKSharp.Path.law b.D := mul_le_mul_of_nonneg_left hJ (by norm_num)
    _ = 4 * ∫ ω, (Y ω * ‖V ω‖ ^ 2) * SKSharp.Exit.proj (V ω)
        (SKSharp.Path.residual b.D p ω) ∂SKSharp.Path.law b.D := by rw [hstep]
    _ ≤ 4 * (4320 / SKUpper.elapsedClock b.D t p * ∫ ω, Y ω * ‖V ω‖ ^ 2
        ∂SKSharp.Path.law b.D) := mul_le_mul_of_nonneg_left hWM (by norm_num)
    _ = 4320 / SKUpper.elapsedClock b.D t p * (4 * ∫ ω, Y ω * ‖V ω‖ ^ 2
        ∂SKSharp.Path.law b.D) := by ring
    _ = 4320 / SKUpper.elapsedClock b.D t p * ∫ ω, Y ω * ‖u ω‖ ^ 2
        ∂SKSharp.Path.law b.D := by rw [hRHS]
    _ ≤ 4320 / (SKUpper.clockMass b.D.N b.D.β b.D.ρ * b.v ^ 2 * ((p : ℝ) - t)) *
        ∫ ω, Y ω * ‖u ω‖ ^ 2 ∂SKSharp.Path.law b.D :=
        mul_le_mul_of_nonneg_right hcoef hnonneg

end SKSharp.Short.Proofs
