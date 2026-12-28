module
public import SX.Short.Statements.ShiftArms

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper
open History
open Heat Heat.Spine
open scoped Classical

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

private lemma smp_side_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (z : Z)
    (ω : Path.Point x.D) : 0 ≤ u.side f w z ω := by
  unfold ShortRun.side ShortRun.avg SKSharp.jointSideAverage
  exact integral_nonneg fun _ => abs_nonneg _

private lemma smp_early_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (y : Level) (z : Z) :
    0 ≤ u.early f w y z := by
  unfold ShortRun.early
  split_ifs
  · refine integral_nonneg fun ω => mul_nonneg (smp_side_nonneg u f w z ω) ?_
    unfold SKSharp.Path.read
    exact integral_nonneg fun σ => sq_nonneg _
  · exact le_rfl

private lemma smp_late_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (l r : Level) (z : Z) :
    0 ≤ u.late f w l r z := by
  unfold ShortRun.late
  dsimp only
  exact integral_nonneg fun ω =>
    mul_nonneg (smp_side_nonneg u f w z ω) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma smp_joins_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
    (R : ShortRoute (u.len w)) (L : List Level) (σ : Heat.Placement.Times) (U : Z → ℝ)
    (z : Z) (hU : 0 ≤ U z) : 0 ≤ u.joins f w R L σ U z := by
  unfold ShortRun.joins
  refine add_nonneg hU (List.sum_nonneg ?_)
  intro y hy
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
  exact smp_early_nonneg u f w _ z

private lemma smp_env_bound {L : StieltjesFunction Level} {ν : Measure Level}
    [IsFiniteMeasure ν] [IsFiniteMeasure L.measure]
    (hL : L.measure.real univ ≤ 1) {f : Level → ℝ} (hfm : Measurable f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ q, |f q| ≤ C) (l r : Level) :
    |Moving.envelope L ν f l r| ≤ 4 * C * ν.real univ := by
  have hcut : ∀ s : Set Level, |∫ q in s, f q ∂ν| ≤ C * ν.real univ := by
    intro s
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := ν.restrict s) (C := C)
      (ae_of_all _ fun q => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hC q
    · rw [measureReal_restrict_apply_univ]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ s)) hC0
  have hfi : Integrable f ν :=
    Integrable.of_bound hfm.aestronglyMeasurable C (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hC q)
  have hvar : ∫ q, |Moving.leftValue ν f q| ∂L.measure ≤ C * ν.real univ := by
    have hlv : ∀ q, |Moving.leftValue ν f q| ≤ C * ν.real univ := fun q => hcut (Iio q)
    have hmono := integral_mono (Moving.leftValue_int hfi L.measure).abs
      (integrable_const (C * ν.real univ)) hlv
    rw [integral_const, smul_eq_mul] at hmono
    refine hmono.trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hC0 measureReal_nonneg) hL
  have hv0 : 0 ≤ ∫ q, |Moving.leftValue ν f q| ∂L.measure :=
    integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg (Moving.envelope_nonneg L ν f l r)]
  unfold Moving.envelope Moving.variationIntegral
  have h1 := hcut (Iic l)
  have h2 := hcut (Iic r)
  linarith

private lemma smp_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H g : Ω → ℝ} (hHm : AEStronglyMeasurable H P) {K Cg : ℝ}
    (hHK : ∀ᵐ ω ∂P, |H ω| ≤ K) (hg : Measurable g) (hgC : ∀ ω, |g ω| ≤ Cg) :
    Integrable (fun ω => H ω * g ω) P := by
  refine Integrable.of_bound (hHm.mul hg.aestronglyMeasurable) (|K| * |Cg|) ?_
  filter_upwards [hHK] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hω.trans (le_abs_self K)) ((hgC ω).trans (le_abs_self Cg))
    (abs_nonneg _) (abs_nonneg _)

private lemma smp_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H E Ga Gb : Ω → ℝ} (hH0 : ∀ ω, 0 ≤ H ω) (hsel : ∀ ω, E ω = Ga ω ∨ E ω = Gb ω)
    (hint : Integrable (fun ω => H ω * (Ga ω ^ 2 + Gb ω ^ 2)) P) :
    ∫ ω, H ω * (E ω) ^ 2 ∂P ≤ ∫ ω, H ω * (Ga ω ^ 2 + Gb ω ^ 2) ∂P := by
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (hH0 ω) (sq_nonneg _))
    hint (ae_of_all _ fun ω => ?_)
  have hsq : E ω ^ 2 ≤ Ga ω ^ 2 + Gb ω ^ 2 := by
    rcases hsel ω with h | h <;> rw [h] <;> nlinarith [sq_nonneg (Ga ω), sq_nonneg (Gb ω)]
  exact mul_le_mul_of_nonneg_left hsq (hH0 ω)

private lemma smp_mixed_pair_bound {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (z : Z)
    (S : u.Net w) (j : Twig.Label (u.len w)) (l b : Level) (a0 : ℕ) (g : Level → ℝ)
    (hlb : l ≤ b) (hPre : u.Prefix f w z S)
    (hChange : Moving.Change (ShortRun.upperClock f) (Sides.price w.length a0) g)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y : Heat.Spine.SideOutcome x.D.N S,
      |u.centered f w z (fun o => S.readSide y (.inl o))| ≤ M) :
    |u.sideRead f w z S (fun ω y => ShortRun.sideSlope u w z S j ω y *
      ∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future)| ≤
      Real.sqrt (u.dirCost f w z S j) *
        Real.sqrt (∫ ω, u.side f w z ω *
          (∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future)^2 ∂Path.law x.D) := by
  let G (y : Heat.Spine.SideOutcome x.D.N S) :=
    u.centered f w z (fun o => S.readSide y (.inl o))
  let T (ω : Path.Point x.D) (y : Heat.Spine.SideOutcome x.D.N S) :=
    ShortRun.sideSlope u w z S j ω y
  let J (ω : Path.Point x.D) :=
    ∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hfree : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    infer_instance
  have hν : IsFiniteMeasure x.future := by
    let _ := hfree
    unfold ShortCase.future
    infer_instance
  let _ : MeasurableSingletonClass (Heat.Spine.SideOutcome x.D.N S) :=
    Heat.CompactShape.forestOutcomeSingleton S.sideShape
  let K : Kernel (Path.Point x.D) (Heat.Spine.SideOutcome x.D.N S) :=
    (S.trialSideKernel x.D).comap (fun ω : Path.Point x.D => (show Sample x.D from ω))
      (Path.measurable_sample x.D)
  let _ : IsMarkovKernel K := by
    let _ := S.trialSideKernel_markov x.D
    unfold K
    infer_instance
  let A (ω : Path.Point x.D) := ∫ y, |G y| * (T ω y)^2 ∂K ω
  let B (ω : Path.Point x.D) := ∫ y, |G y| * (J ω)^2 ∂K ω
  let F (ω : Path.Point x.D) := ∫ y, G y * (T ω y * J ω) ∂K ω
  have hprob (ω : Path.Point x.D) : (K ω).real univ = 1 := by
    simp
  have hRead : Measurable (fun y : Heat.Spine.SideOutcome x.D.N S => S.readSide y j) :=
    measurable_of_finite _
  have hTmeas : Measurable (Function.uncurry T) := by
    dsimp [T, ShortRun.sideSlope]
    exact (UpperFlank.terminalIncrement_measurable x.D hN f.ht.1 (u.lo w z) (u.hi w z)).comp
      (measurable_fst.prodMk (hRead.comp measurable_snd))
  have hGmeas : Measurable G := measurable_of_finite _
  have hForecast : Measurable (Function.uncurry (u.forecast f w z)) :=
    Moving.forecastDiff_meas hN f.ht.1 (u.lo w z) (u.hi w z)
  have hGM : Measurable (fun p : Path.Point x.D × Heat.Spine.SideOutcome x.D.N S => G p.2) :=
    hGmeas.comp measurable_snd
  have hJM : Measurable J := by
    dsimp [J]
    have hInt : Measurable (fun p : Path.Point x.D × Level =>
        g p.2 * u.forecast f w z p.2 p.1) := by
      exact (hChange.measurable.comp measurable_snd).mul
        (hForecast.comp (measurable_snd.prodMk measurable_fst))
    exact hInt.stronglyMeasurable.integral_prod_right'.measurable
  have hJointA : Measurable (fun p : Path.Point x.D × Heat.Spine.SideOutcome x.D.N S =>
      |G p.2| * (T p.1 p.2)^2) :=
    (continuous_abs.measurable.comp hGM).mul (hTmeas.pow_const 2)
  have hJointB : Measurable (fun p : Path.Point x.D × Heat.Spine.SideOutcome x.D.N S =>
      |G p.2| * (J p.1)^2) :=
    (continuous_abs.measurable.comp hGM).mul ((hJM.comp measurable_fst).pow_const 2)
  have hTbound (ω : Path.Point x.D) (y : Heat.Spine.SideOutcome x.D.N S) : |T ω y| ≤ 2 := by
    dsimp [T, ShortRun.sideSlope]
    exact UpperFlank.terminalIncrement_abs_le x.D (u.lo w z) (u.hi w z)
      (ω, S.readSide y j)
  have hForecastBound (q : Level) (ω : Path.Point x.D) :
      |u.forecast f w z q ω| ≤ 8 :=
    Moving.forecastDiff_bound hN f.ht.1 (u.lo w z) (u.hi w z) q ω
  have hJbound (ω : Path.Point x.D) :
      |J ω| ≤ Sides.price w.length a0 *
        Moving.envelope (ShortRun.upperClock f) x.future (fun q => u.forecast f w z q ω) l b := by
    have hfi : Integrable (fun q => u.forecast f w z q ω) x.future :=
      Integrable.of_bound ((hForecast.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        8 (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hForecastBound q ω)
    dsimp [J]
    exact hChange.interval_bound hlb hfi
  have hJbound' : ∀ ω, |J ω| ≤ 32 * Sides.price w.length a0 * x.future.real univ := by
    intro ω
    have hEnv := smp_env_bound
      (L := ShortRun.upperClock f) (ν := x.future)
      (SKSharp.Heat.Sites.placementClock_mass x.D f.hc x.geometry.2.2.1)
      (hForecast.comp (measurable_id.prodMk measurable_const)) (by norm_num)
      (fun q => hForecastBound q ω) l b
    have hp := Sides.price_pos w.length a0
    rw [abs_of_nonneg (Moving.envelope_nonneg _ _ _ _ _)] at hEnv
    calc
      |J ω| ≤ Sides.price w.length a0 * Moving.envelope (ShortRun.upperClock f) x.future
          (fun q => u.forecast f w z q ω) l b := hJbound ω
      _ ≤ Sides.price w.length a0 * (4 * 8 * x.future.real univ) :=
        mul_le_mul_of_nonneg_left hEnv hp.le
      _ = 32 * Sides.price w.length a0 * x.future.real univ := by ring
  have hMval : M * 4 ≥ 0 := mul_nonneg hM0 (by norm_num)
  have hAintω (ω : Path.Point x.D) :
      Integrable (fun y => |G y| * (T ω y)^2) (K ω) := by
    refine Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable (M*4)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hT2 : (T ω y)^2 ≤ 4 := by
      have ht2 : |T ω y|^2 ≤ 2^2 :=
        (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).2 (hTbound ω y)
      rw [sq_abs] at ht2
      norm_num at ht2 ⊢
      exact ht2
    exact mul_le_mul (hM y) hT2 (sq_nonneg _) hM0
  have hBintω (ω : Path.Point x.D) :
      Integrable (fun y => |G y| * (J ω)^2) (K ω) := by
    refine Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable
      (M*(32 * Sides.price w.length a0 * x.future.real univ)^2)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hC : 0 ≤ 32 * Sides.price w.length a0 * x.future.real univ :=
      mul_nonneg (mul_nonneg (by norm_num) (Sides.price_pos w.length a0).le) measureReal_nonneg
    have hJ2 : (J ω)^2 ≤ (32 * Sides.price w.length a0 * x.future.real univ)^2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hC).2 (hJbound' ω)
    exact mul_le_mul (hM y) hJ2 (sq_nonneg _) hM0
  have hAnon (ω : Path.Point x.D) : 0 ≤ A ω :=
    integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hBnon (ω : Path.Point x.D) : 0 ≤ B ω :=
    integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hABound (ω : Path.Point x.D) : ‖A ω‖ ≤ M*4 := by
    have hh := norm_integral_le_of_norm_le_const (μ := K ω)
      (C := M*4) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        have hT2 : (T ω y)^2 ≤ 4 := by
          have ht2 : |T ω y|^2 ≤ 2^2 :=
            (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).2 (hTbound ω y)
          rw [sq_abs] at ht2
          norm_num at ht2 ⊢
          exact ht2
        exact mul_le_mul (hM y) hT2 (sq_nonneg _) hM0)
    simpa only [A, probReal_univ, mul_one] using hh
  have hBBound (ω : Path.Point x.D) :
      ‖B ω‖ ≤ M*(32 * Sides.price w.length a0 * x.future.real univ)^2 := by
    have hh := norm_integral_le_of_norm_le_const (μ := K ω)
      (C := M*(32 * Sides.price w.length a0 * x.future.real univ)^2) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        have hC : 0 ≤ 32 * Sides.price w.length a0 * x.future.real univ :=
          mul_nonneg (mul_nonneg (by norm_num) (Sides.price_pos w.length a0).le) measureReal_nonneg
        have hJ2 : (J ω)^2 ≤ (32 * Sides.price w.length a0 * x.future.real univ)^2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hC).2 (hJbound' ω)
        exact mul_le_mul (hM y) hJ2 (sq_nonneg _) hM0)
    simpa only [B, probReal_univ, mul_one] using hh
  have hAmeas : Measurable A := by
    change Measurable (fun ω => ∫ y, (abs (G y)) * (T ω y)^2 ∂K ω)
    exact (hJointA.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hBmeas : Measurable B := by
    change Measurable (fun ω => ∫ y, (abs (G y)) * (J ω)^2 ∂K ω)
    exact (hJointB.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hAint : Integrable A (Path.law x.D) :=
    Integrable.of_bound hAmeas.aestronglyMeasurable (M*4)
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hABound ω)
  have hBint : Integrable B (Path.law x.D) :=
    Integrable.of_bound hBmeas.aestronglyMeasurable
      (M*(32 * Sides.price w.length a0 * x.future.real univ)^2)
      (ae_of_all _ fun ω => by
        simpa only [Real.norm_eq_abs] using hBBound ω)
  have hBrewrite : ∫ ω, B ω ∂Path.law x.D =
      ∫ ω, u.side f w z ω * (J ω)^2 ∂Path.law x.D := by
    refine integral_congr_ae (hPre.mono fun ω hω => ?_)
    have hB : B ω = (∫ y, |G y| ∂K ω) * (J ω)^2 := integral_mul_const _ _
    rw [hB]
    exact congrArg (· * (J ω)^2) hω
  have hinner (ω : Path.Point x.D) : |F ω| ≤ Real.sqrt (A ω) * Real.sqrt (B ω) := by
    have hCS := Energy.integral_abs_le_sqrt_mul (μ := K ω)
      (f := fun y => G y * (T ω y * J ω)) (A := fun y => (abs (G y)) * (T ω y)^2)
      (B := fun y => (abs (G y)) * (J ω)^2) (hAintω ω) (hBintω ω)
      (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (ae_of_all _ fun y => by
        have hA : Real.sqrt (|G y| * (T ω y)^2) = Real.sqrt |G y| * |T ω y| := by
          rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq_eq_abs]
        have hB : Real.sqrt (|G y| * (J ω)^2) = Real.sqrt |G y| * |J ω| := by
          rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq_eq_abs]
        rw [abs_mul, abs_mul, hA, hB]
        have hsq : Real.sqrt |G y| ^ 2 = |G y| := Real.sq_sqrt (abs_nonneg _)
        have he : Real.sqrt |G y| * |T ω y| * (Real.sqrt |G y| * |J ω|) =
            Real.sqrt |G y| ^ 2 * (|T ω y| * |J ω|) := by ring
        rw [he, hsq])
    have hAbs : |F ω| ≤ ∫ y, |G y * (T ω y * J ω)| ∂K ω :=
      abs_integral_le_integral_abs
    exact hAbs.trans (by simpa only [A, B] using hCS)
  have hPoint : ∀ᵐ ω ∂Path.law x.D, |F ω| ≤ Real.sqrt (A ω)*Real.sqrt (B ω) :=
    ae_of_all _ hinner
  have hCS := Energy.integral_abs_le_sqrt_mul hAint hBint
    (ae_of_all _ hAnon) (ae_of_all _ hBnon) hPoint
  have hSideRead : u.sideRead f w z S (fun ω y => T ω y * J ω) =
      ∫ ω, F ω ∂Path.law x.D := by rfl
  rw [hSideRead]
  calc
    |∫ ω, F ω ∂Path.law x.D| ≤ ∫ ω, |F ω| ∂Path.law x.D := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (∫ ω, A ω ∂Path.law x.D) * Real.sqrt (∫ ω, B ω ∂Path.law x.D) := hCS
    _ = Real.sqrt (u.dirCost f w z S j) *
        Real.sqrt (∫ ω, u.side f w z ω * (J ω)^2 ∂Path.law x.D) := by
      rw [show (∫ ω, A ω ∂Path.law x.D) = u.dirCost f w z S j from rfl, hBrewrite]

private lemma smp_total_meas {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Level}
    [IsFiniteMeasure ν] {L : StieltjesFunction Level} [IsFiniteMeasure L.measure]
    {Y : Level → Ω → ℝ} (hY : Measurable (Function.uncurry Y)) (a b : Level) :
    Measurable (fun ω => Moving.envelope L ν (fun x => Y x ω) a b) := by
  have hYs : Measurable (fun p : Ω × Level => Y p.2 p.1) :=
    hY.comp (measurable_snd.prodMk measurable_fst)
  have hcut : ∀ s : Set Level, Measurable (fun ω => ∫ x in s, Y x ω ∂ν) := fun s =>
    (hYs.stronglyMeasurable.integral_prod_right' (ν := ν.restrict s)).measurable
  let F := fun x : (Level × Ω) × Level => Y x.2 x.1.2
  let s : Set ((Level × Ω) × Level) := {x | x.2 < x.1.1}
  have hF : Measurable F := hY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hs : MeasurableSet s := measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)
  have h := ((hF.indicator hs).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have he (z : Level × Ω) :
      (fun x => s.indicator F (z,x)) = (Iio z.1).indicator (fun x => Y x z.2) := by
    ext x
    by_cases hx : x < z.1 <;> simp [s, F, hx]
  simp_rw [he, integral_indicator measurableSet_Iio] at h
  have hvar : Measurable (fun ω =>
      ∫ q, |Moving.leftValue ν (fun x => Y x ω) q| ∂L.measure) :=
    h.abs.stronglyMeasurable.integral_prod_left'.measurable
  unfold Moving.envelope Moving.variationIntegral
  exact (((hcut _).abs).add ((hcut _).abs)).add (hvar.const_mul 2)

private lemma smp_prefix_facts {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (z : Z) (S : u.Net w) (M : ℝ)
    (hM : ∀ y : Heat.Spine.SideOutcome x.D.N S,
      |u.centered f w z (fun o => S.readSide y (.inl o))| ≤ M) :
    Measurable (fun ω : Path.Point x.D => SKSharp.Heat.Sites.rawPrefixRead x.D S
      (fun g => |u.centered f w z g|) (show Sample x.D from ω)) ∧
    ∀ ω : Path.Point x.D, |SKSharp.Heat.Sites.rawPrefixRead x.D S
      (fun g => |u.centered f w z g|) (show Sample x.D from ω)| ≤ M := by
  let _ : MeasurableSingletonClass (Heat.Spine.SideOutcome x.D.N S) :=
    Heat.CompactShape.forestOutcomeSingleton S.sideShape
  let K : Kernel (Path.Point x.D) (Heat.Spine.SideOutcome x.D.N S) :=
    (S.trialSideKernel x.D).comap (fun ω : Path.Point x.D => (show Sample x.D from ω))
      (Path.measurable_sample x.D)
  let _ : IsMarkovKernel K := by
    let _ := S.trialSideKernel_markov x.D
    unfold K
    infer_instance
  let G (y : Heat.Spine.SideOutcome x.D.N S) :=
    |u.centered f w z (fun o => S.readSide y (.inl o))|
  have hGM : Measurable (fun p : Path.Point x.D × Heat.Spine.SideOutcome x.D.N S => G p.2) :=
    (measurable_of_finite G).comp measurable_snd
  refine ⟨?_, fun ω => ?_⟩
  · change Measurable (fun ω => ∫ y, G y ∂K ω)
    exact (hGM.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  · change |∫ y, G y ∂K ω| ≤ M
    have hh := norm_integral_le_of_norm_le_const (μ := K ω) (C := M)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hM y)
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using hh

private lemma smp_E_bound {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (z : Z)
    (S : u.Net w) (l a b : Level) (a0 : ℕ) (g : Level → ℝ)
    (hlb : l ≤ b) (hl : l = a ∨ l = u.hi w z) (hPre : u.Prefix f w z S)
    (hChange : Moving.Change (ShortRun.upperClock f) (Sides.price w.length a0) g)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y : Heat.Spine.SideOutcome x.D.N S,
      |u.centered f w z (fun o => S.readSide y (.inl o))| ≤ M) :
    ∫ ω, u.side f w z ω *
        (∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future)^2 ∂Path.law x.D ≤
      (Sides.price w.length a0)^2 * u.late f w a b z := by
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hfree : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    infer_instance
  have hν : IsFiniteMeasure x.future := by
    let _ := hfree
    unfold ShortCase.future
    infer_instance
  let P := Sides.price w.length a0
  let G (l r : Level) (ω : Path.Point x.D) :=
    Moving.envelope (ShortRun.upperClock f) x.future (fun q => u.forecast f w z q ω) l r
  let J (ω : Path.Point x.D) := ∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future
  have hForecast : Measurable (Function.uncurry (u.forecast f w z)) :=
    Moving.forecastDiff_meas hN f.ht.1 (u.lo w z) (u.hi w z)
  have hForecastBound (q : Level) (ω : Path.Point x.D) :
      |u.forecast f w z q ω| ≤ 8 :=
    Moving.forecastDiff_bound hN f.ht.1 (u.lo w z) (u.hi w z) q ω
  have hGmeas (l r : Level) : Measurable (G l r) := smp_total_meas hForecast l r
  let C := 4 * 8 * x.future.real univ
  have hC : 0 ≤ C := by positivity
  have hGb (l r : Level) (ω : Path.Point x.D) : |G l r ω| ≤ C :=
    smp_env_bound (L := ShortRun.upperClock f) (ν := x.future)
      (SKSharp.Heat.Sites.placementClock_mass x.D f.hc x.geometry.2.2.1)
      (hForecast.comp (measurable_id.prodMk measurable_const)) (by norm_num)
      (fun q => hForecastBound q ω) l r
  have hJ (ω : Path.Point x.D) : |J ω| ≤ P * G l b ω := by
    have hfi : Integrable (fun q => u.forecast f w z q ω) x.future :=
      Integrable.of_bound
        ((hForecast.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        8 (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hForecastBound q ω)
    exact hChange.interval_bound hlb hfi
  obtain ⟨hRm, hRb⟩ := smp_prefix_facts u f w z S M hM
  have hInt : Integrable (fun ω => u.side f w z ω *
      (G a b ω ^ 2 + G (u.hi w z) b ω ^ 2)) (Path.law x.D) := by
    have hsm : AEStronglyMeasurable (u.side f w z) (Path.law x.D) :=
      hRm.aestronglyMeasurable.congr hPre
    refine Integrable.of_bound (hsm.mul (((hGmeas a b).pow_const 2).add
      ((hGmeas (u.hi w z) b).pow_const 2)).aestronglyMeasurable) (M * (C^2 + C^2)) ?_
    filter_upwards [hPre] with ω hω
    have h1 : |u.side f w z ω| ≤ M := by
      have := hRb ω
      rw [hω] at this
      exact this
    have h2 : G a b ω ^ 2 ≤ C^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb a b ω) 2
    have h3 : G (u.hi w z) b ω ^ 2 ≤ C^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb _ b ω) 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (G a b ω))
      (sq_nonneg (G (u.hi w z) b ω)))]
    exact mul_le_mul h1 (add_le_add h2 h3) (add_nonneg (sq_nonneg _) (sq_nonneg _)) hM0
  show ∫ ω, u.side f w z ω * (J ω)^2 ∂Path.law x.D ≤
    P^2 * ∫ ω, u.side f w z ω * (G a b ω ^ 2 + G (u.hi w z) b ω ^ 2) ∂Path.law x.D
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (smp_side_nonneg u f w z ω) (sq_nonneg _))
    (hInt.const_mul _) (ae_of_all _ fun ω => ?_)
  have hP : 0 ≤ P := (Sides.price_pos w.length a0).le
  have h1 : J ω ^ 2 ≤ (P * G l b ω)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hJ ω) 2
  have h2 : G l b ω ^ 2 ≤ G a b ω ^ 2 + G (u.hi w z) b ω ^ 2 := by
    rcases hl with rfl | rfl
    · nlinarith [sq_nonneg (G (u.hi w z) b ω)]
    · nlinarith [sq_nonneg (G a b ω)]
  have h3 : J ω ^ 2 ≤ P^2 * (G a b ω ^ 2 + G (u.hi w z) b ω ^ 2) := by
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hs := smp_side_nonneg u f w z ω
  calc u.side f w z ω * J ω ^ 2
      ≤ u.side f w z ω * (P^2 * (G a b ω ^ 2 + G (u.hi w z) b ω ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 hs
    _ = P^2 * (u.side f w z ω * (G a b ω ^ 2 + G (u.hi w z) b ω ^ 2)) := by ring

private lemma smp_dirCost_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (z : Z) (S : u.Net w)
    (j : Twig.Label (u.len w)) : 0 ≤ u.dirCost f w z S j :=
  integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

private lemma smp_chart_bound {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (z : Z)
    (S : u.Net w) (j : Twig.Label (u.len w)) (l a b : Level) (a0 : ℕ) (g : Level → ℝ)
    (hlb : l ≤ b) (hl : l = a ∨ l = u.hi w z) (hPre : u.Prefix f w z S)
    (hChange : Moving.Change (ShortRun.upperClock f) (Sides.price w.length a0) g) :
    |u.sideRead f w z S (fun ω y => ShortRun.sideSlope u w z S j ω y *
      ∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future)| ≤
      Sides.price w.length a0 * (u.dirCost f w z S j + u.late f w a b z) := by
  obtain ⟨M', hM'⟩ := (Set.finite_range (fun g => |u.centered f w z g|)).bddAbove
  let M := max M' 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ y : Heat.Spine.SideOutcome x.D.N S,
      |u.centered f w z (fun o => S.readSide y (.inl o))| ≤ M := fun y =>
    (hM' ⟨_, rfl⟩).trans (le_max_left _ _)
  have h1 := smp_mixed_pair_bound u f w z S j l b a0 g hlb hPre hChange M hM0 hM
  have h2 := smp_E_bound u f w z S l a b a0 g hlb hl hPre hChange M hM0 hM
  set E := ∫ ω, u.side f w z ω *
        (∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future)^2 ∂Path.law x.D
  set D := u.dirCost f w z S j
  set L := u.late f w a b z
  set P := Sides.price w.length a0
  have hP : 0 ≤ P := (Sides.price_pos w.length a0).le
  have hD : 0 ≤ D := smp_dirCost_nonneg u f w z S j
  have hL : 0 ≤ L := smp_late_nonneg u f w a b z
  have hE : Real.sqrt E ≤ P * Real.sqrt L := by
    calc Real.sqrt E ≤ Real.sqrt (P^2 * L) := Real.sqrt_le_sqrt h2
      _ = P * Real.sqrt L := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP]
  have hsD := Real.sq_sqrt hD
  have hsL := Real.sq_sqrt hL
  have hy : Real.sqrt D * Real.sqrt L ≤ D + L := by
    nlinarith [sq_nonneg (Real.sqrt D - Real.sqrt L), Real.sqrt_nonneg D, Real.sqrt_nonneg L]
  calc _ ≤ Real.sqrt D * Real.sqrt E := h1
    _ ≤ Real.sqrt D * (P * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
    _ = P * (Real.sqrt D * Real.sqrt L) := by ring
    _ ≤ P * (D + L) := mul_le_mul_of_nonneg_left hy hP

private lemma smp_price_mono (d : ℕ) {a k : ℕ} (h : a ≤ k) :
    Sides.price d a ≤ Sides.price d k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

public theorem ShortShiftMixedPay : SKSharp.ShortShiftMixedPayStatement := by
  unfold SKSharp.ShortShiftMixedPayStatement SKSharp.ShortThen
  intro Z _ s a
  refine Filter.eventually_atTop.2 ⟨a, fun k hk => Filter.Eventually.of_forall
    fun n x _ u _ f w _ hP => ?_⟩
  rcases hP with ⟨_, hMixed⟩
  change u.SlicesFor f w k (fun e => e.mixed)
  unfold ShortRun.SlicesFor
  intro U hU d R hreg e he
  obtain ⟨t, ht, hCharts⟩ := hMixed d R hreg e he
  refine ⟨[t], ?_⟩
  unfold ShortRun.Slice
  refine ⟨by simp, ?_, ?_⟩
  · intro y hy
    have : y = t := by simpa using hy
    simpa [this] using ht
  · refine Heat.Placement.SlotsAE.mono _ id hCharts ?_
    intro τ hτ
    obtain ⟨a', b', hall⟩ := hτ
    refine ⟨a', b', a', b', ?_⟩
    filter_upwards [hall, hU] with z hz hcov
    obtain ⟨hU0, hcov⟩ := hcov
    have hPk : 0 ≤ Sides.price w.length k := (Sides.price_pos w.length k).le
    have hPak : Sides.price w.length a ≤ Sides.price w.length k := smp_price_mono _ hk
    have hL0 : 0 ≤ u.late f w a' b' z := smp_late_nonneg u f w a' b' z
    have hJ0 : 0 ≤ u.joins f w R [t] τ U z := smp_joins_nonneg u f w R [t] τ U z hU0
    unfold ShortRun.MixedChart at hz
    rcases hz with h0 | ⟨S, j, l, g, hPre, hAv, hl, hhl, hlb, hCh, hX⟩
    · rw [h0, abs_zero]
      positivity
    · rw [hX]
      have hB := smp_chart_bound u f w z S j l a' b' a g hlb hl hPre hCh
      have hD : u.dirCost f w z S j ≤ u.joins f w R [t] τ U z := by
        have hsum : 0 ≤ ((R.freeSlots.diff [t]).map (fun y => u.early f w (τ y) z)).sum :=
          List.sum_nonneg fun y hy => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
            exact smp_early_nonneg u f w _ z
        unfold ShortRun.joins
        rcases hAv with hPC | ⟨t', ht', hE⟩
        · obtain ⟨arm, K, hK, jj, hXc⟩ := hPC
          have := hcov arm K hK jj
          rw [hXc]
          linarith
        · rw [hE]
          have hmem : u.early f w (τ t') z ∈
              (R.freeSlots.diff [t]).map (fun y => u.early f w (τ y) z) :=
            List.mem_map_of_mem ht'
          have := List.single_le_sum (fun y hy => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
            exact smp_early_nonneg u f w _ z) _ hmem
          linarith
      have hD0 : 0 ≤ u.dirCost f w z S j := smp_dirCost_nonneg u f w z S j
      have hPa : 0 ≤ Sides.price w.length a := (Sides.price_pos w.length a).le
      calc _ ≤ Sides.price w.length a * (u.dirCost f w z S j + u.late f w a' b' z) := hB
        _ ≤ Sides.price w.length k * (u.dirCost f w z S j + u.late f w a' b' z) :=
          mul_le_mul_of_nonneg_right hPak (add_nonneg hD0 hL0)
        _ ≤ Sides.price w.length k * (u.joins f w R [t] τ U z + u.late f w a' b' z +
            u.late f w a' b' z) :=
          mul_le_mul_of_nonneg_left (by linarith) hPk

end SKSharp.Short.Proofs
