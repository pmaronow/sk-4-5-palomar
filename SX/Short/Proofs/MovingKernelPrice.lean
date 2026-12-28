module
public import SX.Short.Statements.MovingKernel

namespace SKSharp.Short.Proofs

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open SKSharp SKSharp.Scalar SKSharp.UpperFlank

private theorem physLaw_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem pathLaw_prob (D : Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  have := physLaw_prob D
  refine ⟨?_⟩
  exact (Measure.completion_apply (physicalLaw D) univ).trans measure_univ

private theorem centeredSelf_abs_le_one' (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have h1 := QuantitativeFollowup.vectorSelfOverlap_bounds (n := D.N) D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have h2 : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _
  change |selfOverlap D q z - expectedSelfOverlap D q| ≤ 1
  rw [abs_le]
  constructor <;> simp only [selfOverlap] <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem centeredSelf_joint' (D : Trial) :
    Measurable (Function.uncurry (centeredSelf D)) := by
  have h1 := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun p : Level × Sample D => ((p.1 : Level) : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hE : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) _ _ _ _ _).measurable
  have h2 := (h1.add hq).sub (hE.comp measurable_fst)
  convert h2 using 1
  funext p
  simp [Function.uncurry, centeredSelf, selfOverlap, QuantitativeFollowup.vectorCenteredSelfOverlap]

private theorem centeredSelf_pair' (D : Trial) :
    Measurable (fun w : Level × Sample D => centeredSelf D w.1 w.2) :=
  centeredSelf_joint' D

private theorem centeredSelf_pair_path (D : Trial) :
    Measurable (fun w : Level × SKSharp.Path.Point D => centeredSelf D w.1 w.2) := by
  have hle : (inferInstance : MeasurableSpace (Sample D)) ≤
      (inferInstance : MeasurableSpace (SKSharp.Path.Point D)) :=
    fun s hs => hs.nullMeasurableSet
  have hid : @Measurable (SKSharp.Path.Point D) (Sample D) inferInstance inferInstance
      (fun p => p) :=
    fun s hs => hs.nullMeasurableSet
  have hcomp := (centeredSelf_pair' D).comp (measurable_fst.prodMk (hid.comp measurable_snd))
  exact hcomp

private abbrev completedSpace' {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) :
    MeasurableSpace Ω :=
  @NullMeasurableSpace.instMeasurableSpace Ω m μ

private abbrev completedMeasure' {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) :
    @Measure Ω (completedSpace' μ) :=
  μ.completion

private theorem integral_completion_eq' {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable[completedSpace' μ] f) :
    (∫ x, f x ∂completedMeasure' μ) = ∫ x, f x ∂μ := by
  have hm : m₀ ≤ completedSpace' μ :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : (completedMeasure' μ).trim hm = μ := by
    apply Measure.ext
    intro s hs
    exact trim_measurableSet_eq hm hs
  have ha : AEStronglyMeasurable f μ :=
    (show NullMeasurable f μ from hf).aemeasurable.aestronglyMeasurable
  rw [← htrim] at ha
  simpa only [htrim] using integral_trim_ae hm ha

private theorem integrable_mul_pair {ν : Measure Level} [IsFiniteMeasure ν] {F pair : Level → ℝ}
    (hF : Measurable F) (M : ℝ) (hFM : ∀ y, ‖F y‖ ≤ M) (hp : Measurable pair) (B : ℝ)
    (hpB : ∀ y, ‖pair y‖ ≤ B) :
    Integrable (fun y => F y * pair y) ν := by
  refine Integrable.of_bound (hF.mul hp).aestronglyMeasurable (M * B) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul (hFM y) (hpB y) (norm_nonneg _) ((norm_nonneg _).trans (hFM y))

private theorem norm_kmul {k x M : ℝ} (hk : |k| ≤ 1) (hx : ‖x‖ ≤ M) : ‖k * x‖ ≤ M := by
  rw [norm_mul, Real.norm_eq_abs]
  calc |k| * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = ‖x‖ := one_mul _
    _ ≤ M := hx

private theorem rem_split (β : ℝ) (μ : Paper.ParisiMeasure) (A Aa Ab Z : ℝ)
    (h1 : A ≤ Aa) (h2 : Aa ≤ Ab) :
    movingKernelRemainder β μ A Ab Z - movingKernelRemainder β μ A Aa Z =
      movingKernelRemainder β μ Aa Ab Z := by
  have hind : (Ico A Ab).indicator (movingKernelStep β μ) Z -
      (Ico A Aa).indicator (movingKernelStep β μ) Z =
      (Ico Aa Ab).indicator (movingKernelStep β μ) Z := by
    rcases lt_or_ge Z Aa with hZ | hZ
    · by_cases hA : A ≤ Z
      · have m1 : Z ∈ Ico A Aa := ⟨hA, hZ⟩
        have m2 : Z ∈ Ico A Ab := ⟨hA, lt_of_lt_of_le hZ h2⟩
        have m3 : Z ∉ Ico Aa Ab := fun h => absurd h.1 (not_le.mpr hZ)
        rw [indicator_of_mem m1, indicator_of_mem m2, indicator_of_notMem m3]; ring
      · have m1 : Z ∉ Ico A Aa := fun h => hA h.1
        have m2 : Z ∉ Ico A Ab := fun h => hA h.1
        have m3 : Z ∉ Ico Aa Ab := fun h => absurd h.1 (not_le.mpr hZ)
        rw [indicator_of_notMem m1, indicator_of_notMem m2, indicator_of_notMem m3]; ring
    · have m1 : Z ∉ Ico A Aa := fun h => absurd h.2 (not_lt.mpr hZ)
      by_cases hb : Z < Ab
      · have m2 : Z ∈ Ico A Ab := ⟨h1.trans hZ, hb⟩
        have m3 : Z ∈ Ico Aa Ab := ⟨hZ, hb⟩
        rw [indicator_of_notMem m1, indicator_of_mem m2, indicator_of_mem m3]; ring
      · have m2 : Z ∉ Ico A Ab := fun h => hb h.2
        have m3 : Z ∉ Ico Aa Ab := fun h => hb h.2
        rw [indicator_of_notMem m1, indicator_of_notMem m2, indicator_of_notMem m3]; ring
  unfold movingKernelRemainder
  linear_combination hind

private abbrev KSlope (D : Trial) (u y : Level) : ℝ :=
  movingKernelSlope (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D u : ℝ)
    (varianceMap D y : ℝ)

private theorem cauchy_bound {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (path F : Ω → ℝ) (sz b0 : ℝ) (hsz : 0 ≤ sz) (hb0 : 0 ≤ b0)
    (hpath : MemLp path 2 Q) (hp2 : ∫ ω, path ω ^ 2 ∂Q ≤ sz ^ 2)
    (hF : MemLp F 2 Q) (hF2 : ∫ ω, F ω ^ 2 ∂Q ≤ b0 ^ 2) :
    |∫ ω, path ω * F ω ∂Q| ≤ sz * b0 := by
  have hXnn : 0 ≤ ∫ ω, path ω ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  have hYnn : 0 ≤ ∫ ω, F ω ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  have hp2' : MemLp (fun ω => |path ω|) (ENNReal.ofReal 2) Q := by
    have e : ENNReal.ofReal 2 = 2 := by simp
    rw [e]
    simpa [Real.norm_eq_abs] using hpath.norm
  have hF2' : MemLp (fun ω => |F ω|) (ENNReal.ofReal 2) Q := by
    have e : ENNReal.ofReal 2 = 2 := by simp
    rw [e]
    simpa [Real.norm_eq_abs] using hF.norm
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Q) (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (f := fun ω => |path ω|) (g := fun ω => |F ω|)
    (ae_of_all _ fun ω => abs_nonneg _) (ae_of_all _ fun ω => abs_nonneg _) hp2' hF2'
  simp only [Real.rpow_two, sq_abs] at hCS
  have hX : (∫ ω, path ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ sz := by
    calc (∫ ω, path ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ (sz ^ 2) ^ (1 / (2:ℝ)) :=
          Real.rpow_le_rpow hXnn hp2 (by norm_num)
      _ = sz := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hsz]
  have hY : (∫ ω, F ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ b0 := by
    calc (∫ ω, F ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ (b0 ^ 2) ^ (1 / (2:ℝ)) :=
          Real.rpow_le_rpow hYnn hF2 (by norm_num)
      _ = b0 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hb0]
  have hmain : ∫ ω, |path ω| * |F ω| ∂Q ≤ sz * b0 :=
    hCS.trans (mul_le_mul hX hY (Real.rpow_nonneg hYnn _) hsz)
  calc |∫ ω, path ω * F ω ∂Q| = ‖∫ ω, path ω * F ω ∂Q‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖path ω * F ω‖ ∂Q := norm_integral_le_integral_norm _
    _ = ∫ ω, |path ω| * |F ω| ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ sz * b0 := hmain

private theorem fubini_pair {Ω : Type} [MeasurableSpace Ω] (μ : Measure Level) [IsFiniteMeasure μ]
    (Q : Measure Ω) [IsFiniteMeasure Q]
    (path : Ω → ℝ) (cS : Level → Ω → ℝ) (hcs : Measurable (fun w : Level × Ω => cS w.1 w.2))
    (hcs1 : ∀ q ω, |cS q ω| ≤ 1) (hpath : MemLp path 2 Q)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1)
    (pair : Level → ℝ) (hpair : ∀ q, pair q = ∫ ω, path ω * cS q ω ∂Q) :
    ∫ q, a q * pair q ∂μ = ∫ ω, path ω * (∫ q, a q * cS q ω ∂μ) ∂Q := by
  have hP2 : MemLp (fun z : Level × Ω => path z.2) 2 (μ.prod Q) := hpath.comp_snd μ
  have hint : Integrable (fun z : Level × Ω => a z.1 * (path z.2 * cS z.1 z.2)) (μ.prod Q) := by
    refine Integrable.mono' (hP2.integrable (by norm_num)).norm ?_ (ae_of_all _ fun z => ?_)
    · exact (ha.comp measurable_fst).aestronglyMeasurable.mul
        (hP2.aestronglyMeasurable.mul hcs.aestronglyMeasurable)
    · have hn1 : ‖a z.1‖ ≤ 1 := by simpa [Real.norm_eq_abs] using ha1 z.1
      have hn2 : ‖cS z.1 z.2‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hcs1 z.1 z.2
      show ‖a z.1 * (path z.2 * cS z.1 z.2)‖ ≤ ‖path z.2‖
      rw [norm_mul, norm_mul]
      calc ‖a z.1‖ * (‖path z.2‖ * ‖cS z.1 z.2‖) ≤ 1 * (‖path z.2‖ * 1) :=
            mul_le_mul hn1 (mul_le_mul_of_nonneg_left hn2 (norm_nonneg _)) (by positivity)
              zero_le_one
        _ = ‖path z.2‖ := by ring
  have hswap := integral_integral_swap (μ := μ) (ν := Q)
    (f := fun q ω => a q * (path ω * cS q ω)) hint
  calc ∫ q, a q * pair q ∂μ
      = ∫ q, ∫ ω, a q * (path ω * cS q ω) ∂Q ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        show a q * pair q = ∫ ω, a q * (path ω * cS q ω) ∂Q
        rw [hpair q, integral_const_mul]
    _ = ∫ ω, ∫ q, a q * (path ω * cS q ω) ∂μ ∂Q := hswap
    _ = ∫ ω, path ω * (∫ q, a q * cS q ω ∂μ) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        show ∫ q, a q * (path ω * cS q ω) ∂μ = path ω * ∫ q, a q * cS q ω ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun q => by ring)

private theorem F_path_bound (D : Trial) (b0 : ℝ) (hpin : SKSharp.MovingPin D b0)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1) :
    MemLp (fun ω : SKSharp.Path.Point D => ∫ q, a q * centeredSelf D q ω ∂freeMeasure D) 2
      (SKSharp.Path.law D) ∧
    ∫ ω : SKSharp.Path.Point D, (∫ q, a q * centeredSelf D q ω ∂freeMeasure D) ^ 2
      ∂SKSharp.Path.law D ≤ b0 ^ 2 := by
  have := freeMeasure_finite_reserve D
  have := physLaw_prob D
  have := pathLaw_prob D
  obtain ⟨-, -, hFall⟩ := hpin
  obtain ⟨-, hFsq⟩ := hFall a ha ha1
  let F : Sample D → ℝ := fun p => ∫ q, a q * centeredSelf D q p ∂freeMeasure D
  have hFsq' : ∫ p, (F p) ^ 2 ∂physicalLaw D ≤ b0 ^ 2 := hFsq
  have hJ : Measurable (fun z : Sample D × Level => a z.2 * centeredSelf D z.2 z.1) := by
    have hJa : Measurable (fun z : Sample D × Level => a z.2) := ha.comp measurable_snd
    have hJb0 := (centeredSelf_pair' D).comp (measurable_swap (α := Sample D) (β := Level))
    have hJb : Measurable (fun z : Sample D × Level => centeredSelf D z.2 z.1) := hJb0
    exact hJa.mul hJb
  have hFm : Measurable F :=
    (hJ.stronglyMeasurable.integral_prod_right' (ν := freeMeasure D)).measurable
  have hFm' : Measurable[completedSpace' (physicalLaw D)] F :=
    hFm.mono (fun s hs => hs.nullMeasurableSet) le_rfl
  have hIntSq : ∫ ω, (F ω) ^ 2 ∂SKSharp.Path.law D = ∫ p, (F p) ^ 2 ∂physicalLaw D :=
    integral_completion_eq' (physicalLaw D) (fun ω => (F ω) ^ 2) (hFm'.pow_const 2)
  have hF2 : ∫ ω, (F ω) ^ 2 ∂SKSharp.Path.law D ≤ b0 ^ 2 := by
    rw [hIntSq]; exact hFsq'
  have hb : ∀ p, ‖F p‖ ≤ 1 * (freeMeasure D).real univ := fun p =>
    norm_integral_le_of_norm_le_const (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |a q| * |centeredSelf D q p| ≤ 1 * 1 :=
            mul_le_mul (ha1 q) (centeredSelf_abs_le_one' D q p) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hle : (inferInstance : MeasurableSpace (Sample D)) ≤
      (inferInstance : MeasurableSpace (SKSharp.Path.Point D)) :=
    fun s hs => hs.nullMeasurableSet
  have hFpt : Measurable (fun ω : SKSharp.Path.Point D => ∫ q, a q * centeredSelf D q ω ∂freeMeasure D) :=
    hFm.mono hle le_rfl
  have hFL2 : MemLp (fun ω : SKSharp.Path.Point D => ∫ q, a q * centeredSelf D q ω ∂freeMeasure D)
      2 (SKSharp.Path.law D) :=
    MemLp.of_bound hFpt.aestronglyMeasurable _ (ae_of_all _ hb)
  exact ⟨hFL2, hF2⟩

private theorem pair_bound (D : Trial) (b0 sz : ℝ) (hb0 : 0 ≤ b0) (hsz : 0 ≤ sz)
    (path : SKSharp.Path.Point D → ℝ) (hpath : MemLp path 2 (SKSharp.Path.law D))
    (hpath2 : ∫ ω, (path ω) ^ 2 ∂SKSharp.Path.law D ≤ sz ^ 2)
    (hpin : SKSharp.MovingPin D b0) (pair : Level → ℝ)
    (hpair : ∀ q, pair q = ∫ ω, path ω * centeredSelf D q ω ∂SKSharp.Path.law D)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1) :
    |∫ q, a q * pair q ∂freeMeasure D| ≤ sz * b0 := by
  have := freeMeasure_finite_reserve D
  have := pathLaw_prob D
  obtain ⟨hFm, hFsq⟩ := F_path_bound D b0 hpin a ha ha1
  rw [fubini_pair (freeMeasure D) (SKSharp.Path.law D) path (fun q ω => centeredSelf D q ω)
    (centeredSelf_pair_path D) (fun q ω => centeredSelf_abs_le_one' D q ω) hpath a ha ha1 pair
    hpair]
  exact cauchy_bound (SKSharp.Path.law D) path (fun ω => ∫ q, a q * centeredSelf D q ω ∂freeMeasure D)
    sz b0 hsz hb0 hpath hpath2 hFm hFsq

private theorem kernel_identity (D : Trial) (hclock : VarianceClockGeometry D)
    [IsFiniteMeasure (freeMeasure D)] (pair : Level → ℝ) (hpm : Measurable pair) (B : ℝ)
    (hpb : ∀ y, ‖pair y‖ ≤ B) (C : ℝ) (hbl : |blend D| ≤ 1)
    (hR : ∀ u v : Level, u ≤ v → ∀ y : Level,
      |trialSlopeRemainder D (blend D) u v y| ≤ C * ((varianceMap D v : ℝ) - varianceMap D u))
    (t a b : Level) (hta : t ≤ a) (hab : a ≤ b) (kern jmp : Level → ℝ)
    (hkern : ∀ u, kern u = ∫ y in Ioi t, KSlope D u y * pair y ∂freeMeasure D)
    (hjmp : ∀ u, jmp u = ∫ y in Ioo t u, trialKernelJumpWeight D (blend D) y * pair y
      ∂freeMeasure D) :
    -(blend D) * (kern b - kern a) - (jmp b - jmp a) =
      ∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) a b y * pair y ∂freeMeasure D := by
  have hc : WeakClock D := WeakClock.of_upper hclock
  have hβ : Real.sqrt (scalarSpeed D) ≠ 0 := (Real.sqrt_pos.mpr hc.2.2.1).ne'
  have hmono : Monotone (varianceMap D) := hc.2.2.2.2.1.monotone
  have hφ : Measurable (fun y : Level => (varianceMap D y : ℝ)) :=
    measurable_subtype_coe.comp hc.2.2.2.2.1.monotone.measurable
  obtain ⟨CK, hCK, hKb⟩ := movingKernelSlope_bounds (Real.sqrt (scalarSpeed D))
  have hKm : ∀ u : Level, Measurable (fun y : Level => KSlope D u y) := fun u =>
    (measurable_movingKernelSlope_old _ hβ (imageProfile D) _).comp hφ
  have hKB : ∀ u y : Level, ‖KSlope D u y‖ ≤ CK := fun u y => (hKb (imageProfile D) _ _).1
  have hpI : Integrable pair (freeMeasure D) :=
    Integrable.of_bound hpm.aestronglyMeasurable B (ae_of_all _ hpb)
  have hbl' : |-(blend D)| ≤ 1 := by rw [abs_neg]; exact hbl
  have hRneg : ∀ u v : Level, u ≤ v → ∀ y : Level,
      ‖trialSlopeRemainder D (-(blend D)) u v y‖ ≤
        C * ((varianceMap D v : ℝ) - varianceMap D u) := by
    intro u v huv y
    have e : trialSlopeRemainder D (-(blend D)) u v y =
        -(trialSlopeRemainder D (blend D) u v y) := by
      unfold trialSlopeRemainder; ring
    rw [e, norm_neg, Real.norm_eq_abs]
    exact hR u v huv y
  have hIA : ∀ u : Level, Integrable (fun y => -(blend D) * (KSlope D u y - KSlope D t y) * pair y)
      ((freeMeasure D).restrict (Ioi t)) := fun u =>
    integrable_mul_pair (((hKm u).sub (hKm t)).const_mul (-(blend D))) (2 * CK)
      (fun y => norm_kmul hbl' ((norm_sub_le _ _).trans (by linarith [hKB u y, hKB t y])))
      hpm B hpb
  have hIZ : Integrable (fun y => -(blend D) * KSlope D t y * pair y)
      ((freeMeasure D).restrict (Ioi t)) :=
    integrable_mul_pair ((hKm t).const_mul (-(blend D))) CK
      (fun y => norm_kmul hbl' (hKB t y)) hpm B hpb
  have hIE : ∀ u : Level, t ≤ u →
      Integrable (fun y => trialSlopeRemainder D (-(blend D)) t u y * pair y)
        ((freeMeasure D).restrict (Ioi t)) := fun u hu =>
    integrable_mul_pair (trialSlopeRemainder_measurable D hclock (-(blend D)) t u)
      (C * ((varianceMap D u : ℝ) - varianceMap D t)) (fun y => hRneg t u hu y) hpm B hpb
  have hAeq : ∀ u : Level, -(blend D) * kern u =
      (∫ y in Ioi t, -(blend D) * (KSlope D u y - KSlope D t y) * pair y ∂freeMeasure D) +
      ∫ y in Ioi t, -(blend D) * KSlope D t y * pair y ∂freeMeasure D := by
    intro u
    rw [hkern u, ← integral_const_mul, ← integral_add (hIA u) hIZ]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    ring
  have hTri : ∀ u : Level, t ≤ u →
      (∫ y in Ioi t, -(blend D) * (KSlope D u y - KSlope D t y) * pair y ∂freeMeasure D) =
      (∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) t u y * pair y ∂freeMeasure D) -
        ∫ y in Ioo t u, trialKernelJumpWeight D (-(blend D)) y * pair y ∂freeMeasure D :=
    fun u hu => trialKernelSlope_triangle_split D hc (-(blend D)) t u hu (freeMeasure D) pair hpI
  have hJneg : ∀ u : Level,
      ∫ y in Ioo t u, trialKernelJumpWeight D (-(blend D)) y * pair y ∂freeMeasure D = -(jmp u) := by
    intro u
    rw [hjmp u, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    unfold trialKernelJumpWeight
    ring
  have h1 : (varianceMap D t : ℝ) ≤ varianceMap D a := hmono hta
  have h2 : (varianceMap D a : ℝ) ≤ varianceMap D b := hmono hab
  have hEdiff : (∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) t b y * pair y ∂freeMeasure D) -
      (∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) t a y * pair y ∂freeMeasure D) =
      ∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) a b y * pair y ∂freeMeasure D := by
    rw [← integral_sub (hIE b (hta.trans hab)) (hIE a hta)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hs := rem_split (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D t : ℝ)
      (varianceMap D a : ℝ) (varianceMap D b : ℝ) (varianceMap D y : ℝ) h1 h2
    unfold trialSlopeRemainder
    linear_combination (-(blend D) * pair y) * hs
  rw [← hEdiff, mul_sub]
  have e1 := hAeq a
  have e2 := hAeq b
  have f1 := hTri a hta
  have f2 := hTri b (hta.trans hab)
  have g1 := hJneg a
  have g2 := hJneg b
  linarith

private theorem final_bound (D : Trial) (hclock : VarianceClockGeometry D)
    [IsFiniteMeasure (freeMeasure D)] (b0 sz C : ℝ) (hb0 : 0 ≤ b0) (hsz : 0 ≤ sz) (hC : 0 ≤ C)
    (path : SKSharp.Path.Point D → ℝ) (hpath : MemLp path 2 (SKSharp.Path.law D))
    (hpath2 : ∫ ω, (path ω) ^ 2 ∂SKSharp.Path.law D ≤ sz ^ 2)
    (hpin : SKSharp.MovingPin D b0) (pair : Level → ℝ)
    (hpair : ∀ q, pair q = ∫ ω, path ω * centeredSelf D q ω ∂SKSharp.Path.law D)
    (t a b : Level) (_hta : t ≤ a) (hab : a ≤ b)
    (hRab : ∀ y, |trialSlopeRemainder D (-(blend D)) a b y| ≤
      C * ((varianceMap D b : ℝ) - varianceMap D a)) :
    |∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) a b y * pair y ∂freeMeasure D| ≤
      C * ((varianceMap D b : ℝ) - varianceMap D a) * (sz * b0) := by
  have hc : WeakClock D := WeakClock.of_upper hclock
  have hab' : (varianceMap D a : ℝ) ≤ varianceMap D b := hc.2.2.2.2.1.monotone hab
  have hΔ : 0 ≤ (varianceMap D b : ℝ) - varianceMap D a := by linarith
  have hRm : Measurable (fun y => trialSlopeRemainder D (-(blend D)) a b y) :=
    trialSlopeRemainder_measurable D hclock _ a b
  have hint_eq : ∫ y in Ioi t, trialSlopeRemainder D (-(blend D)) a b y * pair y ∂freeMeasure D =
      ∫ y, (Ioi t).indicator (fun y => trialSlopeRemainder D (-(blend D)) a b y) y * pair y
        ∂freeMeasure D := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Ioi t
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  rw [hint_eq]
  have hgm : Measurable ((Ioi t).indicator (fun y => trialSlopeRemainder D (-(blend D)) a b y)) :=
    hRm.indicator measurableSet_Ioi
  have hgb : ∀ y, |(Ioi t).indicator (fun y => trialSlopeRemainder D (-(blend D)) a b y) y| ≤
      C * ((varianceMap D b : ℝ) - varianceMap D a) := by
    intro y
    by_cases hy : y ∈ Ioi t
    · rw [Set.indicator_of_mem hy]; exact hRab y
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact mul_nonneg hC hΔ
  rcases eq_or_lt_of_le (mul_nonneg hC hΔ) with hK | hK
  · have hg0 : ∀ y, (Ioi t).indicator (fun y => trialSlopeRemainder D (-(blend D)) a b y) y = 0 :=
      fun y => abs_eq_zero.mp (le_antisymm (by have := hgb y; linarith) (abs_nonneg _))
    simp only [hg0, zero_mul, integral_zero, abs_zero]
    rw [← hK]
    simp
  · set g := (Ioi t).indicator (fun y => trialSlopeRemainder D (-(blend D)) a b y) with hg
    set Δ := (varianceMap D b : ℝ) - varianceMap D a with hΔdef
    have hKne : C * Δ ≠ 0 := hK.ne'
    have hC0 : C ≠ 0 := left_ne_zero_of_mul hKne
    have hΔ0 : Δ ≠ 0 := right_ne_zero_of_mul hKne
    have ha'm : Measurable (fun y => g y / (C * Δ)) := hgm.div_const _
    have ha'1 : ∀ y, |g y / (C * Δ)| ≤ 1 := by
      intro y
      rw [abs_div, abs_of_pos hK, div_le_one hK]
      exact hgb y
    have hgeq : ∫ y, g y * pair y ∂freeMeasure D =
        (C * Δ) * ∫ y, (g y / (C * Δ)) * pair y ∂freeMeasure D := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      field_simp
    rw [hgeq, abs_mul, abs_of_pos hK]
    have hpb := pair_bound D b0 sz hb0 hsz path hpath hpath2 hpin pair hpair
      (fun y => g y / (C * Δ)) ha'm ha'1
    exact mul_le_mul_of_nonneg_left hpb hK.le

public theorem MovingKernelPrice : SKSharp.MovingKernelPriceStatement := by
  unfold SKSharp.MovingKernelPriceStatement SKSharp.MovingAfter
  intro H s j
  obtain ⟨C, hC, hR⟩ := H s
  filter_upwards [Filter.eventually_ge_atTop ⌈C⌉₊] with k hk
  refine Filter.Eventually.of_forall (fun n x f h d hF => ?_)
  obtain ⟨hpin, hcol⟩ := hF
  have hpin' : SKSharp.MovingPin x.D (x.r ^ (7/5:ℝ)) := hpin
  obtain ⟨hpm, hpath, hpath2, hpb, -, -⟩ := hcol
  have hclock : VarianceClockGeometry x.D := x.geometry.2.1
  have := freeMeasure_finite_reserve x.D
  have hc : WeakClock x.D := WeakClock.of_upper hclock
  have hρ : 0 < x.D.ρ := hclock.1.1
  have hbl : |SKSharp.blend x.D| ≤ 1 := by
    obtain ⟨h0, h1⟩ := SKSharp.blendRange x.D hρ
    rw [abs_le]
    constructor <;> linarith
  have hr : 0 ≤ x.r := (SKSharp.radius_pos x.D.positiveSize).le
  have hb0 : 0 ≤ x.r ^ (7/5:ℝ) := Real.rpow_nonneg hr _
  have hsz : 0 ≤ d.size := Real.sqrt_nonneg _
  have hpbn : ∀ y, ‖d.pair y‖ ≤ 2 * d.size := fun y => by
    rw [Real.norm_eq_abs]; exact hpb y
  have hP : C ≤ SKSharp.Sides.price h k := by
    have h1 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : C ≤ ((⌈C⌉₊ : ℕ) : ℝ) := Nat.le_ceil C
    have h3 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h4 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k * (h + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
    unfold SKSharp.Sides.price
    linarith
  have hRn : ∀ a b : Level, a ≤ b → ∀ y : Level,
      |trialSlopeRemainder x.D (SKSharp.blend x.D) a b y| ≤
        C * ((varianceMap x.D b : ℝ) - varianceMap x.D a) :=
    fun a b hab y => hR n x a b hab y
  dsimp only [SKSharp.movingKernelPrice]
  intro a ha b hb
  have hta : d.t ≤ a := ha.1
  have hab : a ≤ b := hb.1
  have hid := kernel_identity x.D hclock d.pair hpm (2 * d.size) hpbn C hbl hRn d.t a b hta hab
    d.kernel d.jump (fun u => rfl) (fun u => rfl)
  have hRneg : ∀ y, |trialSlopeRemainder x.D (-(SKSharp.blend x.D)) a b y| ≤
      C * ((varianceMap x.D b : ℝ) - varianceMap x.D a) := fun y => by
    have e : trialSlopeRemainder x.D (-(SKSharp.blend x.D)) a b y =
        -(trialSlopeRemainder x.D (SKSharp.blend x.D) a b y) := by
      unfold trialSlopeRemainder; ring
    rw [e, abs_neg]
    exact hRn a b hab y
  have hfb := final_bound x.D hclock (x.r ^ (7/5:ℝ)) d.size C hb0 hsz hC d.path hpath hpath2
    hpin' d.pair (fun q => rfl) d.t a b hta hab hRneg
  rw [hid]
  refine hfb.trans ?_
  have hmono : (varianceMap x.D a : ℝ) ≤ varianceMap x.D b := hc.2.2.2.2.1.monotone hab
  have hΔ : 0 ≤ (varianceMap x.D b : ℝ) - varianceMap x.D a := by linarith
  have hkey : C * d.size ≤ SKSharp.Sides.price h k * (1 + d.size) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) hsz]
  have hm := mul_le_mul_of_nonneg_right hkey (mul_nonneg hΔ hb0)
  show C * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * (d.size * x.r ^ (7/5:ℝ)) ≤
    SKSharp.Sides.price h k * (1 + d.size) * ((varianceMap x.D b : ℝ) - varianceMap x.D a) *
      x.r ^ (7/5:ℝ)
  nlinarith [hm]

end

end SKSharp.Short.Proofs
