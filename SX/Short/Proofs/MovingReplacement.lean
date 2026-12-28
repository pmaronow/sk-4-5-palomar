module
public import SX.Short.Statements.MovingPrices
public import URankScale

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open SKSharp SKSharp.UpperFlank Heat Heat.Spine Scalar

noncomputable section

private theorem mr_physLaw_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem mr_pathLaw_prob (D : Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  have := mr_physLaw_prob D
  refine ⟨?_⟩
  exact (Measure.completion_apply (physicalLaw D) univ).trans measure_univ

private abbrev mrSpace {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) :
    MeasurableSpace Ω :=
  @NullMeasurableSpace.instMeasurableSpace Ω m μ

private abbrev mrMeasure {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) :
    @Measure Ω (mrSpace μ) :=
  μ.completion

private theorem mr_completion_eq {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable[mrSpace μ] f) :
    (∫ x, f x ∂mrMeasure μ) = ∫ x, f x ∂μ := by
  have hm : m₀ ≤ mrSpace μ :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : (mrMeasure μ).trim hm = μ := by
    apply Measure.ext
    intro s hs
    exact trim_measurableSet_eq hm hs
  have ha : AEStronglyMeasurable f μ :=
    (show NullMeasurable f μ from hf).aemeasurable.aestronglyMeasurable
  rw [← htrim] at ha
  simpa only [htrim] using integral_trim_ae hm ha

private theorem mr_compl_int (D : Trial) (f : Sample D → ℝ)
    (hf : Measurable (fun ω : SKSharp.Path.Point D => f ω)) :
    (∫ ω, f ω ∂SKSharp.Path.law D) = ∫ ω, f ω ∂physicalLaw D :=
  mr_completion_eq (physicalLaw D) f hf

private theorem mr_lift (D : Trial) {f : Sample D → ℝ} (hf : Measurable f) :
    Measurable (fun ω : SKSharp.Path.Point D => f ω) :=
  fun _ hs => (hf hs).nullMeasurableSet

private theorem mr_raw_meas (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => rawPlanted D q z) := by
  have hm : Measurable (fun z : Sample D => (q, z)) := measurable_const.prodMk measurable_id
  have h := (rawPlanted_joint D).comp hm
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h

private theorem mr_jsa_measurable (D : Trial) {h : ℕ}
    (t : JointTimes h) (G : JointTest h D.N) :
    Measurable (jointSideAverage D t G) := by
  let S := Heat.Placement.comb (jointPast t.1)
  let _ := Heat.CompactShape.forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hm : Measurable (fun ω => ∫ z, G (fun o => readSideName D S z (.inl o))
      ∂S.trialSideKernel D ω) :=
    (StronglyMeasurable.integral_kernel (κ := S.trialSideKernel D)
      (measurable_of_finite _).stronglyMeasurable).measurable
  exact hm.comp (Path.measurable_sample D)

private theorem mr_jsa_bound (D : Trial) {h : ℕ}
    (t : JointTimes h) (G : JointTest h D.N) :
    ∃ M : ℝ, ∀ ω, |jointSideAverage D t G ω| ≤ M := by
  let S := Heat.Placement.comb (jointPast t.1)
  let _ := Heat.CompactShape.forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hmk : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  obtain ⟨M, hM⟩ := (Set.finite_range
    (fun y : SideOutcome D.N S => |G (fun o => readSideName D S y (.inl o))|)).bddAbove
  refine ⟨M, fun ω => ?_⟩
  have hprob : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) ω
  calc
    |jointSideAverage D t G ω|
        ≤ ∫ y, |G (fun o => readSideName D S y (.inl o))| ∂S.trialSideKernel D ω :=
          abs_integral_le_integral_abs
    _ ≤ M := by
      let μ := (S.trialSideKernel D) ω
      have hI : Integrable (fun y : SideOutcome D.N S =>
          |G (fun o => readSideName D S y (.inl o))|) μ :=
        Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable M
          (.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            exact hM ⟨y, rfl⟩)
      calc
        _ ≤ ∫ y, (M : ℝ) ∂μ := integral_mono hI (integrable_const M)
          (fun y => hM ⟨y, rfl⟩)
        _ = M := by simp [μ]

private theorem mr_cauchy {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hf0 : 0 ≤ᵐ[ν] f) (hg0 : 0 ≤ᵐ[ν] g) :
    (∫ ω, f ω * g ω ∂ν) ≤
      √(∫ ω, f ω ^ 2 ∂ν) * √(∫ ω, g ω ^ 2 ∂ν) := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf0 hg0
      (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)

private theorem mr_pair_cauchy (D : Trial) (a : SKSharp.Path.Point D → ℝ)
    (ha : Measurable a) (Ma : ℝ) (hMa : ∀ ω, |a ω| ≤ Ma)
    (ρ : Sample D → ℝ) (hρ : Measurable ρ) (Mρ : ℝ) (hMρ : ∀ p, |ρ p| ≤ Mρ) (y : Level) :
    |(∫ ω, a ω * rawPlanted D y ω ∂SKSharp.Path.law D) -
        ∫ p, ρ p * rawPlanted D y p ∂physicalLaw D| ≤
      √(∫ p, (a p - ρ p)^2 ∂physicalLaw D) *
        √(∫ p, (rawPlanted D y p)^2 ∂physicalLaw D) := by
  have := mr_pathLaw_prob D
  have hraw : Measurable (fun p : Sample D => rawPlanted D y p) := mr_raw_meas D y
  have hrawQ := mr_lift D hraw
  have hρQ := mr_lift D hρ
  have hrb : ∀ p, |rawPlanted D y p| ≤ 4 := rawPlanted_bound D y
  have e1 : (∫ p, ρ p * rawPlanted D y p ∂physicalLaw D) =
      ∫ ω, ρ ω * rawPlanted D y ω ∂SKSharp.Path.law D :=
    (mr_compl_int D _ (hρQ.mul hrawQ)).symm
  have iA : Integrable (fun ω : SKSharp.Path.Point D => a ω * rawPlanted D y ω)
      (SKSharp.Path.law D) :=
    Integrable.of_bound (ha.mul hrawQ).aestronglyMeasurable (Ma * 4) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMa ω) (hrb ω) (abs_nonneg _) ((abs_nonneg _).trans (hMa ω)))
  have iB : Integrable (fun ω : SKSharp.Path.Point D => ρ ω * rawPlanted D y ω)
      (SKSharp.Path.law D) :=
    Integrable.of_bound (hρQ.mul hrawQ).aestronglyMeasurable (Mρ * 4) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMρ ω) (hrb ω) (abs_nonneg _) ((abs_nonneg _).trans (hMρ ω)))
  rw [e1, ← integral_sub iA iB]
  have e2 : (fun ω : SKSharp.Path.Point D => a ω * rawPlanted D y ω - ρ ω * rawPlanted D y ω) =
      fun ω => (a ω - ρ ω) * rawPlanted D y ω := by
    funext ω; ring
  rw [e2]
  have hg : Measurable (fun ω : SKSharp.Path.Point D => |a ω - ρ ω|) := (ha.sub hρQ).abs
  have hh : Measurable (fun ω : SKSharp.Path.Point D => |rawPlanted D y ω|) := hrawQ.abs
  have mg : MemLp (fun ω : SKSharp.Path.Point D => |a ω - ρ ω|) 2 (SKSharp.Path.law D) :=
    MemLp.of_bound hg.aestronglyMeasurable (Ma + Mρ) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      calc |a ω - ρ ω| ≤ |a ω| + |ρ ω| := abs_sub _ _
        _ ≤ Ma + Mρ := add_le_add (hMa ω) (hMρ ω))
  have mh : MemLp (fun ω : SKSharp.Path.Point D => |rawPlanted D y ω|) 2 (SKSharp.Path.law D) :=
    MemLp.of_bound hh.aestronglyMeasurable 4 (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]; exact hrb ω)
  have hc := mr_cauchy mg mh (.of_forall fun ω => abs_nonneg _) (.of_forall fun ω => abs_nonneg _)
  have e3 : (∫ ω, |a ω - ρ ω| ^ 2 ∂SKSharp.Path.law D) = ∫ p, (a p - ρ p)^2 ∂physicalLaw D := by
    simp only [sq_abs]
    exact mr_compl_int D (fun p => (a p - ρ p)^2) ((ha.sub hρQ).pow_const 2)
  have e4 : (∫ ω, |rawPlanted D y ω| ^ 2 ∂SKSharp.Path.law D) =
      ∫ p, (rawPlanted D y p)^2 ∂physicalLaw D := by
    simp only [sq_abs]
    exact mr_compl_int D (fun p => (rawPlanted D y p)^2) (hrawQ.pow_const 2)
  rw [e3, e4] at hc
  calc |∫ ω, (a ω - ρ ω) * rawPlanted D y ω ∂SKSharp.Path.law D|
      ≤ ∫ ω, |(a ω - ρ ω) * rawPlanted D y ω| ∂SKSharp.Path.law D :=
        abs_integral_le_integral_abs
    _ = ∫ ω, |a ω - ρ ω| * |rawPlanted D y ω| ∂SKSharp.Path.law D := by
        simp only [abs_mul]
    _ ≤ _ := hc

private theorem mr_cov_row (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {T : Type}
    (F : T → Sample D → ℝ) (z : T) (y : Level) (c : ℝ) (ρ : Sample D → ℝ)
    (hF : ∀ p, F z p = c * ρ p) (hρm : Measurable ρ) (M : ℝ) (hM : ∀ p, |ρ p| ≤ M) :
    cutCovKernel (physicalLaw D) (centeredListTest (physicalLaw D) F) (rawPlanted D) (z, y) =
      c * ∫ p, ρ p * rawPlanted D y p ∂physicalLaw D := by
  have := mr_physLaw_prob D
  have hraw := mr_raw_meas D y
  have hrb := rawPlanted_bound D y
  have hmean : (∫ p, rawPlanted D y p ∂physicalLaw D) = 0 := rawPlanted_mean D hN hρ y
  have hFe : (fun p => F z p) = fun p => c * ρ p := funext hF
  have i1 : Integrable (fun p => F z p * rawPlanted D y p) (physicalLaw D) := by
    rw [show (fun p => F z p * rawPlanted D y p) = fun p => c * ρ p * rawPlanted D y p by
      funext p; rw [hF]]
    refine Integrable.of_bound ((measurable_const.mul hρm).mul hraw).aestronglyMeasurable
      (|c| * |M| * 4) (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hM p).trans (le_abs_self _)) (abs_nonneg _))
      (hrb p) (abs_nonneg _) (by positivity)
  have i2 : Integrable (fun p => (∫ q, F z q ∂physicalLaw D) * rawPlanted D y p)
      (physicalLaw D) :=
    (Integrable.of_bound hraw.aestronglyMeasurable 4 (.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hrb p)).const_mul _
  show (∫ p, (F z p - ∫ q, F z q ∂physicalLaw D) * rawPlanted D y p ∂physicalLaw D) = _
  rw [show (fun p => (F z p - ∫ q, F z q ∂physicalLaw D) * rawPlanted D y p) =
      fun p => F z p * rawPlanted D y p - (∫ q, F z q ∂physicalLaw D) * rawPlanted D y p by
        funext p; ring]
  rw [integral_sub i1 i2, integral_const_mul, hmean, mul_zero, sub_zero, ← integral_const_mul]
  congr 1
  funext p
  rw [hF]; ring

private theorem mr_C_pos (s : ShortScope) : 0 < Motion.C s := by
  unfold Motion.C; positivity

private theorem mr_point {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (θ : ℝ) (z : Z)
    (hN : 2 ≤ x.D.N) (hρ : 0 < x.D.ρ) (hsc : 0 < Motion.scale u w)
    (hFm : Measurable (Function.uncurry (Motion.F u f w))) (U : ℝ)
    (hU : ∀ z p, |Motion.F u f w z p| ≤ U)
    (hwm : Measurable (Motion.weight x)) (hw : ∀ y, |Motion.weight x y| ≤ 1)
    (hpm : Measurable (fun y => ∫ ω, Motion.actual u f w z ω * centeredSelf x.D y ω
      ∂SKSharp.Path.law x.D))
    (B : ℝ) (hpb : ∀ y, |∫ ω, Motion.actual u f w z ω * centeredSelf x.D y ω
      ∂SKSharp.Path.law x.D| ≤ B)
    (hpair : ∀ y, u.base w z < y →
      (∫ ω, Motion.actual u f w z ω * centeredSelf x.D y ω ∂SKSharp.Path.law x.D) =
        ∫ ω, Motion.actual u f w z ω * rawPlanted x.D y ω ∂SKSharp.Path.law x.D)
    (hfr : (freeMeasure x.D).restrict (Ioo (u.base w z) (Motion.cut u w θ z)) =
        (Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z))) :
    |Motion.jump u f w θ z - Motion.approx u f w θ z| ≤
      Motion.C s * √(∫ p, (Motion.actual u f w z p - Motion.row u f w z p)^2
        ∂physicalLaw x.D) * Motion.charge u w θ z := by
  have := mr_physLaw_prob x.D
  have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have : IsFiniteMeasure (Motion.band x) := by unfold Motion.band; infer_instance
  have hC := mr_C_pos s
  let K : Level → ℝ := fun y => trialKernelJumpWeight x.D (blend x.D) y
  have hK : ∀ y, K y = Motion.C s * Motion.weight x y := by
    intro y; simp only [K, Motion.weight]; field_simp
  have hKm : Measurable K := by
    have : K = fun y => Motion.C s * Motion.weight x y := funext hK
    rw [this]; exact hwm.const_mul _
  have hKb : ∀ y, |K y| ≤ Motion.C s := by
    intro y; rw [hK, abs_mul, abs_of_pos hC]
    calc Motion.C s * |Motion.weight x y| ≤ Motion.C s * 1 :=
          mul_le_mul_of_nonneg_left (hw y) hC.le
      _ = Motion.C s := mul_one _

  have hFz : ∀ p, Motion.F u f w z p = Motion.scale u w * Motion.row u f w z p := fun p => rfl
  have hFzm : Measurable (fun p => Motion.F u f w z p) := by
    have hm : Measurable (fun p : Sample x.D => (z, p)) := measurable_const.prodMk measurable_id
    have h := hFm.comp hm
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  have hρm : Measurable (Motion.row u f w z) := by
    have : Motion.row u f w z = fun p => (Motion.scale u w)⁻¹ * Motion.F u f w z p := by
      funext p; rw [hFz]; field_simp
    rw [this]; exact hFzm.const_mul _
  have hρb : ∀ p, |Motion.row u f w z p| ≤ U / Motion.scale u w := by
    intro p
    rw [le_div_iff₀ hsc]
    have := hU z p
    rw [hFz, abs_mul, abs_of_pos hsc] at this
    linarith

  have ham : Measurable (Motion.actual u f w z) := mr_jsa_measurable x.D _ _
  obtain ⟨Ma, hMa⟩ := mr_jsa_bound x.D (u.lower w z) (u.raw f w z)

  let J : Level → ℝ := fun y => ∫ p, Motion.row u f w z p * rawPlanted x.D y p ∂physicalLaw x.D
  have hJm : Measurable J := by
    have h2 : Measurable (Function.uncurry fun (y : Level) (p : Sample x.D) =>
        Motion.row u f w z p * rawPlanted x.D y p) :=
      (hρm.comp measurable_snd).mul (rawPlanted_joint x.D)
    exact (h2.stronglyMeasurable.integral_prod_right (ν := physicalLaw x.D)).measurable
  have hJb : ∀ y, |J y| ≤ |U / Motion.scale u w| * 4 := by
    intro y
    have h := norm_integral_le_of_norm_le_const (μ := physicalLaw x.D)
      (f := fun p => Motion.row u f w z p * rawPlanted x.D y p) (C := |U / Motion.scale u w| * 4)
      (.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hρb p).trans (le_abs_self _)) (rawPlanted_bound x.D y p)
          (abs_nonneg _) (abs_nonneg _))
    simpa [Real.norm_eq_abs, J] using h

  have hint : ∀ y, cutCovKernel (physicalLaw x.D)
      (centeredListTest (physicalLaw x.D) (Motion.F u f w))
      (fun y p => Motion.weight x y * rawPlanted x.D y p) (z, y) =
        (Motion.scale u w / Motion.C s) * (K y * J y) := by
    intro y
    rw [drop_test_column_weight, mr_cov_row x.D hN hρ (Motion.F u f w) z y (Motion.scale u w)
      (Motion.row u f w z) hFz hρm (U / Motion.scale u w) hρb, hK]
    simp only [J]
    field_simp
  have happrox : Motion.approx u f w θ z =
      ∫ y in Ioo (u.base w z) (Motion.cut u w θ z), K y * J y ∂Motion.band x := by
    unfold Motion.approx
    simp only [hint]
    rw [integral_const_mul]
    field_simp
  have hjump : Motion.jump u f w θ z =
      ∫ y in Ioo (u.base w z) (Motion.cut u w θ z),
        K y * (∫ ω, Motion.actual u f w z ω * centeredSelf x.D y ω ∂SKSharp.Path.law x.D)
          ∂Motion.band x := by
    unfold Motion.jump
    rw [hfr]
  rw [hjump, happrox]
  have iA : Integrable (fun y => K y *
      (∫ ω, Motion.actual u f w z ω * centeredSelf x.D y ω ∂SKSharp.Path.law x.D))
      ((Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z))) :=
    Integrable.of_bound (hKm.mul hpm).aestronglyMeasurable (Motion.C s * B)
      (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKb y) (hpb y) (abs_nonneg _) hC.le)
  have iB : Integrable (fun y => K y * J y)
      ((Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z))) :=
    Integrable.of_bound (hKm.mul hJm).aestronglyMeasurable
      (Motion.C s * (|U / Motion.scale u w| * 4))
      (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKb y) (hJb y) (abs_nonneg _) hC.le)
  rw [← integral_sub iA iB]

  have hRm : Measurable (fun y : Level => ∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D) := by
    have h3 : Measurable (Function.uncurry fun (y : Level) (p : Sample x.D) =>
        (rawPlanted x.D y p)^2) := (rawPlanted_joint x.D).pow_const 2
    exact (h3.stronglyMeasurable.integral_prod_right (ν := physicalLaw x.D)).measurable
  have hRb : ∀ y, (∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D) ≤ 16 := by
    intro y
    have h := norm_integral_le_of_norm_le_const (μ := physicalLaw x.D)
      (f := fun p => (rawPlanted x.D y p)^2) (C := 16)
      (.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_pow]
        have h4 := rawPlanted_bound x.D y p
        have h5 : 0 ≤ |rawPlanted x.D y p| := abs_nonneg _
        nlinarith)
    have h7 : (16:ℝ) * (physicalLaw x.D).real univ = 16 := by simp
    rw [h7, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  set E := ∫ p, (Motion.actual u f w z p - Motion.row u f w z p)^2 ∂physicalLaw x.D with hE
  have iH : Integrable (fun y => Motion.C s * √E *
      √(∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D))
      ((Motion.band x).restrict (Ioo (u.base w z) (Motion.cut u w θ z))) :=
    Integrable.of_bound ((hRm.sqrt).const_mul _).aestronglyMeasurable
      (Motion.C s * √E * √16)
      (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hRb y)) (by positivity))
  calc _ ≤ ∫ y in Ioo (u.base w z) (Motion.cut u w θ z),
        |K y * (∫ ω, Motion.actual u f w z ω * centeredSelf x.D y ω ∂SKSharp.Path.law x.D) -
          K y * J y| ∂Motion.band x := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioo (u.base w z) (Motion.cut u w θ z), Motion.C s * √E *
        √(∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D) ∂Motion.band x := by
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) iH ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [← mul_sub, abs_mul, hpair y hy.1]
      have hcs := mr_pair_cauchy x.D (Motion.actual u f w z) ham Ma hMa
        (Motion.row u f w z) hρm (U / Motion.scale u w) hρb y
      calc |K y| * |(∫ ω, Motion.actual u f w z ω * rawPlanted x.D y ω ∂SKSharp.Path.law x.D)
            - J y| ≤ Motion.C s * (√E * √(∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D)) :=
            mul_le_mul (hKb y) hcs (abs_nonneg _) hC.le
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul]
      rfl

private theorem mr_scale_pos {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (w : History.Word) (hr : 0 < x.r) :
    0 < Motion.scale u w := by
  have hA : 0 < x.A := lt_of_lt_of_le one_pos x.one
  have hH : 0 < x.H := by
    unfold ShortCase.H rankWidth
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hW : 0 < x.W := by
    unfold ShortCase.W UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  unfold Motion.scale
  split_ifs with hz
  · unfold ShortRun.S
    split_ifs with hm hc
    · exact mul_pos hH hW
    · exact hH
    · exact hW
  · norm_num

private theorem mr_rpow_sum {r : ℝ} (hr : 0 < r) :
    r^(-(7/40:ℝ)) * (r^(12/25:ℝ) * r^(199/200:ℝ) * r) = r^(23/10:ℝ) := by
  rw [show r^(12/25:ℝ) * r^(199/200:ℝ) * r = r^(12/25 + 199/200 + 1 : ℝ) by
    rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]]
  rw [← Real.rpow_add hr]
  norm_num

private theorem mr_main {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x)
    (w : History.Word) (j k1 : ℕ)
    (hcol : ∀ (h : ℕ) (d : MovingProbe f h), movingColumn d k1)
    (hsmall : 4 * Motion.C s * (j:ℝ) * x.A^(89/100:ℝ) ≤ x.r^(-(7/40:ℝ)))
    (hF : motionBoth Motion.rowData Motion.occupation u f w j) (θ : ℝ) :
    Moving.Majorant u.χ (fun z => |Motion.jump u f w θ z - Motion.approx u f w θ z|)
      (x.r^(23/10:ℝ)) := by
  have : IsFiniteMeasure u.χ := hu.listFinite
  obtain ⟨⟨⟨hch, hgeo, hraw⟩, hbd⟩, hocc⟩ := hF
  have hNn : x.D.N = n := x.time.1
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hr : 0 < x.r := radius_pos (by omega)
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hsc : 0 < Motion.scale u w := mr_scale_pos u w hr
  have hC := mr_C_pos s
  obtain ⟨U, -, hU⟩ := hbd.bound
  obtain ⟨gE, hgI, hgle, hgae⟩ := hbd.error
  obtain ⟨hchM, hcharge⟩ := hocc θ
  obtain ⟨-, -, -, -, hMae⟩ := hch.1
  have hch0 : ∀ z, 0 ≤ Motion.charge u w θ z := fun z =>
    integral_nonneg fun _ => Real.sqrt_nonneg _
  have hpt : ∀ᵐ z ∂u.χ, |Motion.jump u f w θ z - Motion.approx u f w θ z| ≤
      Motion.C s * (√(max (gE z) 0) * Motion.charge u w θ z) := by
    filter_upwards [hMae, hgeo.interval, hraw.ignores, hgae] with z hz hzI hzign hzg
    obtain ⟨hdom, ⟨i0, hi0⟩, -⟩ := hz
    let d : MovingProbe f (u.len w) :=
      { v := u.past w z, t := u.base w z, chart := hdom, last := ⟨i0, hi0.symm⟩,
        G := u.raw f w z, ignores := hzign }
    obtain ⟨hpm, -, -, hpb, hpair, -⟩ := hcol (u.len w) d
    have h1 := mr_point u f w θ z hN2 hρ hsc hbd.meas U hU hgeo.weights.1 hgeo.weights.2
      hpm (2 * d.size) hpb (fun y hy => hpair y hy) (hzI θ).2.2.2.2
    refine h1.trans ?_
    have h2 : √(∫ p, (Motion.actual u f w z p - Motion.row u f w z p)^2 ∂physicalLaw x.D) ≤
        √(max (gE z) 0) := Real.sqrt_le_sqrt (hzg.2.trans (le_max_left _ _))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) (hch0 z)

  have hgp : Integrable (fun z => max (gE z) 0) u.χ := hgI.pos_part
  have hsqm : AEStronglyMeasurable (fun z => √(max (gE z) 0)) u.χ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hgp.aestronglyMeasurable
  have hsqL : MemLp (fun z => √(max (gE z) 0)) 2 u.χ :=
    (memLp_two_iff_integrable_sq hsqm).2 (hgp.congr (.of_forall fun z =>
      (Real.sq_sqrt (le_max_right _ _)).symm))
  have hprod : Integrable (fun z => √(max (gE z) 0) * Motion.charge u w θ z) u.χ :=
    hsqL.integrable_mul hchM
  refine ⟨fun z => Motion.C s * (√(max (gE z) 0) * Motion.charge u w θ z),
    hprod.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    have hcs := mr_cauchy hsqL hchM (.of_forall fun z => Real.sqrt_nonneg _)
      (.of_forall fun z => hch0 z)
    have e1 : (∫ z, (√(max (gE z) 0))^2 ∂u.χ) = ∫ z, gE z ∂u.χ := by
      apply integral_congr_ae
      filter_upwards [hgae] with z hz
      rw [Real.sq_sqrt (le_max_right _ _), max_eq_left hz.1]
    rw [e1] at hcs
    have hS0 : 0 ≤ Motion.span u w := by
      unfold Motion.span upperTotalSpan upperGrowth upperRankShift upperShift
      positivity
    have hSle : Motion.span u w ≤ x.r^(199/200:ℝ) := hgeo.rsmall
    have hX : √(∫ z, gE z ∂u.χ) ≤ 2 * x.r^(12/25:ℝ) := by
      have e : 4 * x.r^(24/25:ℝ) = (2 * x.r^(12/25:ℝ))^2 := by
        rw [mul_pow, ← Real.rpow_natCast (x.r^(12/25:ℝ)) 2, ← Real.rpow_mul hr.le]
        norm_num
      calc √(∫ z, gE z ∂u.χ) ≤ √(4 * x.r^(24/25:ℝ)) := Real.sqrt_le_sqrt hgle
        _ = 2 * x.r^(12/25:ℝ) := by rw [e, Real.sqrt_sq (by positivity)]
    have hW0 : 0 ≤ x.W := by unfold ShortCase.W UpperFlank.width; positivity
    have hY : √(∫ z, (Motion.charge u w θ z)^2 ∂u.χ) ≤
        x.r^(199/200:ℝ) * (2 * (j:ℝ) * x.W) := by
      have hD : Motion.D₀ x j ≤ (2 * (j:ℝ) * x.W)^2 := by
        unfold Motion.D₀; nlinarith [sq_nonneg ((j:ℝ) * x.W)]
      calc √(∫ z, (Motion.charge u w θ z)^2 ∂u.χ)
          ≤ √((x.r^(199/200:ℝ) * (2 * (j:ℝ) * x.W))^2) := by
            apply Real.sqrt_le_sqrt
            refine hcharge.trans ?_
            rw [mul_pow]
            exact mul_le_mul (pow_le_pow_left₀ hS0 hSle 2) hD (by unfold Motion.D₀; positivity)
              (by positivity)
        _ = _ := Real.sqrt_sq (by positivity)
    have hfin : Motion.C s * ((2 * x.r^(12/25:ℝ)) * (x.r^(199/200:ℝ) * (2 * (j:ℝ) * x.W)))
        ≤ x.r^(23/10:ℝ) := by
      have eW : x.W = x.r * x.A^(89/100:ℝ) := rfl
      rw [← mr_rpow_sum hr, eW]
      have e : Motion.C s * ((2 * x.r^(12/25:ℝ)) * (x.r^(199/200:ℝ) *
          (2 * (j:ℝ) * (x.r * x.A^(89/100:ℝ))))) =
          (4 * Motion.C s * (j:ℝ) * x.A^(89/100:ℝ)) *
            (x.r^(12/25:ℝ) * x.r^(199/200:ℝ) * x.r) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hsmall (by positivity)
    calc Motion.C s * ∫ z, √(max (gE z) 0) * Motion.charge u w θ z ∂u.χ
        ≤ Motion.C s * (√(∫ z, gE z ∂u.χ) * √(∫ z, (Motion.charge u w θ z)^2 ∂u.χ)) :=
          mul_le_mul_of_nonneg_left hcs hC.le
      _ ≤ Motion.C s * ((2 * x.r^(12/25:ℝ)) * (x.r^(199/200:ℝ) * (2 * (j:ℝ) * x.W))) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact mul_le_mul hX hY (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := hfin
  · filter_upwards [hpt] with z hz
    exact ⟨mul_nonneg hC.le (mul_nonneg (Real.sqrt_nonneg _) (hch0 z)), hz⟩

end

public theorem MovingReplacement : SKSharp.MovingReplacementStatement := by
  intro hCol Z _ s j
  obtain ⟨k1, hk1⟩ := (hCol s).exists
  refine Filter.Eventually.of_forall fun k => ?_
  filter_upwards [hk1, polylog_negligible (le_max_left (1:ℝ) (4 * Motion.C s * j))
    (by norm_num : (0:ℝ) < 7/40) s.B] with n hn hpoly
  intro x _ u hu f w _ hF θ
  have hsmall : 4 * Motion.C s * (j:ℝ) * x.A^(89/100:ℝ) ≤ x.r^(-(7/40:ℝ)) := by
    have hNn : x.D.N = n := x.time.1
    have e : x.r = radius n := by
      show radius x.D.N = radius n
      rw [hNn]
    have hA1 : 1 ≤ x.A := x.one
    have hAp : x.A ≤ BudgetScale.ell n ^ s.B := x.poly
    have h89 : x.A^(89/100:ℝ) ≤ x.A := by
      calc x.A^(89/100:ℝ) ≤ x.A^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
        _ = x.A := Real.rpow_one _
    have hK0 : 0 ≤ 4 * Motion.C s * (j:ℝ) := by
      have := mr_C_pos s
      positivity
    rw [e]
    calc 4 * Motion.C s * (j:ℝ) * x.A^(89/100:ℝ)
        ≤ max 1 (4 * Motion.C s * j) * BudgetScale.ell n ^ s.B :=
          mul_le_mul (le_max_right _ _) (h89.trans hAp) (by positivity)
            (le_trans zero_le_one (le_max_left _ _))
      _ ≤ _ := hpoly
  exact mr_main u hu f w j k1 (fun h d => hn x f h d) hsmall hF θ

end SKSharp.Short.Proofs
