module
public import SKUpper.Route.TaggedTiedFourPairContinuation
public import SKUpper.MarkedAdapters.NativeEdgeTower
import all SKUpper.Route.TaggedTiedFourPairContinuation
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem tied_u_bound (D : Trial) (a : Level) (x : ℝ) :
    |scalarColumnGradient D a x| ≤ 1 := by
  simpa only [scalarColumnGradient,Real.norm_eq_abs] using
    Paper.norm_parisiGradient_le_one (Real.sqrt (scalarSpeed D)) (imageProfile D) (a,x)

private theorem tied_u_deriv_bound (D : Trial) (a : Level) (x : ℝ) :
    |deriv (scalarColumnGradient D a) x| ≤ 1 := by
  have h := Paper.hasDerivAt_parisiGradient_spatial_all (Real.sqrt (scalarSpeed D))
    (imageProfile D) a x
  change HasDerivAt (scalarColumnGradient D a) _ x at h
  rw [h.deriv]
  simpa only [Real.norm_eq_abs] using
    Paper.norm_parisiHessian_le_one_all (Real.sqrt (scalarSpeed D)) (imageProfile D) (a,x)

theorem tiedFour_pairEdge_tower (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a r b : Level) (har : a ≤ r) (hrb : r ≤ b) (x : ℝ) :
    let R := responseScalarRow D
    let f := fun w q => edgeField R a (fun _ => x) w q 0
    (∫ w, scalarColumnGradient D r (f w r) * scalarColumnGradient D b (f w b)^2
      ∂freshEdge R 0 a b (fun _ => x)) =
      scalarColumnTransition D a r (fun y => scalarColumnGradient D r y *
        tiedFourPairContinuation D r b y) x := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let u := scalarColumnGradient D
  let φ := fun y : Fin 1 → ℝ => u r (y 0)
  let ψ := fun y : Fin 1 → ℝ => u b (y 0)^2
  have hφ : Measurable φ := (tied_gradient_measurable D r).comp (measurable_pi_apply 0)
  have hψ : Measurable ψ := ((tied_gradient_measurable D b).comp (measurable_pi_apply 0)).pow_const 2
  have bφ (y : Fin 1 → ℝ) : |φ y| ≤ 1 := tied_u_bound D r _
  have bψ (y : Fin 1 → ℝ) : |ψ y| ≤ 1 := by
    change |u b (y 0)^2| ≤ 1
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (tied_u_bound D b _)
  have h := nativeEdge_tower R hR 0 a r b (fun _ => x) har hrb φ ψ hφ hψ bφ bψ
  dsimp only
  rw [h]
  have hsuffix (y : Fin 1 → ℝ) :
      (∫ w, ψ (edgeField R r y w b) ∂freshEdge R 0 r b y) = tiedFourPairContinuation D r b (y 0) := by
    have ey : y = fun _ : Fin 1 => y 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    conv_lhs => rw [ey]
    exact tiedFourEdgeRead_eq_transition D clock r b hrb (fun y => u b y ^ 2)
      ((tied_gradient_measurable D b).pow_const 2) _
  simp_rw [hsuffix]
  have hCont : Continuous (tiedFourPairContinuation D r b) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hasDerivAt_tiedFourPairContinuation D clock r b hrb y).continuousAt
  exact tiedFourEdgeRead_eq_transition D clock a r har
    (fun y => u r y * tiedFourPairContinuation D r b y)
    ((tied_gradient_measurable D r).mul hCont.measurable) x

theorem tiedFourPairContinuation_deriv_eq_openEdge (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a < b) (x : ℝ) :
    let R := responseScalarRow D
    let u := scalarColumnGradient D
    let leftMass := (R.μ : Measure Level).real (Iio b)
    deriv (tiedFourPairContinuation D a b) x =
      scalarColumnTransition D a b (fun y => leftMass * u b y ^ 3 +
        2 * u b y * deriv (u b) y) x -
      Paper.parisiCDF R.μ a * u a x * tiedFourPairContinuation D a b x -
      ∫ r in Ioo a b, scalarColumnTransition D a r (fun y =>
        u r y * tiedFourPairContinuation D r b y) x ∂parisiFreeMeasure R.μ R.s := by
  intro R u leftMass
  let μ := freshEdge R 0 a b (fun _ => x)
  let ν := (parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let L := Paper.parisiCDF R.μ a * u a x
  let Y := fun r w => edgeField R a (fun _ => x) w r 0
  let f := fun w => u b (Y b w)
  let fp := fun w => deriv (u b) (Y b w)
  let J := fun w => ∫ r, u r (Y r w) ∂ν
  let F := fun y => leftMass * u b y ^ 3 + 2 * u b y * deriv (u b) y
  have hR := responseScalarRow_admissible D clock
  let _ : IsProbabilityMeasure μ := edgeProb R hR 0 a b (fun _ => x) hab.le
  have hm (q : Level) : Measurable (Y q) := tied_edgeField_measurable D a q x
  have hg : Measurable (fun z : VectorBrownianSample 1 × Level => Y z.2 z.1) := by
    have hc (i : Fin 1) : Measurable (R.clock i) := ((hR.2.2.2 i).2.1).measurable
    have hargs : Measurable (fun z : VectorBrownianSample 1 × Level =>
        (a,(fun _ : Fin 1 => x),z.1,z.2)) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    exact (measurable_pi_apply 0).comp ((measurable_edgeField R hc).comp hargs)
  have hU : Measurable (fun z : VectorBrownianSample 1 × Level => u z.2 (Y z.2 z.1)) := by
    exact (Paper.continuous_parisiGradient _ _).measurable.comp
      ((measurable_subtype_coe.comp measurable_snd).prodMk hg)
  have bU (r : Level) (w : VectorBrownianSample 1) : |u r (Y r w)| ≤ 1 := tied_u_bound D r _
  have bD (w : VectorBrownianSample 1) : |fp w| ≤ 1 := tied_u_deriv_bound D b _
  have hM : Measurable f := (tied_gradient_measurable D b).comp (hm b)
  have hD : Measurable fp := (measurable_deriv _).comp (hm b)
  have hJ : Measurable J := (hU.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hF : Measurable F := by
    exact ((measurable_const.mul ((tied_gradient_measurable D b).pow_const _))).add
      ((measurable_const.mul (tied_gradient_measurable D b)).mul (measurable_deriv _))
  have sqBound (w : VectorBrownianSample 1) : |f w ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (bU b w)
  have boundJ (w : VectorBrownianSample 1) : |J w| ≤ ν.real univ := by
    simpa only [J,Real.norm_eq_abs,one_mul] using
      (norm_integral_le_of_norm_le_const (μ := ν) (f := fun r => u r (Y r w)) (C := 1)
        (.of_forall fun r => by simpa only [Real.norm_eq_abs] using bU r w))
  have intS : Integrable (fun w => f w ^ 2) μ :=
    Integrable.of_bound (hM.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun w => by simpa only [Real.norm_eq_abs] using sqBound w)
  have intJ : Integrable (fun w => J w * f w ^ 2) μ := by
    refine Integrable.of_bound (hJ.mul (hM.pow_const 2)).aestronglyMeasurable
      (ν.real univ) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    simpa only [mul_one] using
      mul_le_mul (boundJ w) (sqBound w) (abs_nonneg _) measureReal_nonneg
  have intF : Integrable (fun w => F (Y b w)) μ := by
    refine Integrable.of_bound (hF.comp (hm b)).aestronglyMeasurable
      (|leftMass|+2) (.of_forall fun w => ?_)
    change ‖leftMass * f w ^ 3 + 2 * f w * fp w‖ ≤ _
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hC := pow_le_one₀ (abs_nonneg _) (bU b w) (n := 3)
    have hb := mul_le_mul (bU b w) (bD w) (abs_nonneg _) zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left hC (abs_nonneg leftMass)]
  have joint : Integrable (fun wr : VectorBrownianSample 1 × Level =>
      u wr.2 (Y wr.2 wr.1) * f wr.1 ^ 2) (μ.prod ν) := by
    refine Integrable.of_bound (hU.mul ((hM.comp measurable_fst).pow_const 2)).aestronglyMeasurable 1
      (.of_forall fun wr => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    simpa only [one_mul] using mul_le_mul (bU wr.2 wr.1) (sqBound wr.1) (abs_nonneg _) zero_le_one
  have openEdge :
      (∫ w, J w * f w ^ 2 ∂μ) =
        ∫ r, scalarColumnTransition D a r (fun y => u r y *
          tiedFourPairContinuation D r b y) x ∂ν := by
    calc
      _ = ∫ w, ∫ r, u r (Y r w) * f w ^ 2 ∂ν ∂μ :=
        integral_congr_ae (.of_forall fun w => (integral_mul_const _ _).symm)
      _ = ∫ r, ∫ w, u r (Y r w) * f w ^ 2 ∂μ ∂ν :=
        integral_integral_swap joint
      _ = _ := integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
        tiedFour_pairEdge_tower D clock a r b hr.1.le hr.2.le x)
  have read (w : VectorBrownianSample 1) :
      scalarResponseEdgeInputScore D a b w x * f w ^ 2 + 2 * f w * fp w =
        (F (Y b w) - L * f w ^ 2) - J w * f w ^ 2 := by
    simp only [scalarResponseEdgeInputScore,ite_eq_right hab.ne]
    change (leftMass * f w - L - J w) * f w^2 + 2*f w*fp w =
      (leftMass * f w^3 + 2*f w*fp w - L*f w^2) - J w*f w^2
    ring
  have d := (hasDerivAt_tiedFourPairContinuation D clock a b hab.le x).deriv
  change _ = (∫ w, scalarResponseEdgeInputScore D a b w x * f w ^ 2 +
    2 * f w * fp w ∂μ) at d
  rw [d]
  simp_rw [read]
  have intL : Integrable (fun w => L * f w ^ 2) μ := intS.const_mul L
  have intFL : Integrable (fun w => F (Y b w) - L * f w ^ 2) μ := intF.sub intL
  have subExpr :
      (∫ w, (F (Y b w) - L * f w ^ 2) - J w * f w ^ 2 ∂μ) =
        (∫ w, F (Y b w) ∂μ) - (∫ w, L * f w ^ 2 ∂μ) - (∫ w, J w * f w ^ 2 ∂μ) := by
    calc
      _ = (∫ w, F (Y b w) - L * f w ^ 2 ∂μ) - (∫ w, J w * f w ^ 2 ∂μ) :=
        integral_sub intFL intJ
      _ = _ := congrArg (· - (∫ w, J w * f w ^ 2 ∂μ))
        (integral_sub intF intL)
  rw [subExpr,integral_const_mul,openEdge]
  have hF' : (∫ w, F (Y b w) ∂μ) = scalarColumnTransition D a b F x :=
    tiedFourEdgeRead_eq_transition D clock a b hab.le F hF x
  have evalSq : (∫ w, f w ^ 2 ∂μ) = tiedFourPairContinuation D a b x :=
    tiedFourEdgeRead_eq_transition D clock a b hab.le (fun y => u b y ^ 2)
      ((tied_gradient_measurable D b).pow_const 2) x
  rw [hF',evalSq]

end SKUpper.Route
