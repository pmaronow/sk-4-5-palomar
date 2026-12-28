module
public import SKUpper.Assemblies.III.RouteTiedTaggedEdgeScore
public import SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
public import SKUpper.MarkedAdapters.NativeCanonicalFutureArmV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper.Route

open Marked
open private edgeLogWeight edgeAction edgeAction_bounded integral_weighted_derivative
  measurable_edgeLogWeight integrable_freshEdge_density integral_freshEdge_density
  from SKUpper.MarkedAdapters.IncidentShiftAnalysis
open private scalarField scalarField_measurable scalarResponseEndpoint_map
  scalarTransitionKernel_expectation scalarTerminal_sign_eq_gradient
  from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

def tiedFourPairContinuation (D : Trial) (a b : Level) (x : ℝ) : ℝ :=
  scalarColumnTransition D a b (fun y => scalarColumnGradient D b y ^ 2) x

private theorem tied_gradient_measurable (D : Trial) (b : Level) : Measurable (scalarColumnGradient D b) :=
  (Paper.continuous_parisiGradient _ _).measurable.comp (measurable_const.prodMk measurable_id)

private def tiedPairSigns (s : Configuration 1 × Configuration 1) : ℝ :=
  Paper.spinSign (s.1 0) * Paper.spinSign (s.2 0)

theorem tiedFourPairContinuation_eq_kernel (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (a b : Level) (hab : a ≤ b) (x : RowEntrance 1) :
    (∫ s : Configuration 1 × Configuration 1,
      Paper.spinSign (s.1 0) * Paper.spinSign (s.2 0)
      ∂nativeFuturePairKernelV4 (responseScalarRow D) a b x) =
      tiedFourPairContinuation D a b (x.2 0) := by
  let R := responseScalarRow D
  let hr := responseScalarRow_admissible D clock
  let T := rowTerminalFromV3 R b
  let E := rowFieldEndpointV3 R a b
  let _ := nativeFuturePairKernelV4_markov R hr a b hab
  let _ := rowTerminalFromV3_markov R hr b
  let _ : IsMarkovKernel E := rowEndpoint_markov R hr hab
  let sign := fun s : Configuration 1 => Paper.spinSign (s 0)
  have hi : Integrable tiedPairSigns (nativeFuturePairKernelV4 R a b x) := Integrable.of_finite
  change (∫ s, tiedPairSigns s ∂nativeFuturePairKernelV4 R a b x) = _
  unfold nativeFuturePairKernelV4 at hi ⊢
  rw [Kernel.integral_comp hi]
  have pair (y : RowEntrance 1) : (∫ s, tiedPairSigns s ∂(T ×ₖ T) y) =
      scalarColumnGradient D b (scalarField y) ^ 2 := by
    rw [Kernel.prod_apply]
    change (∫ s : Configuration 1 × Configuration 1, sign s.1 * sign s.2 ∂(T y).prod (T y)) = _
    have hs : (∫ s, sign s ∂T y) = scalarColumnGradient D b (scalarField y) :=
      scalarTerminal_sign_eq_gradient flow D hN clock b y
    rw [integral_prod_mul sign sign,hs,pow_two]
  change (∫ y, (∫ s, tiedPairSigns s ∂(T ×ₖ T) y) ∂E x) = _
  simp_rw [pair]
  have hmeas : Measurable (fun y => scalarColumnGradient D b y ^ 2) :=
    (tied_gradient_measurable D b).pow_const 2
  rw [← integral_map scalarField_measurable.aemeasurable hmeas.aestronglyMeasurable,
    scalarResponseEndpoint_map D clock a b hab,
    scalarTransitionKernel_expectation D clock.1.2.2.1 a b hab _ hmeas]
  rfl

def tiedFourEdgeRead (D : Trial) (a b : Level) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  let R := responseScalarRow D
  ∫ w, F (edgeField R a (fun _ => x) w b 0) ∂freshEdge R 0 a b (fun _ => x)

private theorem tied_edgeField_measurable (D : Trial) (a b : Level) (x : ℝ) :
    Measurable (fun w => edgeField (responseScalarRow D) a (fun _ => x) w b 0) :=
  (measurable_pi_apply 0).comp ((measurable_edgeField_fixed (responseScalarRow D) a b).comp
    (show Measurable (fun w : VectorBrownianSample 1 => ((fun _ : Fin 1 => x),w)) from
      measurable_const.prodMk measurable_id))

theorem tiedFourEdgeRead_eq_transition (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (F : ℝ → ℝ) (hF : Measurable F) (x : ℝ) :
    tiedFourEdgeRead D a b F x = scalarColumnTransition D a b F x := by
  let R := responseScalarRow D
  let z : RowEntrance 1 := (0, fun _ => x)
  let μ := freshEdge R 0 a b (fun _ => x)
  let f := fun w => edgeField R a (fun _ => x) w b
  have hf : Measurable f :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  have hmap := scalarResponseEndpoint_map D clock a b hab z
  have hg : Measurable (fun y : Fin 1 → ℝ => (z.1,y)) := measurable_const.prodMk measurable_id
  rw [rowFieldEndpointV3_apply R (responseScalarRow_admissible D clock) a b hab,
    Measure.map_map scalarField_measurable hg] at hmap
  change (μ.map f).map (fun y => y 0) =
    scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab x at hmap
  rw [Measure.map_map (measurable_pi_apply 0) hf] at hmap
  unfold tiedFourEdgeRead
  rw [← integral_map (tied_edgeField_measurable D a b x).aemeasurable hF.aestronglyMeasurable]
  exact (congrArg (fun ν : Measure ℝ => ∫ y, F y ∂ν) hmap).trans
    (scalarTransitionKernel_expectation D clock.1.2.2.1 a b hab F hF x)

theorem hasDerivAt_tiedFourEdgeRead (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (F F' : ℝ → ℝ) (hF : Measurable F) (B : ℝ) (hB : 0 < B)
    (bound : ∀ y, |F y| ≤ B) (bound' : ∀ y, |F' y| ≤ B)
    (dF : ∀ y, HasDerivAt F (F' y) y) (x : ℝ) :
    HasDerivAt (tiedFourEdgeRead D a b F)
      (∫ w, let y := edgeField (responseScalarRow D) a (fun _ => x) w b 0
        scalarResponseEdgeInputScore D a b w x * F y + F' y
        ∂freshEdge (responseScalarRow D) 0 a b (fun _ => x)) x := by
  let R := responseScalarRow D
  let u := scalarColumnGradient D
  let E := fun y w => edgeField R a (fun _ => y) w b 0
  let L := fun y w => scalarResponseEdgeExponent D a b w y
  let S := fun y w => scalarResponseEdgeInputScore D a b w y
  let G := fun y w => F (E y w) / B
  let G' := fun y w => F' (E y w) / B
  let μ := vectorBrownianMeasure 1
  have hclock (i : Fin 1) : Monotone (R.clock i) :=
    ((responseScalarRow_admissible D clock).2.2.2 i).2.1
  obtain ⟨C,hC⟩ := edgeAction_bounded R a b
  have hS (t : ℝ) (w : VectorBrownianSample 1) : |S t w| ≤ C := by
    let J := fun q : Level => u q (edgeField R a (fun _ => t) w q 0)
    have hJ (q : Level) : |J q| ≤ 1 := by
      simpa only [J,u,scalarColumnGradient,Real.norm_eq_abs] using
        Paper.norm_parisiGradient_le_one (Real.sqrt (scalarSpeed D)) (imageProfile D)
          (q,edgeField R a (fun _ => t) w q 0)
    simpa only [S,scalarResponseEdgeInputScore,edgeAction,J,u,R,edgeField_self] using hC J hJ
  have hG (t : ℝ) (w : VectorBrownianSample 1) : HasDerivAt (fun s => G s w) (G' t w) t := by
    let δ := Paper.canonicalBrownian ((R.clock 0 b - R.clock 0 a).toNNReal) (w 0)
    have hE : HasDerivAt (fun y => E y w) 1 t := (hasDerivAt_id t).add_const δ
    simpa only [G,G',Function.comp_apply,mul_one] using
      (((dF (E t w)).comp t hE).div_const B)
  have hBound (t : ℝ) (w : VectorBrownianSample 1) : |G t w| ≤ 1 := by
    change |F (E t w) / B| ≤ 1
    rw [abs_div,abs_of_pos hB,div_le_iff₀ hB,one_mul]
    exact bound _
  have hBound' (t : ℝ) (w : VectorBrownianSample 1) : |G' t w| ≤ 1 := by
    change |F' (E t w) / B| ≤ 1
    rw [abs_div,abs_of_pos hB,div_le_iff₀ hB,one_mul]
    exact bound' _
  have hm (t : ℝ) : Measurable (fun w => Real.exp (L t w) * G t w) :=
    (measurable_edgeLogWeight R hclock 0 a b (fun _ => t)).exp.mul
      ((hF.comp (tied_edgeField_measurable D a b t)).div_const B)
  have hi : Integrable (fun w => Real.exp (L x w)) μ :=
    integrable_freshEdge_density R hclock 0 a b (fun _ => x)
  have hd := integral_weighted_derivative μ L G S G' C
    (fun t w => scalarResponseEdgeExponent_hasDerivAt D clock.1 clock.2 a b w t)
      hG hS hBound hBound' hm x hi
  have hValue : tiedFourEdgeRead D a b F =
      fun t => B * (∫ w, Real.exp (L t w) * G t w ∂μ) := by
    funext t
    unfold tiedFourEdgeRead
    rw [integral_freshEdge_density R hclock,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun w => by
      change Real.exp (L t w) * F (E t w) = B * (Real.exp (L t w) * (F (E t w)/B))
      field_simp [hB.ne']
  have hJet : (∫ w, S x w * F (E x w) + F' (E x w) ∂freshEdge R 0 a b (fun _ => x)) =
      B * (∫ w, Real.exp (L x w) * (S x w * G x w + G' x w) ∂μ) := by
    rw [integral_freshEdge_density R hclock,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun w => by
      change Real.exp (L x w) * (S x w * F (E x w) + F' (E x w)) =
        B * (Real.exp (L x w) * (S x w * (F (E x w)/B) + F' (E x w)/B))
      field_simp [hB.ne']
  change HasDerivAt (tiedFourEdgeRead D a b F)
    (∫ w, S x w * F (E x w) + F' (E x w) ∂freshEdge R 0 a b (fun _ => x)) x
  rw [hValue,hJet]
  exact hd.const_mul B

theorem hasDerivAt_tiedFourPairContinuation (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (x : ℝ) :
    HasDerivAt (tiedFourPairContinuation D a b)
      (∫ w, let y := edgeField (responseScalarRow D) a (fun _ => x) w b 0
        let u := scalarColumnGradient D b
        scalarResponseEdgeInputScore D a b w x * u y ^ 2 + 2 * u y * deriv u y
        ∂freshEdge (responseScalarRow D) 0 a b (fun _ => x)) x := by
  let u := scalarColumnGradient D b
  let β := Real.sqrt (scalarSpeed D)
  let P := imageProfile D
  let F := fun y => u y ^ 2
  let J := fun y => 2 * u y * deriv u y
  have hF : Measurable F := (tied_gradient_measurable D b).pow_const 2
  have du (y : ℝ) : HasDerivAt u (Paper.parisiHessian β P (b,y)) y := by
    change HasDerivAt (fun y => Paper.parisiGradient β P (b,y)) _ y
    simpa only [Nat.zero_add, FRSB.parisiSpatialJet_one,FRSB.parisiSpatialJet_two] using
      FRSB.hasDerivAt_parisiSpatialJet_succ β P 0 b y
  have dF (y : ℝ) : HasDerivAt F (J y) y := by
    simpa only [F,J,(du y).deriv,Nat.cast_ofNat,Nat.reduceSub,pow_one] using (du y).fun_pow 2
  have hd (y : ℝ) : |deriv u y| ≤ 1 := by
    rw [(du y).deriv]
    simpa only [Real.norm_eq_abs] using Paper.norm_parisiHessian_le_one_all β P (b,y)
  have hu (y : ℝ) : |u y| ≤ 1 := by
    simpa only [u,scalarColumnGradient,Real.norm_eq_abs] using Paper.norm_parisiGradient_le_one β P (b,y)
  have bound (y : ℝ) : |F y| ≤ 2 := by
    change |u y ^ 2| ≤ 2
    rw [abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) (hu y)).trans (by norm_num)
  have bound' (y : ℝ) : |J y| ≤ 2 := by
    change |2 * u y * deriv u y| ≤ 2
    rw [mul_assoc,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hu y) (hd y) (abs_nonneg _) zero_le_one)
      (by norm_num)).trans_eq (by norm_num)
  have he : tiedFourPairContinuation D a b = tiedFourEdgeRead D a b F :=
    funext fun y => (tiedFourEdgeRead_eq_transition D clock a b hab F hF y).symm
  rw [he]
  exact hasDerivAt_tiedFourEdgeRead D clock a b F J hF 2 (by norm_num) bound bound' dF x

end SKUpper.Route
