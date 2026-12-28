module
public import SKUpper.Route.Marked.SingleSeparateChildScores
public import SKUpper.Route.Marked.TaggedTiedFourJetBounds
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKUpper.Route

open Marked
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem gradient_measurable (D : Trial) :
    Measurable (fun z : Level × ℝ => scalarColumnGradient D z.1 z.2) :=
  (Paper.continuous_parisiGradient _ _).measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

private theorem gradient_norm (D : Trial) (a : Level) (x : ℝ) :
    ‖scalarColumnGradient D a x‖ ≤ 1 :=
  Paper.norm_parisiGradient_le_one (Real.sqrt (scalarSpeed D)) (imageProfile D) (a,x)

private theorem measurable_nativeEdgeIntegral {Z : Type} [MeasurableSpace Z]
    (R : CascadeRow 1) (hR : AdmissibleRow R) (a b : Level)
    (E : Z → Fin 1 → ℝ) (hE : Measurable E)
    {F : Z × VectorBrownianSample 1 → ℝ} (hF : Measurable F) :
    Measurable (fun z : Z => ∫ w, F (z,w) ∂freshEdge R 0 a b (E z)) := by
  let args (z : Z) : RowEdgeParameters 1 := ((0 : Couplings 1),a,b,E z)
  have hargs : Measurable args :=
    (measurable_const (a := (0 : Couplings 1))).prodMk
      ((measurable_const (a := a)).prodMk ((measurable_const (a := b)).prodMk hE))
  let κ := (rowStieltjesKernel R).comap args hargs
  have hκ (z : Z) : κ z = freshEdge R 0 a b (E z) := by
    have hc (i : Fin 1) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
    unfold κ
    rw [Kernel.comap_apply,rowStieltjesKernel_apply R hc (measurable_rowPotential R hc)]
  let _ : IsSFiniteKernel κ := by dsimp only [κ]; infer_instance
  have h : Measurable (fun z : Z => ∫ w, F (z,w) ∂κ z) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  simpa only [hκ] using h

private theorem measurable_nativeResponseEdgeIntegral (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level)
    {F : (Level × ℝ) × VectorBrownianSample 1 → ℝ} (hF : Measurable F) :
    Measurable (fun z : Level × ℝ =>
      ∫ w, F (z,w) ∂freshEdge (responseScalarRow D) 0 a b (fun _ => z.2)) :=
  measurable_nativeEdgeIntegral (responseScalarRow D) (responseScalarRow_admissible D clock)
    a b (fun z : Level × ℝ => fun _ => z.2)
      (measurable_pi_iff.mpr fun _ => measurable_snd) hF

private theorem measurable_nativeResponseField (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (a : Level)
    {r : (Level × ℝ) × VectorBrownianSample 1 → Level} (hr : Measurable r) :
    Measurable (fun z : (Level × ℝ) × VectorBrownianSample 1 =>
      edgeField (responseScalarRow D) a (fun _ => z.1.2) z.2 (r z) 0) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  have hc (i : Fin 1) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hE : Measurable (fun z : (Level × ℝ) × VectorBrownianSample 1 =>
      (a,(fun _ : Fin 1 => z.1.2),z.2,r z)) :=
    measurable_const.prodMk ((measurable_pi_iff.mpr fun _ => measurable_fst.snd).prodMk
      (measurable_snd.prodMk hr))
  exact (measurable_pi_apply 0).comp ((measurable_edgeField R hc).comp hE)

theorem measurable_tiedFourStemEndpointRead (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) :
    Measurable (fun z : Level × ℝ => tiedFourStemEndpointRead D a b z.1 z.2) := by
  let Ω := (Level × ℝ) × VectorBrownianSample 1
  let Y (z : Ω) (r : Level) := edgeField (responseScalarRow D) a (fun _ => z.1.2) z.2 r 0
  have hm : Measurable (fun z : Ω => scalarColumnGradient D z.1.1 (Y z z.1.1)) :=
    (gradient_measurable D).comp
      (measurable_fst.fst.prodMk (measurable_nativeResponseField D clock a measurable_fst.fst))
  have hd : Measurable (fun z : Ω => scalarColumnGradient D b (Y z b)) :=
    (gradient_measurable D).comp
      (measurable_const.prodMk (measurable_nativeResponseField D clock a measurable_const))
  exact measurable_nativeResponseEdgeIntegral D clock a b (hm.mul (hd.pow_const 2))

theorem measurable_tiedFourFarEndpointRead (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) :
    Measurable (fun z : Level × ℝ => tiedFourFarEndpointRead D a b z.1 z.2) := by
  let Ω := (Level × ℝ) × VectorBrownianSample 1
  let Y (z : Ω) := edgeField (responseScalarRow D) a (fun _ => z.1.2) z.2 b 0
  have hy : Measurable Y := measurable_nativeResponseField D clock a measurable_const
  have hm := (gradient_measurable D).comp ((measurable_const (a := b)).prodMk hy)
  have hd := (tiedFourPairContinuation_joint_measurable D b).comp (measurable_fst.fst.prodMk hy)
  exact measurable_nativeResponseEdgeIntegral D clock a b (hm.mul hd)

private theorem measurable_tiedFourTransitionCube (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) :
    Measurable (scalarColumnTransition D a b (fun y => scalarColumnGradient D b y ^ 3)) := by
  let β := Real.sqrt (scalarSpeed D)
  let W := C(Paper.Overlap,ℝ)
  let Y (z : ℝ × W) := parisiPhysicalRestartEndpoint β (imageProfile D) a b hab z
  have hy : Measurable Y :=
    measurable_parisiPhysicalRestartEndpoint β (Real.sqrt_pos.2 clock.1.2.2.1).ne'
      (imageProfile D) a b hab
  have hg : Measurable (fun z : ℝ × W => scalarColumnGradient D b (Y z) ^ 3) :=
    ((gradient_measurable D).comp ((measurable_const (a := b)).prodMk hy)).pow_const 3
  have he : (scalarColumnTransition D a b (fun y => scalarColumnGradient D b y ^ 3)) =
      fun x => ∫ w, scalarColumnGradient D b (Y (x,w)) ^ 3 ∂Paper.canonicalWienerMeasure :=
    funext fun x => scalarColumnTransition_eq_pinned D a b hab _ x
  rw [he]
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := Paper.canonicalWienerMeasure)).measurable

theorem measurable_tiedFourTwoLeafEndpointRead (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {v k : ℕ} (T : MarkedSkeleton v k) (root split : Fin (v+1))
    (ordered : T.level root ≤ T.level split) :
    Measurable (fun z : ℝ × AddressChoice v => tiedFourTwoLeafEndpointRead D T root split z.1 z.2) := by
  let a := varianceMap D (T.level root)
  let b := varianceMap D (T.level split)
  have mono := clock.1.2.2.2.2.1.monotone
  have hab : a ≤ b := mono ordered
  let F (z : ℝ × AddressChoice v) := tiedFourTwoLeafEndpointRead D T root split z.1 z.2
  let E := MeasurableEquiv.prodSumDistrib ℝ (Fin (v+1)) (Fin (v+1) × ℝ)
  have hf : Measurable (F ∘ E.symm) := by
    apply measurable_fun_sum
    · apply measurable_from_prod_countable_left
      intro i
      change Measurable (fun x => if i = split then
        scalarColumnTransition D a b (fun y => scalarColumnGradient D b y ^ 3) x else 0)
      by_cases hi : i = split
      · simpa only [hi,ite_true] using measurable_tiedFourTransitionCube D clock a b hab
      · simp only [hi,ite_false,measurable_const]
    · let Q (w : ℝ) := varianceMap D (freeQuantile D w)
      have hq : Measurable Q := mono.measurable.comp (parisiFreeQuantile_measurable D.profile.val D.s)
      let A (z : ℝ × (Fin (v+1) × ℝ)) := (Q z.2.2,z.1)
      have hA : Measurable A := (hq.comp measurable_snd.snd).prodMk measurable_fst
      change Measurable (fun z : ℝ × (Fin (v+1) × ℝ) =>
        if z.2.1 = split then tiedFourStemEndpointRead D a b (A z).1 (A z).2 else
        tiedFourFarEndpointRead D a b (A z).1 (A z).2)
      exact Measurable.ite (measurable_snd.fst (measurableSet_singleton _))
        ((measurable_tiedFourStemEndpointRead D clock a b).comp hA)
        ((measurable_tiedFourFarEndpointRead D clock a b).comp hA)
  have he : (F ∘ E.symm) ∘ E = F :=
    funext fun z => congrArg F (E.symm_apply_apply z)
  change Measurable F
  rw [← he]
  exact hf.comp E.measurable

private theorem norm_nativeResponseEdgeIntegral_le_one (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (x : ℝ) (F : VectorBrownianSample 1 → ℝ)
    (hF : ∀ w, ‖F w‖ ≤ 1) :
    ‖∫ w, F w ∂freshEdge (responseScalarRow D) 0 a b (fun _ => x)‖ ≤ 1 := by
  let P := freshEdge (responseScalarRow D) 0 a b (fun _ => x)
  let _ : IsProbabilityMeasure P :=
    edgeProb _ (responseScalarRow_admissible D clock) 0 a b (fun _ => x) hab
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (.of_forall hF)

theorem norm_tiedFourTwoLeafEndpointRead_le_one (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {v k : ℕ} (T : MarkedSkeleton v k) (root split : Fin (v+1))
    (ordered : T.level root ≤ T.level split) (x : ℝ) (a' : AddressChoice v) :
    ‖tiedFourTwoLeafEndpointRead D T root split x a'‖ ≤ 1 := by
  let a := varianceMap D (T.level root)
  let b := varianceMap D (T.level split)
  have hab : a ≤ b := clock.1.2.2.2.2.1.monotone ordered
  rcases a' with i|⟨i,w⟩
  · by_cases hi : i = split
    · simp only [tiedFourTwoLeafEndpointRead,hi,ite_true]
      rw [scalarColumnTransition_eq_pinned D a b hab]
      apply norm_scalarTransitionExpectation_le
      intro y
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (gradient_norm D b y)
    · simp [tiedFourTwoLeafEndpointRead,hi]
  · let q := varianceMap D (freeQuantile D w)
    let Y (ω : VectorBrownianSample 1) (c : Level) :=
      edgeField (responseScalarRow D) a (fun _ => x) ω c 0
    by_cases hi : i = split
    · simp only [tiedFourTwoLeafEndpointRead,hi,ite_true,tiedFourStemEndpointRead]
      change ‖∫ ω, scalarColumnGradient D q (Y ω q) * scalarColumnGradient D b (Y ω b)^2
        ∂freshEdge (responseScalarRow D) 0 a b (fun _ => x)‖ ≤ 1
      refine norm_nativeResponseEdgeIntegral_le_one D clock a b hab x _ fun ω => ?_
      rw [norm_mul,norm_pow]
      exact (mul_le_mul (gradient_norm D q _)
        (pow_le_one₀ (norm_nonneg _) (gradient_norm D b _))
        (pow_nonneg (norm_nonneg _) 2) zero_le_one).trans_eq (one_mul 1)
    · simp only [tiedFourTwoLeafEndpointRead,hi,ite_false,tiedFourFarEndpointRead,tiedFourEdgeRead]
      change ‖∫ ω, scalarColumnGradient D b (Y ω b) * tiedFourPairContinuation D b q (Y ω b)
        ∂freshEdge (responseScalarRow D) 0 a b (fun _ => x)‖ ≤ 1
      refine norm_nativeResponseEdgeIntegral_le_one D clock a b hab x _ fun ω => ?_
      rw [norm_mul]
      exact (mul_le_mul (gradient_norm D b _) (tiedFourPairJet_bound D clock.1.2.2.1 b q _).1
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end SKUpper.Route
