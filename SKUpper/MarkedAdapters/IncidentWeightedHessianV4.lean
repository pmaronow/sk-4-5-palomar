module
public import SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import SKUpper.MarkedAdapters.EuclideanParameterJetsV4
import SKUpper.MarkedAdapters.IncidentLogSpatialJetsV4
import SKUpper.MarkedAdapters.IncidentRecordSpatialJetsV4
import SKUpper.Marked.SubdivisionObservedRecords
import QuantitativePaper.LocalSmoothIntegralJets
import QuantitativePaper.NormalizedExponentialObservableJets
import FourPapersCommon.ExponentialDensityHessian
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Filter MeasureTheory Set ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Topology ContDiff NNReal ENNReal BigOperators

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private continuationLogDensity measurable_continuationLogDensity continuation_reference_density
  measurable_readTreeTest from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

@[no_expose] def completeContinuationLogV4 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ) (g : EuclideanSpace ℝ (Edge m))
    (y : RowRecords m T) : ℝ := by
  exact R.s * rowPotential R (WithLp.ofLp g) 0 0 + continuationLogDensity R (WithLp.ofLp g) q T x y

def selectedLogTraceV4 {I Ω : Type} [Fintype I] (p : I → Bool) (L : EuclideanSpace ℝ I → Ω → ℝ)
    (g : EuclideanSpace ℝ I) (y : Ω) : ℝ :=
  ∑ e, if p e then
    (fderiv ℝ (fun u => L u y) g (EuclideanSpace.basisFun I ℝ e)) ^ 2 +
      fderiv ℝ (fderiv ℝ (fun u => L u y)) g (EuclideanSpace.basisFun I ℝ e) (EuclideanSpace.basisFun I ℝ e)
    else 0

private theorem exponential_integral_diagonal_hessianV4 {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (L : EuclideanSpace ℝ I → Ω → ℝ) (P : Ω → ℝ)
    (hmL : Measurable (fun p : Ω × EuclideanSpace ℝ I => L p.2 p.1)) (hmP : Measurable P)
    (A : ℝ) (hA : 0 ≤ A) (hP : ∀ y, ‖P y‖ ≤ A)
    (K : ℝ) (hK : 0 ≤ K) (hJets : ∀ y, SpatialLogJetsV4 (fun u => L u y) K)
    (hInt : ∀ g, Integrable (fun y => Real.exp (L g y)) μ) (g v : EuclideanSpace ℝ I) :
    let W := fun u y => Real.exp (L u y) * P y
    let S := fun y => (fderiv ℝ (fun u => L u y) g v)^2 + fderiv ℝ (fderiv ℝ (fun u => L u y)) g v v
    Integrable (fun y => W g y * S y) μ ∧
      fderiv ℝ (fderiv ℝ (fun u => ∫ y, W u y ∂μ)) g v v = ∫ y, W g y * S y ∂μ := by
  intro W S
  let C := 1+K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCL (j : ℕ) (hpos : 1 ≤ j) (hj : j ≤ 2) (u : EuclideanSpace ℝ I) (y : Ω) :
      ‖iteratedFDeriv ℝ j (fun u => L u y) u‖ ≤ C^j := by
    apply ((hJets y).2 j hpos hj u).trans
    interval_cases j <;> dsimp [C]
    · linarith
    · nlinarith [sq_nonneg K]
  have hW (y : Ω) : ContDiff ℝ 2 (fun u => W u y) := (hJets y).1.exp.mul contDiff_const
  have hWmeas : Measurable (fun p : Ω × EuclideanSpace ℝ I => W p.2 p.1) :=
    hmL.exp.mul (hmP.comp measurable_fst)
  have hMeas (j : ℕ) (hj : j ≤ 2) (u : EuclideanSpace ℝ I) :
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ j (fun x => W x y) u) μ := by
    exact ((stronglyMeasurable_euclideanIteratedFDeriv_familyV4 _ hWmeas (n := 2) hW j hj).comp_measurable
      (measurable_id.prodMk (measurable_const (a := u)))).aestronglyMeasurable
  have hV (j : ℕ) (u : EuclideanSpace ℝ I) (y : Ω) :
      ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ I => P y) u‖ ≤ A*C^j := by
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hP y
    | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity
  have hBound (j : ℕ) (hj : j ≤ 2) (u : EuclideanSpace ℝ I) (y : Ω) :
      ‖iteratedFDeriv ℝ j (fun x => W x y) u‖ ≤
        exponentialObservableJetCoefficient j C * (Real.exp (L u y)*A) :=
    norm_iteratedFDeriv_exp_smul_observable_le 2 j (fun x => L x y) (fun _ => P y)
      (hJets y).1 contDiff_const hj C A hC hA (fun i hi hi' x => hCL i hi hi' x y) (fun i _ x => hV i x y) u
  have hLip (y : Ω) : LipschitzWith ⟨K,hK⟩ (fun u => L u y) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hJets y).1.differentiable (by norm_num))
    intro x
    exact_mod_cast (by simpa only [norm_iteratedFDeriv_one] using (hJets y).2 1 le_rfl (by decide) x :
      ‖fderiv ℝ (fun u => L u y) x‖ ≤ K)
  have hDom (u : EuclideanSpace ℝ I) (_ : u ∈ (univ : Set (EuclideanSpace ℝ I))) :
      ∃ s ∈ 𝓝 u, s ⊆ (univ : Set (EuclideanSpace ℝ I)) ∧ ∃ B : ℕ → Ω → ℝ,
        (∀ j, j ≤ 2 → Integrable (B j) μ) ∧
        ∀ j, j ≤ 2 → ∀ w ∈ s, ∀ y, ‖iteratedFDeriv ℝ j (fun x => W x y) w‖ ≤ B j y := by
    let B := fun j y => (exponentialObservableJetCoefficient j C * (Real.exp K*A)) * Real.exp (L u y)
    refine ⟨Metric.ball u 1,Metric.ball_mem_nhds u zero_lt_one,subset_univ _,B,
      fun j _ => (hInt u).const_mul _,?_⟩
    intro j hj w hw y
    have h := (hLip y).dist_le_mul w u
    rw [Real.dist_eq] at h
    change |L w y - L u y| ≤ K * dist w u at h
    have hDiff : L w y - L u y ≤ K := (le_abs_self _).trans (h.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hw).le hK))
    have hExp : Real.exp (L w y) ≤ Real.exp K * Real.exp (L u y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    apply (hBound j hj w y).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp hA)
      (exponentialObservableJetCoefficient_nonneg j C hC)).trans_eq (by dsimp [B]; ring)
  have hi : Integrable (fun y => iteratedFDeriv ℝ 2 (fun u => W u y) g) μ :=
    ((hInt g).mul_const A |>.const_mul (exponentialObservableJetCoefficient 2 C)).mono'
      (hMeas 2 le_rfl g) (.of_forall fun y => hBound 2 le_rfl g y)
  have hpoint (y : Ω) : iteratedFDeriv ℝ 2 (fun u => W u y) g (fun _ => v) = W g y * S y := by
    rw [iteratedFDeriv_two_apply]
    change exponentialDensityHessian (fun u => Real.exp (L u y) * P y) g v v = W g y * S y
    rw [exponentialDensityHessian_exp_mul_observable _ _ (hJets y).1 contDiff_const]
    have hc : fderiv ℝ (fun _ : EuclideanSpace ℝ I => P y) = 0 :=
      funext fun _ => fderiv_const_apply _
    simp only [exponentialDensityHessian,W,S]
    rw [hc]
    simp
    ring
  have hsec : iteratedFDeriv ℝ 2 (fun u => ∫ y, W u y ∂μ) g =
      ∫ y, iteratedFDeriv ℝ 2 (fun u => W u y) g ∂μ :=
    iteratedFDeriv_integral_of_locally_dominated_derivatives 2 μ W univ isOpen_univ
      (fun y => by simpa using (hW y).contDiffOn) (fun j hj u _ => hMeas j hj u) hDom 2 le_rfl g (mem_univ g)
  refine ⟨?_,?_⟩
  · simp_rw [← hpoint]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ I) ℝ (fun _ => v)).integrable_comp hi
  · rw [← iteratedFDeriv_two_apply (m := fun _ => v),hsec,ContinuousMultilinearMap.integral_apply hi]
    simp_rw [hpoint]

theorem gaussianHeatTrace_weightedTreeTest_eqV4
    (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (p : Edge ((D.N-1)+2) → Bool) (t : ℝ) :
    let L := completeContinuationLogV4 R G.level G.tree 0
    let w := gaussianSelectedScale p t
    gaussianHeatTrace p (weightedTreeTest D R G P) t =
      (1 / 2 : ℝ) * ∫ z, rootWeight R (w z) *
        (∫ y, readTreeTest D G P y * selectedLogTraceV4 p L (w z) y
          ∂treeContinuation R (WithLp.ofLp (w z)) G.level G.tree 0) ∂stdGaussian _ := by
  intro L w
  classical
  let m := (D.N-1)+2
  let μ := referenceContinuation m G.tree
  let U := fun g : EuclideanSpace ℝ (Edge m) => R.s * rowPotential R (WithLp.ofLp g) 0 0
  let l := fun (g : EuclideanSpace ℝ (Edge m)) y => continuationLogDensity R (WithLp.ofLp g) G.level G.tree 0 y
  let ν := fun g : EuclideanSpace ℝ (Edge m) => treeContinuation R (WithLp.ofLp g) G.level G.tree 0
  let f := fun g y => ENNReal.ofReal (Real.exp (l g y))
  let Q := readTreeTest D G P
  have hL (g) (y) : L g y = U g + l g y := rfl
  have hc (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  have hm : Measurable (fun p : RowRecords m G.tree × EuclideanSpace ℝ (Edge m) => l p.2 p.1) :=
    (measurable_continuationLogDensity R G.level G.tree (fun i => (hc i).measurable)).comp
      ((((WithLp.measurable_ofLp 2 (Couplings m)).comp measurable_snd).prodMk measurable_const).prodMk measurable_fst)
  have hf (g) : Measurable (f g) := (hm.comp (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal
  have hν (g) : ν g = μ.withDensity (f g) :=
    continuation_reference_density R G.level G.tree (fun i => (hc i).measurable) (WithLp.ofLp g) 0
  let := SKUpper.Subdivision.rowRecordKernel_markov_admissible R hR G.level G.schedule.1 G.tree
  have hp (g) : IsProbabilityMeasure (ν g) := by
    dsimp only [ν]
    rw [← SKUpper.Subdivision.rowRecordKernel_apply_admissible R hR G.level G.schedule.1 G.tree (WithLp.ofLp g,0)]
    infer_instance
  have hInt (g) : Integrable (fun y => Real.exp (L g y)) μ := by
    have hmass : (∫⁻ y, f g y ∂μ) = 1 := by
      rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hν]
      let := hp g
      exact measure_univ
    have hi := integrable_toReal_of_lintegral_ne_top (hf g).aemeasurable (by rw [hmass]; exact ENNReal.one_ne_top)
    have h : Integrable (fun y => Real.exp (l g y)) μ := by
      simpa only [f,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hi
    simp_rw [hL,Real.exp_add]
    exact h.const_mul _
  obtain ⟨C,hC,hCjet⟩ := rowPotential_disorderJetsV4 R hc
  have hU : SpatialLogJetsV4 U (|R.s| * C) := (hCjet 0 0).scale _
  have hMeas : Measurable (fun p : RowRecords m G.tree × EuclideanSpace ℝ (Edge m) => L p.2 p.1) := by
    simp_rw [hL]
    exact (hU.1.continuous.measurable.comp measurable_snd).add hm
  obtain ⟨B,hB⟩ := continuationSpatialLogControlV4 m R hR G.depth G.level G.schedule.1 G.tree
  have hAll (y) : SpatialLogJetsV4 (fun u => L u y) (|R.s| * C+B) := by
    have hB' : SpatialLogJetsV4 (fun u => l u y) B := by
      refine ⟨(hB 0 y).1,fun j hj hj' => ?_⟩
      interval_cases j
      · simpa only [norm_iteratedFDeriv_one] using (hB 0 y).2.1
      · simpa only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] using (hB 0 y).2.2
    simp_rw [hL]
    exact hU.add hB'
  obtain ⟨A,hA⟩ := (Set.finite_range fun σ => ‖P σ‖).bddAbove
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA ⟨fun _ => fun _ => false,rfl⟩)
  have hQ (y) : ‖Q y‖ ≤ A := hA ⟨_,rfl⟩
  let W := fun g y => Real.exp (L g y) * Q y
  have hWeighted : weightedTreeTest D R G P = fun g => ∫ y, W g y ∂μ := by
    funext g
    change rootWeight R g * (∫ y, Q y ∂ν g) = ∫ y, W g y ∂μ
    rw [hν,integral_withDensity_eq_integral_toReal_smul (hf g) (.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    simp only [f,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul,W,hL,Real.exp_add,← mul_assoc]
    rfl
  let v := EuclideanSpace.basisFun (Edge m) ℝ
  let S := fun g e y => (fderiv ℝ (fun u => L u y) g (v e))^2 + fderiv ℝ (fderiv ℝ (fun u => L u y)) g (v e) (v e)
  have hess (g : EuclideanSpace ℝ (Edge m)) (e : Edge m) := exponential_integral_diagonal_hessianV4
    μ L Q hMeas (measurable_readTreeTest D G P) A hA₀ hQ _ (by positivity) hAll hInt g (v e)
  have hTrace (g : EuclideanSpace ℝ (Edge m)) :
      (∑ e, if p e then fderiv ℝ (fderiv ℝ (weightedTreeTest D R G P)) g (v e) (v e) else 0) =
      rootWeight R g * (∫ y, Q y * selectedLogTraceV4 p L g y ∂ν g) := by
    rw [hWeighted]
    have hsum : (∑ e, if p e then
          fderiv ℝ (fderiv ℝ (fun u => ∫ y, W u y ∂μ)) g (v e) (v e) else 0) =
        ∑ e, ∫ y, if p e then W g y * S g e y else 0 ∂μ := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : p e = true
      · simpa only [ite_eq_left he] using (hess g e).2
      · simp [he]
    rw [hsum,← integral_finsetSum]
    · rw [hν,integral_withDensity_eq_integral_toReal_smul (hf g) (.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun y => by
        simp only [f,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul,W,hL,Real.exp_add,rootWeight,
          selectedLogTraceV4,← mul_assoc,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : p e = true <;> simp [he,S,v,U,hL,mul_assoc]
    · intro e _
      by_cases he : p e = true
      · simpa only [ite_eq_left he] using (hess g e).1
      · simp [he]
  change (1/2 : ℝ) * (∫ z, ∑ e, if p e then
    fderiv ℝ (fderiv ℝ (weightedTreeTest D R G P)) (w z) (v e) (v e) else 0 ∂stdGaussian _) = _
  simp_rw [hTrace]
  rfl

end SKUpper.Marked.IncidentSpatial
