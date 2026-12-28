module
public import EnergyConditionalPrediction
public import SKUpper.W.K_5_3c_marginals_bd8a030d69d3.Main

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

abbrev UnitPredictionTest (D : Trial) := {v : Field D.N // ‖v‖ ≤ 1} × Icc (0:ℝ) 1

def branchProjectedSq (D : Trial) (p : Level) (v : Field D.N) (z : MomentBranch D) : ℝ :=
  ⟪v,Path.branchResidual D p z⟫_ℝ^2

def branchCenteredSq (D : Trial) (v : Field D.N) (c : ℝ) (z : MomentBranch D) : ℝ :=
  (⟪v,Path.branchSpin D z⟫_ℝ - c)^2

theorem branchProjectedSq_measurable (D : Trial) (p : Level) (v : Field D.N) :
    Measurable (branchProjectedSq D p v) :=
  (measurable_const.inner (Path.branchResidual_measurable D p)).pow_const 2

theorem branchCenteredSq_measurable (D : Trial) (v : Field D.N) (c : ℝ) :
    Measurable (branchCenteredSq D v c) :=
  ((measurable_const.inner (Path.branchSpin_measurable D)).sub_const c).pow_const 2

theorem branchProjectedSq_bound (D : Trial) (p : Level) {v : Field D.N} (hv : ‖v‖ ≤ 1) (z : MomentBranch D) :
    ‖branchProjectedSq D p v z‖ ≤ 4 := by
  rw [branchProjectedSq,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  have h := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hv (Path.branchResidual_norm D p z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)

theorem branchCenteredSq_bound (D : Trial) {v : Field D.N} (hv : ‖v‖ ≤ 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (z : MomentBranch D) : ‖branchCenteredSq D v c z‖ ≤ 4 := by
  rw [branchCenteredSq,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  have h : |⟪v,Path.branchSpin D z⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm v (Path.branchSpin D z)).trans
    (by rw [Path.branchSpin_norm,mul_one]; exact hv)
  have hw := (abs_sub _ c).trans (add_le_add h ((abs_of_nonneg hc.1).trans_le hc.2))
  exact (pow_le_pow_left₀ (abs_nonneg _) hw 2).trans_eq (by norm_num)

theorem branch_prediction_test (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (s : UnitPredictionTest D) :
    ∀ᵐ ω ∂physicalLaw D,
      (∫ z, branchProjectedSq D p s.1 z ∂momentBranchKernel D q p ω) ≤
        ∫ z, branchCenteredSq D s.1 s.2 z ∂momentBranchKernel D q p ω := by
  have hR := branchIntegral_eq_condExp D hN hρ hqp (branchProjectedSq_measurable D p s.1).stronglyMeasurable
    (branchProjectedSq_bound D p s.1.property)
  have hS := branchIntegral_eq_condExp D hN hρ hqp (branchCenteredSq_measurable D s.1 s.2).stronglyMeasurable
    (branchCenteredSq_bound D s.1.property s.2.property)
  have hC := conditional_prediction_sq_le D hN hρ hqp s.1 s.2
  have h : ∀ᵐ ω : Path.Point D ∂Path.law D,
      (∫ z, branchProjectedSq D p s.1 z ∂momentBranchKernel D q p (show Sample D from ω)) ≤
        ∫ z, branchCenteredSq D s.1 s.2 z ∂momentBranchKernel D q p (show Sample D from ω) :=
    hR.le.trans (hC.trans hS.symm.le)
  exact h

theorem branch_prediction_uniform (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) : ∀ᵐ ω ∂physicalLaw D, ∀ s : UnitPredictionTest D,
      (∫ z, branchProjectedSq D p s.1 z ∂momentBranchKernel D q p ω) ≤
        ∫ z, branchCenteredSq D s.1 s.2 z ∂momentBranchKernel D q p ω := by
  have : IsMarkovKernel (momentBranchKernel D q p) := (Path.forkEntrance D hN hρ q p hqp).1
  obtain ⟨S,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense (UnitPredictionTest D)
  have : Countable S := hCount.to_subtype
  have h (s : S) := branch_prediction_test D hN hρ hqp s.val
  filter_upwards [ae_all_iff.mpr h] with ω hω s
  let K := momentBranchKernel D q p ω
  have hV : Continuous (fun s : UnitPredictionTest D => (s.1 : Field D.N)) := continuous_subtype_val.comp continuous_fst
  have hC : Continuous (fun s : UnitPredictionTest D => (s.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have hF : Continuous (fun s : UnitPredictionTest D => ∫ z, branchProjectedSq D p s.1 z ∂K) := by
    refine continuous_of_dominated (bound:=fun _ => (4:ℝ))
      (fun s => (branchProjectedSq_measurable D p s.1).aestronglyMeasurable)
      (fun s => .of_forall (branchProjectedSq_bound D p s.1.property)) (integrable_const _) (.of_forall fun z => ?_)
    exact (hV.inner continuous_const).pow 2
  have hG : Continuous (fun s : UnitPredictionTest D => ∫ z, branchCenteredSq D s.1 s.2 z ∂K) := by
    refine continuous_of_dominated (bound:=fun _ => (4:ℝ))
      (fun s => (branchCenteredSq_measurable D s.1 s.2).aestronglyMeasurable)
      (fun s => .of_forall (branchCenteredSq_bound D s.1.property s.2.property)) (integrable_const _) (.of_forall fun z => ?_)
    exact ((hV.inner continuous_const).sub hC).pow 2
  have he := closure_minimal (show S ⊆ {s : UnitPredictionTest D |
    (∫ z, branchProjectedSq D p s.1 z ∂K) ≤ ∫ z, branchCenteredSq D s.1 s.2 z ∂K} from fun s hs => hω ⟨s,hs⟩)
    (isClosed_le hF hG)
  rw [hDense.closure_eq] at he
  exact he (Set.mem_univ s)

theorem forkMarginals : MomentForkMarginalsStatement :=
  SKUpper.W.K_5_3c_marginals_bd8a030d69d3.main native.spin vectorLawNative

end
end SKSharp.Energy
