module
public import EnergyForkRegression
public import EnergyConditional
public import EnergyQuadraticMoment

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

theorem branchPrediction_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p : Level} (hqp : q < p)
    {v : Field D.N} (hv : ‖v‖ ≤ 1) : ∀ᵐ ω ∂physicalLaw D,
      (∫ z, branchProjectedSq D p v z ∂momentBranchKernel D q p ω) ≤ 4320/elapsedClock D q p := by
  let P := Path.law D
  let R := fun ω : Path.Point D => ⟪v,Path.residual D p ω⟫_ℝ^2
  let X := fun ω : Path.Point D => Exit.proj v (Path.residual D p ω)
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hν : Measurable[Path.past D q] (fun _ : Path.Point D => v) := measurable_const
  have hRi : Integrable R P := by
    refine Integrable.of_bound ((measurable_const.inner (residual_measurable D hN hρ p)).pow_const 2).aestronglyMeasurable 4
      (.of_forall fun ω => ?_)
    exact branchProjectedSq_bound D p hv (physicalBranchRecord D p ω)
  have hXi : Integrable X P := by
    simpa only [X,pow_one] using Path.projIntegrable hN hρ hν p 1
  have hC := condExp_le_const_of_tested (Path.pastLe hN hρ q) hRi (4320/elapsedClock D q p) ?_
  swap
  · intro E hE
    have hT := Path.projectedMoment hN hρ hqp hν hE 1
    refine (integral_mono_ae hRi.integrableOn hXi.integrableOn (.of_forall fun ω => ?_)).trans ?_
    · rw [show R ω = ‖v‖^2*X ω from (proj_weight_eq v (Path.residual D p ω)).symm]
      exact mul_le_of_le_one_left (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (one_pow _))
    · simpa only [X,pow_one,Nat.factorial_one,Nat.cast_one,mul_one,← mul_div_assoc,
        show (10:ℝ)*432=4320 by norm_num] using hT
  have hB := branchIntegral_eq_condExp D hN hρ hqp.le (branchProjectedSq_measurable D p v).stronglyMeasurable
    (branchProjectedSq_bound D p hv)
  have h : ∀ᵐ ω : Path.Point D ∂P,
      (∫ z, branchProjectedSq D p v z ∂momentBranchKernel D q p (show Sample D from ω)) ≤
        4320/elapsedClock D q p := hB.le.trans hC
  exact h

theorem branchPrediction_clock_uniform (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p : Level} (hqp : q < p) :
    ∀ᵐ ω ∂physicalLaw D, ∀ v : Field D.N, ‖v‖ ≤ 1 →
      (∫ z, branchProjectedSq D p v z ∂momentBranchKernel D q p ω) ≤ 4320/elapsedClock D q p := by
  let V := {v : Field D.N // ‖v‖ ≤ 1}
  obtain ⟨S,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense V
  have : Countable S := hCount.to_subtype
  have h (v : S) := branchPrediction_clock D hN hρ hqp v.val.property
  have : IsMarkovKernel (momentBranchKernel D q p) := (Path.forkEntrance D hN hρ q p hqp.le).1
  filter_upwards [ae_all_iff.mpr h] with ω hω v hv
  let K := momentBranchKernel D q p ω
  have hF : Continuous (fun s : V => ∫ z, branchProjectedSq D p s z ∂K) := by
    refine continuous_of_dominated (bound:=fun _ => (4:ℝ))
      (fun s => (branchProjectedSq_measurable D p s).aestronglyMeasurable)
      (fun s => .of_forall (branchProjectedSq_bound D p s.property)) (integrable_const _) (.of_forall fun z => ?_)
    exact (continuous_subtype_val.inner continuous_const).pow 2
  have he := closure_minimal (show S ⊆ {s : V |
    (∫ z, branchProjectedSq D p s z ∂K) ≤ 4320/elapsedClock D q p} from fun s hs => hω ⟨s,hs⟩)
    (isClosed_le hF continuous_const)
  rw [hDense.closure_eq] at he
  exact he (Set.mem_univ (⟨v,hv⟩ : V))

end
end SKSharp.Energy
