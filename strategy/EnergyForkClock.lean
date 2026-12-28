module
public import EnergyForkPrediction
public import EnergyBranchClock
public import EnergyTailClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

theorem forkPredictionError_sq_le_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q < p) :
    (∫ z, (forkPredictionError D p z)^2 ∂momentForkLaw D q p) ≤ 4320/elapsedClock D q p := by
  let K := momentBranchKernel D q p
  let P := momentForkLaw D q p
  let X := fun z => (forkPredictionError D p z)^2
  let C := 4320/elapsedClock D q p
  have : IsMarkovKernel K := (Path.forkEntrance D hN hρ q p hqp.le).1
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := (forkMarginals D hN hρ q p hqp.le).1
  have hXm : Measurable X := (forkPredictionError_measurable D p).pow_const 2
  have hXb (z : ForkSample D) : ‖X z‖ ≤ 4 := by
    simpa only [X,norm_pow,Real.norm_eq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (forkPredictionError_bound D p z) 2
  have hXi : Integrable X P := Integrable.of_bound hXm.aestronglyMeasurable 4 (.of_forall hXb)
  have hXsplit : (∫ z, X z ∂P) = ∫ ω, ∫ z, X (ω,z) ∂(K ×ₖ K) ω ∂physicalLaw D := Measure.integral_compProd hXi
  rw [hXsplit]
  calc
    _ ≤ ∫ _ : Sample D, C ∂physicalLaw D := by
      refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (integrable_const _) ?_
      filter_upwards [branchPrediction_clock_uniform D hN hρ hqp] with ω hω
      rw [Kernel.prod_apply]
      have hxm : Measurable (fun z => X (ω,z)) := hXm.comp measurable_prodMk_left
      have hx : Integrable (fun z => X (ω,z)) ((K ω).prod (K ω)) := Integrable.of_bound hxm.aestronglyMeasurable 4
        (.of_forall fun z => hXb (ω,z))
      rw [integral_prod _ hx]
      calc
        _ ≤ ∫ _ : MomentBranch D, C ∂K ω := by
          refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (integrable_const _) ?_
          exact .of_forall (fun z => hω (Path.branchSpin D z) (Path.branchSpin_norm D z).le)
        _ = C := by rw [integral_const,probReal_univ,one_smul]
    _ = C := by rw [integral_const,probReal_univ,one_smul]

theorem elapsedClock_midpoint_lower (D : Trial) (hρ : 0 < D.ρ) {v : ℝ} (hv : 0 ≤ v)
    (q p : Level) (hq : (q:ℝ) ≤ (p:ℝ)/2) (hCDF : v ≤ cdf D ((p:ℝ)/2)) :
    clockMass D.N D.β D.ρ*v^2*((p:ℝ)/2) ≤ elapsedClock D q p := by
  let m : Level := ⟨(p:ℝ)/2,⟨by positivity [p.property.1],by linarith only [p.property.2]⟩⟩
  have hmp : m ≤ p := by change (p:ℝ)/2 ≤ p; linarith only [p.property.1]
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) := fun x _ hxy =>
    pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ _) (Paper.parisiCDF_monotone _ hxy) _
  have hI : (∫ x in (m:ℝ)..(p:ℝ), cdf D x^2) ≤ ∫ x in (q:ℝ)..(p:ℝ), cdf D x^2 :=
    intervalIntegral.integral_mono_interval hq hmp le_rfl (.of_forall fun _ => sq_nonneg _) hm.intervalIntegrable
  have hE := elapsedClock_lower D hρ hv m p hmp hCDF
  rw [show (p:ℝ)-(m:ℝ)=(p:ℝ)/2 by unfold m; ring] at hE
  exact hE.trans (mul_le_mul_of_nonneg_left hI (clockMass_pos D hρ).le)

theorem forkPredictionError_sq_le_midpoint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hp : 0 < (p:ℝ)) (hq : (q:ℝ) ≤ (p:ℝ)/2)
    {v : ℝ} (hv : 0 < v) (hCDF : v ≤ cdf D ((p:ℝ)/2)) :
    (∫ z, (forkPredictionError D p z)^2 ∂momentForkLaw D q p) ≤
      8640/(clockMass D.N D.β D.ρ*v^2*(p:ℝ)) := by
  have hqp : q < p := (show (q:ℝ) ≤ (p:ℝ)/2 from hq).trans_lt (half_lt_self hp)
  have h := elapsedClock_midpoint_lower D hρ hv.le q p hq hCDF
  refine (forkPredictionError_sq_le_clock D hN hρ hqp).trans ?_
  have hM := clockMass_pos D hρ
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4320) (by positivity) h).trans_eq ?_
  field_simp [hM.ne',hv.ne',hp.ne']
  norm_num

end
end SKSharp.Energy
