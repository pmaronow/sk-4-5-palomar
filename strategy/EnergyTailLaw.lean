module
public import EnergyScoreDerivative
public import EnergyTailScore

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

theorem measurable_tailNodeResidual (s : RSBScheme k) (β t : ℝ) (N i : ℕ) :
    Measurable (tailNodeResidual (n := n) s β t N i) := by
  unfold tailNodeResidual
  have hm : Measurable (fun z : VectorState n => vectorMagnetization s β t z.1 (N-i) z.2) :=
    (contDiff_vectorMagnetization_joint s β t (N-i)).continuous.measurable
  have hx : Measurable (fun p : FiniteHistory (VectorState n) N × Configuration n =>
      p.1 (Fin.ofNat (N+1) i)) :=
    (measurable_pi_apply (Fin.ofNat (N+1) i)).comp measurable_fst
  exact ((measurable_of_finite spinVector).comp measurable_snd).sub (hm.comp hx)

theorem terminalObservable_spatial_stieltjes (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (N : ℕ) (hN : N+1 ≤ k+2) (d : Configuration n → ℝ) (x v : Field n) :
    fderiv ℝ (vectorConditionalMean s β t p (fun _ => 0) d (N+1) 0) x v =
      ∫ z, d z.2 *
        (∑ i : Option (Fin N), vectorTailStieltjesWeight s N i *
          ⟪tailNodeResidual s β t (N+1) (stieltjesOffset i) z,v⟫_ℝ)
        ∂vectorTailPosteriorLaw s β t p x (N+1) := by
  let J := N+1
  let F := fun z : FiniteHistory (VectorState n) J × Configuration n => d z.2 *
    (∑ i : Option (Fin N), vectorTailStieltjesWeight s N i *
      ⟪tailNodeResidual s β t J (stieltjesOffset i) z,v⟫_ℝ)
  have hF : Measurable F := ((measurable_of_finite d).comp measurable_snd).mul
    (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_tailNodeResidual s β t J (stieltjesOffset i)).inner
        (𝕜 := ℝ) measurable_const))
  rw [terminalObservable_spatial_fderiv s β t p J hN d x v]
  change _ = ∫ z, F z ∂vectorTailPosteriorLaw s β t p x J
  rw [← vectorTailGaussianPosterior_map s β t p x J,
    integral_map (measurable_vectorTailCoordinateJointMap s β t p x J).aemeasurable
      hF.aestronglyMeasurable,
    vectorTailGaussianPosterior_eq_exp_density s β t p x J hN,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_vectorTailPosteriorLogDensity s β t p x J).exp.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,
      tailLogDensity_fderiv_eq_residual_sum s β t p N hN]
    unfold F
    simp only [vectorTailCoordinateJointMap]
    ring

end
end SKSharp.Energy
