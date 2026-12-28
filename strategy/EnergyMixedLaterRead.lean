module
public import EnergyMixedRead
public import MovingApplication

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

theorem readX_joint (D : Trial) : Measurable (fun z : Level × Path.Point D => Path.read D z.1 (Path.X D z.1) z.2) := by
  refine Path.read_joint measurable_id (F:=Path.X D) (fun σ => ?_)
  let f (z : Level × Path.Point D) := QuantitativePaper.overlap D.N z.2.2 σ
  have hf : Measurable f :=
    (measurable_of_finite (fun τ => QuantitativePaper.overlap D.N τ σ)).comp
      ((Path.measurable_sample D).snd.comp measurable_snd)
  have hg : Measurable (fun z : Level × Path.Point D => expectedSelfOverlap D z.1) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst
  exact hf.sub hg

theorem later_readX_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {ν : Measure Level} [IsFiniteMeasure ν]
    {a : Level → ℝ} (ha : Integrable a ν) (l r : Level) :
    Moving.later ν (fun q => Path.read D q (Path.X D q)) a l r =ᵐ[Path.law D]
      fun ω => Moving.later ν (Path.Y D) a l r ω - Moving.later ν (Path.xi D) a l r ω := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  let μ := ν.restrict (Ioc l r)
  let F := fun z : Level × Path.Point D => Path.read D z.1 (Path.X D z.1) z.2
  let G := fun z : Level × Path.Point D => Path.Y D z.1 z.2 - Path.xi D z.1 z.2
  have hF : Measurable F := readX_joint D
  have hG : Measurable G := (Path.Y_meas D).sub (Moving.xi_meas hN hρ)
  have hQ : ∀ᵐ ω ∂Path.law D, ∀ᵐ q ∂μ, F (q,ω) = G (q,ω) := by
    have he : MeasurableSet {z | F z = G z} := measurableSet_eq_fun hF hG
    exact (Measure.ae_ae_comm he).mp (.of_forall fun q => read_X_eq_Y_sub_xi D hρ q)
  have fInt (Y : Level → Path.Point D → ℝ) (hY : Measurable (Function.uncurry Y)) (B : ℝ)
      (hB : ∀ q ω, |Y q ω| ≤ B) (ω : Path.Point D) : Integrable (fun q => a q*Y q ω) μ := by
    have hM : Measurable (fun q => Y q ω) := hY.comp measurable_prodMk_right
    refine (ha.integrableOn.norm.const_mul B).mono' (ha.integrableOn.aestronglyMeasurable.mul hM.aestronglyMeasurable)
      (.of_forall fun q => ?_)
    rw [norm_mul,Real.norm_eq_abs (Y q ω),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _)
  filter_upwards [hQ] with ω hω
  unfold Moving.later
  calc
    _ = ∫ q, a q*(Path.Y D q ω-Path.xi D q ω) ∂μ := integral_congr_ae (hω.mono fun _ h => congrArg (_ * ·) h)
    _ = _ := by
      simp_rw [mul_sub]
      exact integral_sub (fInt (Path.Y D) (Path.Y_meas D) 4 (Path.Y_bound D) ω)
        (fInt (Path.xi D) (Moving.xi_meas hN hρ) 2 (Path.xi_bound D) ω)

end
end SKSharp.Energy
