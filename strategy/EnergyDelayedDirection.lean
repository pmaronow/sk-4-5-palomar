module
public import EnergyQuadraticMoment
public import EnergyArm
public import Power

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

def directionResidual (D : Trial) (V : Path.Point D → Field D.N) (u : Level)
    (ω : Path.Point D) : ℝ := ⟪V ω,Path.residual D u ω⟫_ℝ

theorem directionResidual_memLp_top (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {V : Path.Point D → Field D.N} (hV : Measurable V) (hv : ∀ ω, ‖V ω‖ ≤ 1) (u : Level) :
    MemLp (directionResidual D V u) ⊤ (Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  refine MemLp.of_bound (hV.inner (residual_measurable D hN hρ u)).aestronglyMeasurable 2
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, directionResidual]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hv ω) (Path.residualNorm D u ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem directionResidual_delayed_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {s u : Level} (hsu : s < u) {V : Path.Point D → Field D.N} (hV : Measurable[Path.past D s] V)
    (hv : ∀ ω, ‖V ω‖ ≤ 1) (k : ℕ) :
    (∫ ω, (directionResidual D V u ω)^(2*k) ∂Path.law D) ≤
      10*k.factorial*(432/elapsedClock D s u)^k * ∫ ω, ‖V ω‖^(2*k) ∂Path.law D := by
  let P := Path.law D
  let W := fun ω => ‖V ω‖^(2*k)
  let Z := fun ω => Exit.proj (V ω) (Path.residual D u ω)^k
  let C := 10*k.factorial*(432/elapsedClock D s u)^k
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hm := Path.pastLe hN hρ s
  have hW : Measurable[Path.past D s] W := (continuous_norm.pow (2*k)).measurable.comp hV
  have hw (ω) : 0 ≤ W ω := pow_nonneg (norm_nonneg _) _
  have hWb (ω) : ‖W ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hw ω)]
    exact pow_le_one₀ (norm_nonneg _) (hv ω)
  have hiW : Integrable W P := Integrable.of_bound ((hW.mono hm le_rfl).aestronglyMeasurable)
    1 (.of_forall hWb)
  have hiZ : Integrable Z P := Path.projIntegrable hN hρ hV u k
  have he (ω : Path.Point D) : W ω*Z ω = (directionResidual D V u ω)^(2*k) := by
    unfold W Z directionResidual
    rw [pow_mul, pow_mul, ← mul_pow, proj_weight_eq]
  have hM := directionResidual_memLp_top D hN hρ (hV.mono hm le_rfl) hv u
  have hiP : Integrable (fun ω => W ω*Z ω) P :=
    ((Power.boundedPow hM (2*k)).integrable le_top).congr (.of_forall fun ω => (he ω).symm)
  simpa only [he] using
    integral_past_mul_le_of_tested hm hiZ hW.stronglyMeasurable hw hiP hiW C
      (fun E hE => Path.projectedMoment hN hρ hsu hV hE k)

theorem earlierDirection_fourth (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z s u : Level} (hzs : z ≤ s) (hsu : s < u) :
    (∫ ω, (directionResidual D (Path.x D z) u ω)^4 ∂Path.law D) ≤
      (2160/elapsedClock D s u)^2 * ∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D := by
  have h := directionResidual_delayed_moment D hN hρ hsu
    ((x_past D hN hρ z).mono (Path.pastMono D hzs) le_rfl) (Path.meanNorm D z) 2
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity))
  have hClock : 0 < elapsedClock D s u := Path.positive hρ hsu
  norm_num
  rw [div_pow,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end
end SKSharp.Energy
