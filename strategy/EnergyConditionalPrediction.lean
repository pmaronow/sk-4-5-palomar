module
public import EnergyBranchArm
public import Mathlib.Probability.CondVar

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem spin_measurable (D : Trial) : Measurable (Path.spin D) :=
  (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
    (measurable_snd.comp (Path.measurable_sample D))

theorem conditional_prediction_sq_le_known (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (v : Field D.N) (c : Path.Point D → ℝ)
    (hc : StronglyMeasurable[Path.past D p] c) (hc₂ : MemLp c 2 (Path.law D)) :
    (Path.law D)[(fun ω => ⟪v,Path.residual D p ω⟫_ℝ^2)|Path.past D q] ≤ᵐ[Path.law D]
      (Path.law D)[(fun ω => (⟪v,Path.spin D ω⟫_ℝ-c ω)^2)|Path.past D q] := by
  let P := Path.law D
  let Y := fun ω : Path.Point D => ⟪v,Path.spin D ω⟫_ℝ
  let X := fun ω : Path.Point D => Y ω-c ω
  let R := fun ω : Path.Point D => ⟪v,Path.residual D p ω⟫_ℝ^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hi : Integrable (Path.spin D) P := Integrable.of_bound (spin_measurable D).aestronglyMeasurable 1
    (.of_forall fun ω => (Path.spinNorm D ω).le)
  have hYLp : MemLp Y 2 P := by
    refine MemLp.of_bound (measurable_const.inner (spin_measurable D)).aestronglyMeasurable ‖v‖
      (.of_forall fun ω => ?_)
    unfold Y
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Path.spinNorm,mul_one])
  have hX : MemLp X 2 P := hYLp.sub hc₂
  have hCi : Integrable c P := hc₂.integrable (by norm_num)
  have hS := (innerSL ℝ v).comp_condExp_comm (m:=Path.past D p) (μ:=P) hi
  have hC : P[X|Path.past D p] =ᵐ[P] fun ω => ⟪v,Path.x D p ω⟫_ℝ-c ω := by
    filter_upwards [hS,spin_condExp D hN hρ p,
      condExp_sub (hYLp.integrable (by norm_num)) hCi (Path.past D p)] with ω hs hp he
    change P[X|Path.past D p] ω = P[Y|Path.past D p] ω - P[c|Path.past D p] ω at he
    rw [he,condExp_of_stronglyMeasurable (Path.pastLe hN hρ p) hc hCi]
    change ⟪v,P[Path.spin D|Path.past D p] ω⟫_ℝ = P[Y|Path.past D p] ω at hs
    rw [← hs,hp]
  have hV : condVar (Path.past D p) X P =ᵐ[P] P[R|Path.past D p] := by
    unfold condVar
    apply condExp_congr_ae
    filter_upwards [hC] with ω hω
    change (X ω - P[X|Path.past D p] ω)^2 = R ω
    rw [hω]
    unfold X Y R Path.residual
    rw [inner_sub_right]
    ring
  have hJ := hV.symm.le.trans (condVar_ae_le_condExp_sq (Path.pastLe hN hρ p) hX)
  have h := condExp_mono (μ:=P) (m:=Path.past D q) integrable_condExp integrable_condExp hJ
  exact (condExp_condExp_of_le (Path.pastMono D hqp) (Path.pastLe hN hρ p)).symm.le.trans
    (h.trans (condExp_condExp_of_le (Path.pastMono D hqp) (Path.pastLe hN hρ p)).le)

theorem conditional_prediction_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (v : Field D.N) (c : ℝ) :
    (Path.law D)[(fun ω => ⟪v,Path.residual D p ω⟫_ℝ^2)|Path.past D q] ≤ᵐ[Path.law D]
      (Path.law D)[(fun ω => (⟪v,Path.spin D ω⟫_ℝ-c)^2)|Path.past D q] := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  exact conditional_prediction_sq_le_known D hN hρ hqp v (fun _ => c) stronglyMeasurable_const (memLp_const _)

end
end SKSharp.Energy
