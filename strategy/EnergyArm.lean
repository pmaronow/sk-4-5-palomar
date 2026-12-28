module
public import EnergyCondCauchy
public import EnergyCovarianceOperator
public import EnergyRootConditional

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def exteriorVector (D : Trial) (q : Level) (H : Path.Point D → ℝ) : Path.Point D → Field D.N :=
  (Path.law D)[(fun ω => H ω • Path.residual D q ω)|Path.past D q]

theorem residual_measurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    Measurable (Path.residual D q) := by
  have hs : Measurable (Path.spin D) :=
    (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
      (measurable_snd.comp (Path.measurable_sample D))
  exact hs.sub ((x_past D hN hρ q).mono (Path.pastLe hN hρ q) le_rfl)

theorem exteriorVector_past (D : Trial) (q : Level) (H : Path.Point D → ℝ) :
    Measurable[Path.past D q] (exteriorVector D q H) := stronglyMeasurable_condExp.measurable

private theorem inner_unit_self (D : Trial) (v : Field D.N) : ⟪sweepUnit D v,v⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv,sweepUnit]
  rw [sweepUnit,real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]

theorem exteriorVector_sq_norm_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level)
    {H : Path.Point D → ℝ} (hH : MemLp H 2 (Path.law D)) :
    ∀ᵐ ω ∂Path.law D, ‖exteriorVector D q H ω‖^2 ≤
      ‖covarianceOperator D q ω‖ * (Path.law D)[(fun z => (H z)^2)|Path.past D q] ω := by
  let P := Path.law D
  let ambient : MeasurableSpace (Path.Point D) := inferInstance
  let m := Path.past D q
  let _ : MeasurableSpace (Path.Point D) := ambient
  let R := Path.residual D q
  let B := exteriorVector D q H
  let V := fun ω => sweepUnit D (B ω)
  let X := fun ω => H ω • R ω
  let Y := fun ω => ⟪V ω,R ω⟫_ℝ
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hm : m ≤ (inferInstance : MeasurableSpace (Path.Point D)) := Path.pastLe hN hρ q
  have hv : Measurable[m] V := Path.unitMeas (exteriorVector_past D q H)
  have hV (ω : Path.Point D) : ‖V ω‖ ≤ 1 := Path.unitNorm D _
  have hr : Measurable R := residual_measurable D hN hρ q
  have hI : Integrable X P := by
    refine ((hH.integrable (by norm_num)).norm.const_mul 2).mono'
      (hH.aestronglyMeasurable.smul hr.aestronglyMeasurable) (.of_forall fun ω => ?_)
    change ‖H ω • R ω‖ ≤ 2*‖H ω‖
    rw [norm_smul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (Path.residualNorm D q ω) (norm_nonneg _)
  have hY : MemLp Y 2 P := by
    refine MemLp.of_bound ((hv.mono hm le_rfl).inner hr).aestronglyMeasurable 2 (.of_forall fun ω => ?_)
    change ‖⟪V ω,R ω⟫_ℝ‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hV ω) (Path.residualNorm D q ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 2))
  have hX : Integrable (fun ω => ⟪V ω,X ω⟫_ℝ) P := by
    have he : (fun ω => ⟪V ω,X ω⟫_ℝ) = (fun ω => H ω*Y ω) := funext fun ω => real_inner_smul_right _ _ _
    rw [he]
    exact hH.integrable_mul hY
  have he := condExp_bilin_of_stronglyMeasurable_left (μ:=P) (m:=m) (innerSL ℝ) hv.stronglyMeasurable hX hI
  have hVar := Path.condExp_projected_square hN hρ hv hV
  have hCS := condExp_mul_sq_le (μ:=P) hH hY m
  have hH0 := condExp_nonneg (μ:=P) (m:=m)
    (show 0 ≤ᵐ[P] (fun z => (H z)^2) from .of_forall fun ω => sq_nonneg (H ω))
  filter_upwards [he,hVar,hCS,hH0] with ω heω hVarω hCSω hH0ω
  change P[(fun z => ⟪V z,X z⟫_ℝ)|m] ω = ⟪sweepUnit D (B ω),B ω⟫_ℝ at heω
  simp only [X,real_inner_smul_right] at heω
  rw [inner_unit_self D] at heω
  change P[(fun z => H z*Y z)|m] ω = ‖B ω‖ at heω
  change P[(fun z => (Y z)^2)|m] ω = Path.covarianceForm D q (V ω) ω at hVarω
  change (P[(fun z => H z*Y z)|m] ω)^2 ≤ P[(fun z => (H z)^2)|m] ω * P[(fun z => (Y z)^2)|m] ω at hCSω
  rw [heω,hVarω,covarianceForm_eq_inner,mul_comm] at hCSω
  have hQ : ⟪V ω,covarianceOperator D q ω (V ω)⟫_ℝ ≤ ‖covarianceOperator D q ω‖ := by
    calc
      _ ≤ |⟪V ω,covarianceOperator D q ω (V ω)⟫_ℝ| := le_abs_self _
      _ ≤ ‖V ω‖*‖covarianceOperator D q ω (V ω)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1*‖covarianceOperator D q ω (V ω)‖ := mul_le_mul_of_nonneg_right (hV ω) (norm_nonneg _)
      _ ≤ ‖covarianceOperator D q ω‖ := by
        rw [one_mul]
        exact ((covarianceOperator D q ω).le_opNorm (V ω)).trans
          ((mul_le_mul_of_nonneg_left (hV ω) (norm_nonneg _)).trans_eq (mul_one _))
  exact hCSω.trans (mul_le_mul_of_nonneg_right hQ hH0ω)

end
end SKSharp.Energy
