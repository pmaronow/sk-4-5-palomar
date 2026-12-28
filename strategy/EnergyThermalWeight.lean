module
public import EnergyThermalConditional
public import EnergyReplacementPrice
public import QuantitativePaper.VectorCovarianceTraceTrivialBound

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false

theorem V_ae_le_one (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    ∀ᵐ ω ∂Path.law D, V D p ω ≤ 1 := by
  have hV := vectorMeasureSpinCovariance_trace_square_le_dimension (n:=D.N)
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' (oldTime_strict D hρ) p
  have hA := (measurePreserving_vectorMeasureSpinPathLaw_fst (n:=D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)).quasiMeasurePreserving.ae hV
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [hA,Thermal.covariance_ae_eq_native D hN hρ p] with ω hω he
  rw [V_eq,he,div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr D.positiveSize)),one_mul]
  exact hω

theorem V_memLp_top (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    MemLp (V D p) ⊤ (Path.law D) := by
  let F := fun z : Level × Path.Point D => V D z.1 z.2
  let T := fun ω : Path.Point D => (p,ω)
  have hF : Measurable F := measurable_V D hρ
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hm : Measurable (F ∘ T) := hF.comp hT
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [V_ae_le_one D hN hρ p] with ω hω
  rw [Real.norm_of_nonneg (V_nonneg D p ω)]
  exact hω

theorem covarianceForm_mean_memLp_top (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    MemLp (fun ω => Path.covarianceForm D p (Path.x D p ω) ω) ⊤ (Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  let Y := fun ω => ⟪Path.x D p ω,Path.residual D p ω⟫_ℝ^2
  have hY : MemLp Y ⊤ (Path.law D) := by
    have hx := (x_past D hN hρ p).mono (Path.pastLe hN hρ p) le_rfl
    refine MemLp.of_bound ((hx.inner (residual_measurable D hN hρ p)).pow_const 2).aestronglyMeasurable 4
      (.of_forall fun ω => ?_)
    rw [show Y ω = ⟪Path.x D p ω,Path.residual D p ω⟫_ℝ^2 from rfl,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    have h := (abs_real_inner_le_norm _ _).trans ((mul_le_mul (Path.meanNorm D p ω) (Path.residualNorm D p ω)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)
  exact (hY.condExp le_top).ae_eq (Path.condExp_projected_square hN hρ (x_past D hN hρ p) (Path.meanNorm D p))

theorem drawCentered_mean_zero (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    ∀ᵐ ω ∂Path.law D,
      (∫ z : Configuration D.N × Configuration D.N, QuantitativePaper.overlap D.N z.1 z.2 - selfOverlap D p ω
        ∂(Path.draw D p ω).prod (Path.draw D p ω)) = 0 := by
  filter_upwards [drawSpin_first D hρ p] with ω hw
  rw [integral_sub Integrable.of_finite (integrable_const _),integral_overlap_spin_product,
    integral_const,probReal_univ,one_smul]
  simp_rw [hw,selfOverlap_eq_mean_sum,one_div,sub_self]

theorem weightedDrawThermal_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : T → Level) (W : T → Path.Point D → ℝ)
    (hW : ∀ᵐ z ∂χ, MemLp (W z) ⊤ (Path.law D)) {A B : ℝ}
    (hV : Moving.Majorant χ (fun z => ∫ ω, W z ω * V D (p z) ω ∂Path.law D) A)
    (hJ : Moving.Majorant χ
      (fun z => ∫ ω, W z ω * Path.covarianceForm D (p z) (Path.x D (p z) ω) ω ∂Path.law D) B) :
    Moving.Majorant χ (fun z => ∫ ω, W z ω * drawThermal D (p z) ω ∂Path.law D) (A+2*B) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  refine (hV.add (hJ.scale (by norm_num : (0:ℝ) ≤ 2))).mono ?_
  filter_upwards [hW] with z hz
  let J := fun ω => Path.covarianceForm D (p z) (Path.x D (p z) ω) ω
  have hVint := (hz.fun_mul (V_memLp_top D hN hρ (p z))).integrable le_top
  have hJint : Integrable (fun ω => W z ω*J ω) (Path.law D) :=
    (hz.fun_mul (covarianceForm_mean_memLp_top D hN hρ (p z))).integrable le_top
  have e : (fun ω => W z ω*drawThermal D (p z) ω) =ᵐ[Path.law D]
      fun ω => W z ω*V D (p z) ω+2*(W z ω*J ω) := by
    filter_upwards [drawThermal_eq D hN hρ (p z)] with ω hw
    rw [hw]
    unfold J
    ring
  rw [integral_congr_ae e,integral_add hVint (hJint.const_mul 2),integral_const_mul]
  exact le_rfl

end
end SKSharp.Energy
