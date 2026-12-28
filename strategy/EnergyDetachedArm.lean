module
public import EnergyDetachedVariance
public import EnergyPairArmPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]

def detachedExterior (D : Trial) (t : Level) (K : Kernel (Sample D) Λ)
    (e : Λ → Configuration D.N) (H : Λ → ℝ) (ω : Path.Point D) : Field D.N :=
  ∫ z, H z • (Path.unitSpin D (e z) - Path.x D t ω) ∂K ω

theorem detachedExterior_centered (D : Trial) (hρ : 0 < D.ρ) (t : Level)
    (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (H : Λ → ℝ)
    (hK : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω) :
    ∀ᵐ ω ∂Path.law D, (∫ z, (H z-(∫ y, H y ∂K ω)) • Path.unitSpin D (e z) ∂K ω) =
      detachedExterior D t K e H ω := by
  filter_upwards [hK,drawUnitSpin_eq_x D hρ t] with ω hω hx
  have hMean : (∫ z, Path.unitSpin D (e z) ∂K ω) = Path.x D t ω := by
    rw [← integral_map (measurable_of_finite e).aemeasurable
      (measurable_of_finite (Path.unitSpin D)).aestronglyMeasurable, hω]
    exact hx
  simp_rw [sub_smul]
  unfold detachedExterior
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_smul, hMean]
  have h : (fun z => H z • (Path.unitSpin D (e z) - Path.x D t ω)) =
      (fun z => H z • Path.unitSpin D (e z) - H z • Path.x D t ω) := funext fun z => smul_sub _ _ _
  rw [h,integral_sub Integrable.of_finite Integrable.of_finite,integral_smul_const]

theorem detachedExterior_sq_norm_le (D : Trial) (hρ : 0 < D.ρ) (t : Level)
    (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (H : Λ → ℝ)
    (hK : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω) :
    ∀ᵐ ω ∂Path.law D, ‖detachedExterior D t K e H ω‖^2 ≤ ‖covarianceOperator D t ω‖ *
      ∫ z, (H z)^2 ∂K ω := by
  filter_upwards [hK,drawUnitSpin_projected_second D hρ t] with ω hω hVar
  let B := detachedExterior D t K e H ω
  let v := sweepUnit D B
  let f := fun z => ⟪v,Path.unitSpin D (e z)-Path.x D t ω⟫_ℝ
  have hv : ‖v‖ ≤ 1 := Path.unitNorm D B
  have hInner : ⟪v,B⟫_ℝ = ‖B‖ := by
    by_cases h : B = 0
    · simp [h]
    · change ⟪sweepUnit D B,B⟫_ℝ = ‖B‖
      rw [sweepUnit, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]
  have hLin := (innerSL ℝ v).integral_comp_comm (μ := K ω)
    (φ := fun z => H z • (Path.unitSpin D (e z)-Path.x D t ω)) Integrable.of_finite
  change (∫ z, ⟪v,H z • (Path.unitSpin D (e z)-Path.x D t ω)⟫_ℝ ∂K ω) = ⟪v,B⟫_ℝ at hLin
  simp only [real_inner_smul_right, hInner] at hLin
  change (∫ z, H z*f z ∂K ω) = ‖B‖ at hLin
  have hSquare : (∫ z, (f z)^2 ∂K ω) = ⟪v,covarianceOperator D t ω v⟫_ℝ := by
    have h := integral_map (μ := K ω) (measurable_of_finite e).aemeasurable
      (measurable_of_finite (fun σ => ⟪v,Path.unitSpin D σ-Path.x D t ω⟫_ℝ^2)).aestronglyMeasurable
    rw [hω] at h
    exact h.symm.trans (hVar v)
  have hOp : (∫ z, (f z)^2 ∂K ω) ≤ ‖covarianceOperator D t ω‖ := by
    rw [hSquare]
    exact (inner_op_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv) (norm_nonneg _)).trans_eq (mul_one _))
  have h := integral_abs_le_sqrt_mul (μ := K ω) (f := fun z => H z*f z)
    (A := fun z => (H z)^2) (B := fun z => (f z)^2) Integrable.of_finite Integrable.of_finite
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _) (.of_forall fun z => by
      simp only [Real.sqrt_sq_eq_abs, abs_mul, le_refl])
  have hB : ‖B‖ ≤ Real.sqrt (∫ z, (H z)^2 ∂K ω)*Real.sqrt (∫ z, (f z)^2 ∂K ω) := by
    calc
      ‖B‖ = |∫ z, H z*f z ∂K ω| := by rw [hLin, abs_of_nonneg (norm_nonneg B)]
      _ ≤ _ := abs_integral_le_integral_abs.trans h
  change ‖B‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right hOp (integral_nonneg fun _ => sq_nonneg _)

theorem detachedArm_contraction (D : Trial) (hρ : 0 < D.ρ) (t p : Level)
    (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (H : Λ → ℝ)
    (hK : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω)
    (A : Path.Point D → RealMatrix D.N) (W : Path.Point D → ℝ)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω-A ω).PosSemidef) :
    ∀ᵐ ω ∂Path.law D,
      |W ω * ⟪Path.x D p ω,matrixOp (A ω) (detachedExterior D t K e H ω)⟫_ℝ| ≤
      Real.sqrt (Path.covarianceForm D p (Path.x D p ω) ω) *
      Real.sqrt (((V D t ω+V D p ω)/2)*W ω^2 * ∫ z, (H z)^2 ∂K ω) := by
  filter_upwards [hA,detachedExterior_sq_norm_le D hρ t K e H hK] with ω ha hb
  let b := detachedExterior D t K e H ω
  let J := Path.covarianceForm D p (Path.x D p ω) ω
  let S := ∫ z, (H z)^2 ∂K ω
  let P := (V D t ω+V D p ω)/2
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hc : ⟪b,covarianceOperator D p ω b⟫_ℝ ≤ P*S := by
    calc
      _ ≤ ‖covarianceOperator D p ω‖*‖b‖^2 := inner_op_le_norm _ _
      _ ≤ ‖covarianceOperator D p ω‖*(‖covarianceOperator D t ω‖*S) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (‖covarianceOperator D t ω‖*‖covarianceOperator D p ω‖)*S := by ring
      _ ≤ P*S := mul_le_mul_of_nonneg_right (covarianceOperator_norm_mul_le D t p ω) hS
  have h₀ := matrixInner_abs_le_of_order ha.1 ha.2 (Path.x D p ω) b
  have h₁ : ⟪Path.x D p ω,matrixOp (covarianceMatrix D p ω) (Path.x D p ω)⟫_ℝ = J :=
    (covarianceForm_eq_inner D p (Path.x D p ω) ω).symm
  rw [h₁] at h₀
  calc
    _ = |W ω| * |⟪Path.x D p ω,matrixOp (A ω) b⟫_ℝ| := abs_mul _ _
    _ ≤ |W ω| * (Real.sqrt J*Real.sqrt (P*S)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact h₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _))
    _ = Real.sqrt J*Real.sqrt (P*W ω^2*S) := by
      rw [show P*W ω^2*S = (W ω)^2*(P*S) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      ring

theorem detachedArm_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t r p : T → Level)
    (K : T → Kernel (Sample D) Λ) (hMk : ∀ z, IsMarkovKernel (K z))
    (e : T → Λ → Configuration D.N) (H : T → Λ → ℝ) (w : ℝ) (j : ℕ)
    (hK : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (K z ω).map (e z) = Path.draw D (t z) ω)
    (hSq : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (∫ u, (H z u)^2 ∂K z ω) =
      (Path.law D)[Path.sidePair D (r z) w (2*j)|Path.past D (t z)] ω)
    (A : T → Path.Point D → RealMatrix D.N) (W : T → Path.Point D → ℝ)
    (hA : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (A z ω).PosSemidef ∧ (covarianceMatrix D (p z) ω-A z ω).PosSemidef)
    (hW : ∀ᵐ z ∂χ, MemLp (W z) ⊤ (Path.law D)) {J V₀ : ℝ}
    (hJ : Moving.Majorant χ (fun z => SKUpper.longitudinal D (p z)) J)
    (hV : Moving.Majorant χ (fun z => ∫ ω, pairArmTrace D (t z) (r z) (p z) w j (W z) ω ∂Path.law D) V₀) :
    Moving.Majorant χ (fun z => |∫ ω, W z ω*⟪Path.x D (p z) ω,
      matrixOp (A z ω) (detachedExterior D (t z) (K z) (e z) (H z) ω)⟫_ℝ ∂Path.law D|)
      (Real.sqrt J*Real.sqrt V₀) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  refine (sqrtProduct_majorant hJ hV).mono ?_
  filter_upwards [hK,hSq,hA,hW] with z hk hsq ha hw
  let _ := hMk z
  obtain ⟨hInt,hJ₀,hEq⟩ := covarianceForm_longitudinal D hN hρ (p z)
  have hPair := pairArmTrace_bounded D hN hρ (t z) (r z) (p z) w j (W z) hw
  have hCon := detachedArm_contraction D hρ (t z) (p z) (K z) (e z) (H z) hk (A z) (W z) ha
  have hBound : ∀ᵐ ω ∂Path.law D, |W z ω * ⟪Path.x D (p z) ω,
      matrixOp (A z ω) (detachedExterior D (t z) (K z) (e z) (H z) ω)⟫_ℝ| ≤
      Real.sqrt (Path.covarianceForm D (p z) (Path.x D (p z) ω) ω) *
        Real.sqrt (pairArmTrace D (t z) (r z) (p z) w j (W z) ω) := by
    filter_upwards [hCon,hsq] with ω hω he
    unfold pairArmTrace
    rwa [he] at hω
  have hB := integral_abs_le_sqrt_mul hInt (hPair.integrable le_top) hJ₀
    (pairArmTrace_nonneg D (t z) (r z) (p z) w j (W z)) hBound
  rw [hEq] at hB
  exact abs_integral_le_integral_abs.trans hB

end
end SKSharp.Energy
