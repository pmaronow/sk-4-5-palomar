module
public import EnergyMixedRead

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem drawUnitSpin_centered_second (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    ∀ᵐ ω ∂Path.law D, ∀ i j : Fin D.N,
      ∫ σ, (Path.unitSpin D σ - Path.x D q ω) i * (Path.unitSpin D σ - Path.x D q ω) j
        ∂Path.draw D q ω = covarianceMatrix D q ω i j := by
  filter_upwards [drawSpin_first D hρ q] with ω hM i j
  let m := spinMean D q ω.1
  let S := fun (i : Fin D.N) (σ : Configuration D.N) => Paper.spinSign (σ i)
  let Q := Path.draw D q ω
  let c := (Real.sqrt (D.N:ℝ))⁻¹
  have he (σ : Configuration D.N) :
      (Path.unitSpin D σ - Path.x D q ω) i * (Path.unitSpin D σ - Path.x D q ω) j =
        c^2*(S i σ*S j σ - (m i*S j σ + m j*S i σ) + m i*m j) := by
    change (c*S i σ-c*m i)*(c*S j σ-c*m j) = _
    ring
  simp_rw [he,integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite]
  change c^2*((∫ σ, S i σ*S j σ ∂Q) -
    (∫ σ, m i*S j σ + m j*S i σ ∂Q) + ∫ _, m i*m j ∂Q) = _
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul, integral_const]
  change c^2*((∫ σ, S i σ*S j σ ∂Q) -
    (m i*(∫ σ, S j σ ∂Q)+m j*(∫ σ, S i σ ∂Q)) + Q.real Set.univ*(m i*m j)) = _
  change (∀ k, (∫ σ, S k σ ∂Q) = m k) at hM
  rw [drawSpin_second D q ω, hM i, hM j, probReal_univ, one_mul]
  have hc : c^2 = (D.N:ℝ)⁻¹ := by
    unfold c
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hc]
  simp only [covarianceMatrix, Matrix.smul_apply, smul_eq_mul, m]
  ring

theorem drawUnitSpin_projected_second (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    ∀ᵐ ω ∂Path.law D, ∀ v : Field D.N,
      ∫ σ, ⟪v,Path.unitSpin D σ - Path.x D q ω⟫_ℝ^2 ∂Path.draw D q ω =
        ⟪v,covarianceOperator D q ω v⟫_ℝ := by
  filter_upwards [drawUnitSpin_centered_second D hρ q] with ω hw v
  let R := fun σ => Path.unitSpin D σ - Path.x D q ω
  have he (σ) : ⟪v,R σ⟫_ℝ^2 =
      ∑ i : Fin D.N, ∑ j : Fin D.N, v i*v j*(R σ i*R σ j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∫ σ, ⟪v,R σ⟫_ℝ^2 ∂Path.draw D q ω) = _
  rw [show (∫ σ, ⟪v,R σ⟫_ℝ^2 ∂Path.draw D q ω) =
    ∫ σ, ∑ i : Fin D.N, ∑ j : Fin D.N, v i*v j*(R σ i*R σ j) ∂Path.draw D q ω from
      integral_congr_ae (.of_forall he)]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [covarianceOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  change v i*v j*(∫ σ, (Path.unitSpin D σ-Path.x D q ω) i*(Path.unitSpin D σ-Path.x D q ω) j ∂Path.draw D q ω) = _
  rw [hw i j]
  ring

end
end SKSharp.Energy
