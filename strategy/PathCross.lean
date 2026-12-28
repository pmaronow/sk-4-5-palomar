module
public import PathX
public import QuantitativePaper.VectorConditionalReplicaMoments
public import QuantitativePaper.VectorMeasureLoewner

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def cross (D : Trial) (a : Level) (z : Branch D) :=
  ⟪residual D a z.1,unitSpin D z.2 - x D a z.1⟫_ℝ

def otherScore (D : Trial) (a : Level) (z : Branch D) :=
  2 * ⟪x D a z.1,unitSpin D z.2⟫_ℝ - ‖x D a z.1‖^2 - expectedSelfOverlap D a

lemma otherScore_spin (D : Trial) (a : Level) (ω : Point D) :
    otherScore D a (ω,ω.2) = Y D a ω := rfl

lemma X_eq_scores (D : Trial) (a : Level) (z : Branch D) :
    X D a z = (Y D a z.1 + otherScore D a z)/2 + cross D a z := by
  have ho : ⟪spin D z.1,unitSpin D z.2⟫_ℝ = overlap D.N z.1.2 z.2 :=
    spin_overlap D z.1.2 z.2
  unfold X Y Energy.scoreStar otherScore cross residual
  rw [inner_sub_left,inner_sub_right,inner_sub_right,ho,real_inner_comm (x D a z.1) (spin D z.1),
    real_inner_self_eq_norm_sq]
  ring

lemma cross_field (D : Trial) (a : Level) (ω : Point D) (σ : Configuration D.N) :
    cross D a (ω,σ) =
      ⟪spinVector ω.2 - spinMean D a ω.1,spinVector σ - spinMean D a ω.1⟫_ℝ / (D.N:ℝ) := by
  let c := (Real.sqrt (D.N:ℝ))⁻¹
  let m := spinMean D a ω.1
  change ⟪c • spinVector ω.2-c • m,c • spinVector σ-c • m⟫_ℝ = _
  rw [← smul_sub,← smul_sub,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq]
  have hc : c^2 = (D.N:ℝ)⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt (by positivity)]
  rw [hc,div_eq_inv_mul]

private lemma thermalCovariance {n : ℕ} (P : Measure (Configuration n))
    [IsProbabilityMeasure P] (m v : Field n) (C : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (∫ σ, Paper.spinSign (σ i) ∂P) = m i)
    (hc : ∀ i j, (∫ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j) ∂P) = C i j + m i * m j) :
    (∫ σ, ⟪v,spinVector σ-m⟫_ℝ^2 ∂P) = ∑ i, ∑ j, C i j * v i * v j := by
  let R := fun i (σ : Configuration n) => Paper.spinSign (σ i) - m i
  have h (σ) : ⟪v,spinVector σ-m⟫_ℝ^2 =
      ∑ i, ∑ j, R i σ * R j σ * (v i * v j) := by
    have he : ⟪v,spinVector σ-m⟫_ℝ = ∑ i, R i σ * v i := by
      simp [R,spinVector,PiLp.inner_apply,RCLike.inner_apply]
    rw [he,sq,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he (i j) : (∫ σ, R i σ * R j σ ∂P) = C i j := by
    have hx (σ) : R i σ * R j σ =
        Paper.spinSign (σ i)*Paper.spinSign (σ j) - Paper.spinSign (σ i)*m j -
          Paper.spinSign (σ j)*m i + m i*m j := by unfold R; ring
    simp_rw [hx]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,integral_mul_const,
      integral_mul_const,integral_const,probReal_univ,one_smul,hc,hm,hm]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const,he,mul_assoc]

theorem cross_le (D : Trial) (ht : 0 < D.ρ) (a : Level) :
    ∀ᵐ ω ∂law D, cdf D a * read D a (fun z => cross D a z ^ 2) ω ≤ innovation D a ω := by
  have hρ : oldTime D < 1 := by unfold oldTime; linarith
  have h := vectorMeasureHessian_physical_covariance_all_directions (n := D.N)
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' hρ a
  have h1 := ae_all_iff.2 (fun i : Fin D.N => vectorConditionalTerminalSpinKernel_first_moment
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' hρ a i)
  have h2 := ae_all_iff.2 (fun i : Fin D.N => ae_all_iff.2 (fun j : Fin D.N =>
    vectorConditionalTerminalSpinKernel_second_moment D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) a i j))
  have : IsMarkovKernel (terminalKernel D a) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  change ∀ᵐ ω ∂physicalLaw D, cdf D a * read D a (fun z => cross D a z ^ 2) ω ≤ innovation D a ω
  filter_upwards [h,h1,h2,draw_native D a] with ω hω hm hc hd
  let C := vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) a ω.1
  let v := spinVector ω.2-spinMean D a ω.1
  have hu := thermalCovariance (terminalKernel D a ω) (spinMean D a ω.1) v C hm hc
  unfold read
  simp_rw [cross_field,div_pow,hd,integral_div]
  rw [hu,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hω v).1 (sq_nonneg _)

end
end SKSharp.Path
