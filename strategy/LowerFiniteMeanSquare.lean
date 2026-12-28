module
public import QuantitativePaper.VectorWeightedShift
public import QuantitativePaper.VectorMagnetizationGauge

@[expose] public section

open Set QuantitativePaper QuantitativeFollowup SpinGlass SpinGlass.Targets FourPapersCommon
open scoped ContDiff Classical InnerProductSpace

namespace SKSharp.LowerMeanSquare
noncomputable section

variable {n k : ℕ}

def meanSquare (s : RSBScheme k) (β t : ℝ) (i : ℕ) (z : VectorGaussianSpace n k) : ℝ :=
  ‖vectorEuclideanMagnetization s β t i z‖^2/(n:ℝ)

def weightedMeanSquare (s : RSBScheme k) (β t a : ℝ) (κ : ℝ → ℝ)
    (z : VectorGaussianSpace n k) : ℝ :=
  ∑ i, vectorPosteriorFeatureWeight s a i * vectorPosteriorFeatureKernel s κ i *
    meanSquare s β t (vectorPosteriorFeatureTime i) z

def meanSquareShift (s : RSBScheme k) (β t : ℝ) (i : Fin (k+3))
    (z : VectorGaussianSpace n k) : VectorGaussianSpace n k :=
  vectorEuclideanFieldRightInverse s β t i ((2:ℝ) • vectorEuclideanMagnetization s β t i z)

def meanSquareEnergy (s : RSBScheme k) (β t : ℝ) (i : ℕ)
    (z : VectorGaussianSpace n k) : ℝ :=
  inner ℝ (vectorEuclideanMagnetization s β t i z)
    (vectorFieldHessian s β t (vectorEuclideanStateLinear s β t i z).1 (k+2-i)
      (vectorEuclideanStateLinear s β t i z).2 (vectorEuclideanMagnetization s β t i z))/(n:ℝ)^2

def weightedMeanSquareEnergy (s : RSBScheme k) (β t a : ℝ) (κ : ℝ → ℝ)
    (z : VectorGaussianSpace n k) : ℝ :=
  ∑ i, vectorPosteriorFeatureWeight s a i * (vectorPosteriorFeatureKernel s κ i)^2 *
    meanSquareEnergy s β t (vectorPosteriorFeatureTime i) z

theorem boundedJets_meanSquare (s : RSBScheme k) (β t : ℝ) (i : ℕ) :
    BoundedJets (meanSquare (n := n) s β t i) := by
  let v (l : Fin n) (z : VectorGaussianSpace n k) := vectorEuclideanMagnetization s β t i z l
  have hv (l : Fin n) : BoundedJets (v l) :=
    boundedJets_vectorEuclideanMagnetization_component s β t i l
  have hsum := boundedJets_finite_sum Finset.univ
    (fun l z => v l z*v l z) (fun l _ => (hv l).mul (hv l))
  have he : meanSquare (n := n) s β t i = fun z => (n:ℝ)⁻¹ * ∑ l, v l z*v l z := by
    funext z
    unfold meanSquare
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [div_eq_mul_inv,mul_comm]
    simp only [v,pow_two]
  rw [he]
  exact hsum.const_mul _

theorem boundedJets_weightedMeanSquare (s : RSBScheme k) (β t a : ℝ) (κ : ℝ → ℝ) :
    BoundedJets (weightedMeanSquare (n := n) s β t a κ) := by
  unfold weightedMeanSquare
  exact boundedJets_finite_sum Finset.univ _ fun i _ =>
    (boundedJets_meanSquare s β t (vectorPosteriorFeatureTime i)).const_mul _

theorem weightedMeanSquare_gauge (s : RSBScheme k) (β t a : ℝ) (κ : ℝ → ℝ)
    (η : Configuration n) (z : VectorGaussianSpace n k) :
    weightedMeanSquare s β t a κ (vectorGaussianGauge η z) = weightedMeanSquare s β t a κ z := by
  unfold weightedMeanSquare meanSquare
  have hn (x : Field n) : ‖fieldGauge η x‖ = ‖x‖ :=
    (coordinateSignEquiv _ (abs_spinSign η)).norm_map x
  simp only [vectorEuclideanMagnetization_gauge,hn]

theorem meanSquareEnergy_nonneg (s : RSBScheme k) (β t : ℝ) (i : ℕ)
    (z : VectorGaussianSpace n k) : 0 ≤ meanSquareEnergy s β t i z :=
  div_nonneg (vectorFieldHessian_quadratic_nonneg _ _ _ _ _ _ _) (sq_nonneg _)

private theorem meanSquare_hessian_shift (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (i : Fin (k+3)) (z : VectorGaussianSpace n k) :
    hessianOperator (vectorEuclideanHistoryPotential s β t i) z (meanSquareShift s β t i z) =
      (n:ℝ) • gradient (meanSquare s β t i) z := by
  by_cases hi : 0 < s.q i
  · let m := vectorEuclideanMagnetization (n := n) s β t i
    let L := vectorEuclideanFieldRightInverse (n := n) s β t i
    have ha : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hg := normalizedMeanScore_hessian_shift _ m L
      ((contDiff_vectorEuclideanHistoryPotential s β t i).of_le (by simp))
      ((contDiff_vectorEuclideanMagnetization s β t i).of_le (by simp))
      (vectorEuclideanHistoryPotential_rightInverse_deriv s β t hβ ht i hi)
      0 (n:ℝ) ha z
    have heq : normalizedMeanScore m (0:Field n) (n:ℝ) =
        fun y => -(1/2:ℝ)*meanSquare s β t i y := by
      funext y
      simp only [normalizedMeanScore,inner_zero_right,zero_sub,meanSquare,m]
      ring
    rw [heq,gradient_const_mul _ ((boundedJets_meanSquare s β t i).1.differentiable (by simp)),
      zero_sub] at hg
    change hessianOperator (vectorEuclideanHistoryPotential s β t i) z (L ((2:ℝ) • m z)) = _
    rw [show L ((2:ℝ) • m z) = (-2:ℝ) • L (-m z) by simp, map_smul,hg]
    simp only [smul_smul]
    congr 1
    ring
  · have hi' : s.q i = 0 := le_antisymm (le_of_not_gt hi) (s.q_nonneg (by omega))
    have hzero (y : VectorGaussianSpace n k) :
        vectorEuclideanMagnetization s β t i y = 0 :=
      vectorEuclideanMagnetization_zero_overlap s β t ht.le i hi' y
    have hconst : meanSquare (n := n) s β t i = fun _ => 0 := by
      funext y
      simp [meanSquare,hzero]
    simp [meanSquareShift,hzero,hconst,gradient_fun_const]

private theorem meanSquareShift_energy_le (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (i : Fin (k+3)) (z : VectorGaussianSpace n k) :
    inner ℝ (meanSquareShift s β t i z)
      (hessianOperator (vectorEuclideanHistoryPotential s β t i) z
        (meanSquareShift s β t i z)) ≤
      4*(n:ℝ)^2 * meanSquareEnergy s β t i z := by
  by_cases hi : 0 < s.q i
  · let L := vectorEuclideanStateLinear (n := n) s β t i
    let m := vectorEuclideanMagnetization s β t i z
    let w := (2:ℝ) • m
    let v := meanSquareShift s β t i z
    have hv : L v = (0,w) := vectorEuclideanStateLinear_rightInverse s β t hβ ht i hi w
    have he : (fun r : ℝ => vectorEuclideanHistoryPotential s β t i (z+r • v)) =
        fun r => vectorRecursion s β t (L z).1 (k+2-i) ((L z).2+r • w) := by
      funext r
      rw [vectorEuclideanHistoryPotential_eq_comp,Function.comp_apply]
      change vectorRecursion s β t (L (z+r • v)).1 (k+2-i) (L (z+r • v)).2 = _
      rw [map_add,map_smul,hv]
      simp [Prod.smul_mk]
    have hQ : inner ℝ v (hessianOperator (vectorEuclideanHistoryPotential s β t i) z v) =
        inner ℝ w (vectorFieldHessian s β t (L z).1 (k+2-i) (L z).2 w) := by
      conv_lhs => rw [real_inner_comm]
      conv_rhs => rw [real_inner_comm]
      rw [inner_hessianOperator,vectorFieldHessian,inner_hessianOperator]
      change directionalHessian (vectorEuclideanHistoryPotential s β t i) z v =
        directionalHessian (vectorRecursion s β t (L z).1 (k+2-i)) (L z).2 w
      rw [directionalHessian_eq_secondDeriv_line _
        ((contDiff_vectorEuclideanHistoryPotential s β t i).of_le (by simp)),he,
        ←directionalHessian_eq_secondDeriv_line _
          ((contDiff_vectorRecursion_field s β t (L z).1 (k+2-i)).of_le (by simp))]
    change inner ℝ v (hessianOperator (vectorEuclideanHistoryPotential s β t i) z v) ≤ _
    rw [hQ]
    unfold w meanSquareEnergy
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    dsimp only [L,m]
    apply le_of_eq
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
    ring
  · have hi' : s.q i = 0 := le_antisymm (le_of_not_gt hi) (s.q_nonneg (by omega))
    have hm : vectorEuclideanMagnetization s β t i z = 0 :=
      vectorEuclideanMagnetization_zero_overlap s β t ht.le i hi' z
    simp [meanSquareEnergy,meanSquareShift,hm]

theorem weightedMeanSquare_inverse_energy_le (hn : 0 < n) (s : RSBScheme k)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (ha : a ≤ s.m 1)
    (κ : ℝ → ℝ) (σ : Configuration n) (z : VectorGaussianSpace n k) :
    inner ℝ (gradient (weightedMeanSquare s β t a κ) z)
      (Ring.inverse (hessianOperator (vectorPosteriorPotential s β t a σ) z)
        (gradient (weightedMeanSquare s β t a κ) z)) ≤
      4*weightedMeanSquareEnergy s β t a κ z := by
  let S (i : vectorPosteriorFeatureIndex k) :=
    meanSquareShift s β t (vectorPosteriorFeatureFinTime i) z
  have hgrad :
      posteriorFeatureShift (vectorPosteriorFeatureHessian s β t z)
        (vectorPosteriorFeatureWeight s a) (vectorPosteriorFeatureKernel s κ) S =
        (n:ℝ) • gradient (weightedMeanSquare s β t a κ) z := by
    unfold weightedMeanSquare
    rw [gradient_finite_sum]
    · simp_rw [gradient_const_mul _
        ((boundedJets_meanSquare s β t _).1.differentiable (by simp))]
      unfold posteriorFeatureShift vectorPosteriorFeatureHessian S
      simp_rw [show ∀ i : vectorPosteriorFeatureIndex k,
        hessianOperator (vectorEuclideanHistoryPotential s β t (vectorPosteriorFeatureTime i)) z
          (meanSquareShift s β t (vectorPosteriorFeatureFinTime i) z) = _ from fun i =>
            meanSquare_hessian_shift hn s β t hβ ht (vectorPosteriorFeatureFinTime i) z,
        smul_comm _ (n:ℝ)]
      rw [Finset.smul_sum]
      rfl
    · intro i _
      exact (contDiff_const.mul (boundedJets_meanSquare s β t _).1).differentiable (by simp)
  have hN : 0 < (n:ℝ)^2 := by positivity
  have hu := vectorPosteriorFeature_inverse_energy_le s β t a ha σ z
    (vectorPosteriorFeatureKernel s κ) S
  rw [hgrad] at hu
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at hu
  apply le_of_mul_le_mul_right _ hN
  calc
    _ ≤ ∑ i,vectorPosteriorFeatureWeight s a i*(vectorPosteriorFeatureKernel s κ i)^2*
        inner ℝ (S i) (vectorPosteriorFeatureHessian s β t z i (S i)) := by
      convert hu using 1; ring
    _ ≤ ∑ i,vectorPosteriorFeatureWeight s a i*(vectorPosteriorFeatureKernel s κ i)^2*
        (4*(n:ℝ)^2 * meanSquareEnergy s β t (vectorPosteriorFeatureTime i) z) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (meanSquareShift_energy_le hn s β t hβ ht (vectorPosteriorFeatureFinTime i) z)
        (mul_nonneg (vectorPosteriorFeatureWeight_nonneg s a ha i) (sq_nonneg _))
    _ = ∑ i, (4*(n:ℝ)^2)*(vectorPosteriorFeatureWeight s a i*
        (vectorPosteriorFeatureKernel s κ i)^2*meanSquareEnergy s β t (vectorPosteriorFeatureTime i) z) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.mul_sum]; unfold weightedMeanSquareEnergy; ring

end
end SKSharp.LowerMeanSquare
