module
public import LowerMeanSquarePosterior
public import EnergyPosteriorLimit
public import QuantitativePaper.VectorFiniteTailGradient

@[expose] public section

open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace
namespace SKSharp.LowerMeanSquare
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def historyScore (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ)
    (p : FiniteHistory (VectorState n) (k+2) × Configuration n) : ℝ :=
  ∑ i, vectorPosteriorFeatureWeight s a i * κ (vectorProfileAtom s i) *
    stateMeanSquare s β t (vectorPosteriorFeatureTime i)
      (p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)))

def historyBudget (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ)
    (p : FiniteHistory (VectorState n) (k+2) × Configuration n) : ℝ :=
  4 * ∑ i, vectorPosteriorFeatureWeight s a i * (κ (vectorProfileAtom s i))^2 *
    stateMeanSquareEnergy s β t (vectorPosteriorFeatureTime i)
      (p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)))

theorem measurable_historyScore (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ) :
    Measurable (historyScore (n := n) s β t a κ) := by
  unfold historyScore
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  have hi := measurable_pi_apply (X := fun _ : Fin (k+3) => VectorState n)
    (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i))
  exact (continuous_stateMeanSquare (n:=n) s β t _).measurable.comp (hi.comp measurable_fst)

theorem measurable_historyBudget (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ) :
    Measurable (historyBudget (n := n) s β t a κ) := by
  unfold historyBudget
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
  have hi := measurable_pi_apply (X := fun _ : Fin (k+3) => VectorState n)
    (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i))
  exact (continuous_stateMeanSquareEnergy (n:=n) s β t _).measurable.comp (hi.comp measurable_fst)

theorem historyScore_euclidean (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ)
    (z : VectorGaussianSpace n k × Configuration n) :
    historyScore s β t a κ (vectorEuclideanJointMap s β t z) =
      weightedMeanSquare s β t a (fun x => κ (projIcc 0 1 zero_le_one x)) z.1 := by
  unfold historyScore weightedMeanSquare
  apply Finset.sum_congr rfl
  intro i _
  have h : (vectorEuclideanJointMap s β t z).1
      (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)) =
      vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) z.1 :=
    (vectorEuclideanStateLinear_apply s β t (vectorPosteriorFeatureTime i) z.1).symm
  rw [h,euclidean_eq_state]
  have hκ : vectorPosteriorFeatureKernel s (fun x => κ (projIcc 0 1 zero_le_one x)) i =
      κ (vectorProfileAtom s i) := by
    unfold vectorPosteriorFeatureKernel
    change κ (projIcc 0 1 zero_le_one (vectorProfileAtom s i : ℝ)) = _
    rw [projIcc_val]
  rw [hκ]

theorem historyBudget_euclidean (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ)
    (z : VectorGaussianSpace n k × Configuration n) :
    historyBudget s β t a κ (vectorEuclideanJointMap s β t z) =
      4 * weightedMeanSquareEnergy s β t a (fun x => κ (projIcc 0 1 zero_le_one x)) z.1 := by
  unfold historyBudget weightedMeanSquareEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : (vectorEuclideanJointMap s β t z).1
      (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)) =
      vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) z.1 :=
    (vectorEuclideanStateLinear_apply s β t (vectorPosteriorFeatureTime i) z.1).symm
  rw [h,euclideanEnergy_eq_state]
  have hκ : vectorPosteriorFeatureKernel s (fun x => κ (projIcc 0 1 zero_le_one x)) i =
      κ (vectorProfileAtom s i) := by
    unfold vectorPosteriorFeatureKernel
    change κ (projIcc 0 1 zero_le_one (vectorProfileAtom s i : ℝ)) = _
    rw [projIcc_val]
  rw [hκ]

private theorem featureTime_le (i : vectorPosteriorFeatureIndex k) :
    vectorPosteriorFeatureTime i ≤ k+2 := by
  cases i <;> dsimp [vectorPosteriorFeatureTime] <;> omega

private theorem featureTime_fin (i : vectorPosteriorFeatureIndex k) :
    (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)).val = vectorPosteriorFeatureTime i := by
  simp only [Fin.ofNat_eq_cast,Fin.val_natCast]
  exact Nat.mod_eq_of_lt (by have := featureTime_le i; omega)

def finiteGradient (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : Field n :=
  vectorFiniteTailGradient s β t q ω.1
    (vectorFiniteState s β t ht (q:ℝ).toNNReal ω)

def finiteHessian (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : Field n →L[ℝ] Field n :=
  vectorFiniteTailHessian s β t q ω.1
    (vectorFiniteState s β t ht (q:ℝ).toNNReal ω)

def finiteScore (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : ℝ :=
  ‖finiteGradient s β t ht q ω‖^2 / (n:ℝ)

def finiteBudget (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (ω : VectorDisorderBrownianSample n) : ℝ :=
  ⟪finiteGradient s β t ht q ω, finiteHessian s β t ht q ω (finiteGradient s β t ht q ω)⟫_ℝ /
    (n:ℝ)^2

theorem historyScore_finite (s : RSBScheme k) (β t a : ℝ) (ht : t ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ s.m 1) (hq : s.q 1 = 0) (κ : Paper.Overlap → ℝ)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    historyScore s β t a κ (vectorFiniteHistory s β t ht (k+2) p.1,p.2) =
      ∫ q, κ q * finiteScore s β t ht q p.1 ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a := by
  rw [← vectorProfileFreeMeasure_eq_actual_free s a ha0 ha hq,
    integral_vectorProfileFreeMeasure s a ha]
  unfold historyScore
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  congr 1
  change stateMeanSquare s β t (vectorPosteriorFeatureTime i)
    (vectorFiniteHistory s β t ht (k+2) p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i))) =
    finiteScore s β t ht ⟨s.q _,s.q_nonneg (featureTime_le i),s.q_le_one (featureTime_le i)⟩ p.1
  unfold stateMeanSquare vectorFiniteHistory historySample vectorFiniteJointState finiteScore finiteGradient
  simp only [featureTime_fin]
  rw [vectorFiniteTailGradient_at_node s β t _ (featureTime_le i)]

theorem historyBudget_finite (s : RSBScheme k) (β t a : ℝ) (ht : t ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ s.m 1) (hq : s.q 1 = 0) (κ : Paper.Overlap → ℝ)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    historyBudget s β t a κ (vectorFiniteHistory s β t ht (k+2) p.1,p.2) =
      4 * ∫ q, κ q^2 * finiteBudget s β t ht q p.1 ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a := by
  rw [← vectorProfileFreeMeasure_eq_actual_free s a ha0 ha hq,
    integral_vectorProfileFreeMeasure s a ha]
  unfold historyBudget
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  congr 1
  change stateMeanSquareEnergy s β t (vectorPosteriorFeatureTime i)
    (vectorFiniteHistory s β t ht (k+2) p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i))) =
    finiteBudget s β t ht ⟨s.q _,s.q_nonneg (featureTime_le i),s.q_le_one (featureTime_le i)⟩ p.1
  unfold stateMeanSquareEnergy vectorFiniteHistory historySample vectorFiniteJointState
    finiteBudget finiteGradient finiteHessian vectorFiniteTailHessian
  simp only [featureTime_fin]
  rw [vectorFiniteTailGradient_at_node s β t _ (featureTime_le i),
    vectorTailRecursion_at_node s β t _ (featureTime_le i)]
  rfl

theorem finiteMarkedMeanSquarePowerVariance (hn : 0 < n) (s : RSBScheme k)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (ha0 : 0 ≤ a) (ha : a ≤ s.m 1)
    (hq : s.q 1 = 0) (κ : Paper.Overlap → ℝ) (c : ℝ) (m : ℕ) :
    let P := vectorFiniteSpinPathLaw s β t a ht.le
    let F := fun p : VectorDisorderBrownianSample n × Configuration n =>
      (∫ q, κ q * finiteScore s β t ht.le q p.1 ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a) - c
    let G := fun p : VectorDisorderBrownianSample n × Configuration n =>
      4 * ∫ q, κ q^2 * finiteBudget s β t ht.le q p.1 ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a
    variance (fun p => (F p)^(m+1)) P ≤
      ∫ p, (((m:ℝ)+1)*(F p)^m)^2 * G p ∂P := by
  let F := fun p => historyScore (n := n) s β t a κ p - c
  let G := historyBudget (n := n) s β t a κ
  have h := Energy.finiteMarkedPowerVariance_transport s β t a hβ ht F G
    ((measurable_historyScore s β t a κ).sub_const c) (measurable_historyBudget s β t a κ) m (by
      dsimp only [F,G]
      simp only [historyScore_euclidean,historyBudget_euclidean]
      exact finiteMeanSquarePowerVariance hn s β t a hβ ht hq ha
        (fun x => κ (projIcc 0 1 zero_le_one x)) c m)
  dsimp only [F,G] at h
  simp only [historyScore_finite s β t a ht.le ha0 ha hq,historyBudget_finite s β t a ht.le ha0 ha hq] at h
  exact h

end
end SKSharp.LowerMeanSquare
