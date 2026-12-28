module
public import QuantitativePaper.VectorEnergyIntegration

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped InnerProductSpace ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

private theorem boundedJets_shifted_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : BoundedJets f) (c : ℝ) (m : ℕ) :
    BoundedJets (fun z : E => (f z-c)^m) := by
  have hb : BoundedJets (fun z : E => f z-c) := by
    simpa only [sub_eq_add_neg] using hf.add (boundedJets_const (-c))
  induction m with
  | zero => simpa only [pow_zero] using boundedJets_const (E := E) 1
  | succ m hm => simpa only [pow_succ] using hm.mul hb

private theorem gradient_shifted_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (c : ℝ) (m : ℕ) :
    gradient (fun y => (f y-c)^(m+1)) z = (((m:ℝ)+1)*(f z-c)^m) • gradient f z := by
  have hd := (hf.hasFDerivAt.sub_const c).pow (m+1)
  rw [gradient,hd.fderiv,map_smul,gradient]
  simp only [add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem finitePosteriorPowerVariance {n k : ℕ} (s : RSBScheme k)
    (β t a : ℝ) (hq : s.q 1 = 0) (ha : a ≤ s.m 1)
    (L G : Configuration n → VectorGaussianSpace n k → ℝ)
    (hL : ∀ ρ, BoundedJets (L ρ))
    (hG : ∀ ρ, Integrable (G ρ) (vectorSpinPosteriorLaw s β t a ρ))
    (hGauge : ∀ η ρ z, L ρ (vectorGaussianGauge η z) = L (spinGauge η ρ) z)
    (hEnergy : ∀ ρ z, inner ℝ (gradient (L ρ) z)
      (Ring.inverse (hessianOperator (vectorPosteriorPotential s β t a ρ) z) (gradient (L ρ) z))
      ≤ G ρ z)
    (c : ℝ) (m : ℕ) :
    let F := fun (ρ : Configuration n) z => L ρ z - c
    variance (fun p => (F p.2 p.1)^(m+1)) (vectorEuclideanJointLaw s β t a) ≤
      (∫ p, (((m:ℝ)+1)*(F p.2 p.1)^m)^2 * G p.2 p.1 ∂vectorEuclideanJointLaw s β t a) := by
  classical
  let F := fun (ρ : Configuration n) z => L ρ z-c
  let V := fun (ρ : Configuration n) z => (F ρ z)^(m+1)
  let A := fun (ρ : Configuration n) z => ((m:ℝ)+1)*(F ρ z)^m
  change variance (fun p => V p.2 p.1) (vectorEuclideanJointLaw s β t a) ≤
    ∫ p, (A p.2 p.1)^2*G p.2 p.1 ∂vectorEuclideanJointLaw s β t a
  have hV (ρ : Configuration n) : BoundedJets (V ρ) := boundedJets_shifted_pow (hL ρ) c (m+1)
  have hA (ρ : Configuration n) : BoundedJets (A ρ) :=
    (boundedJets_shifted_pow (hL ρ) c m).const_mul ((m:ℝ)+1)
  choose C hC hc using fun ρ => (hV ρ).2 0
  have hB (ρ : Configuration n) (z : VectorGaussianSpace n k) : |V ρ z| ≤ ∑ η, C η :=
    (show |V ρ z| ≤ C ρ from by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hc ρ z).trans
      (Finset.single_le_sum (fun η _ => hC η) (Finset.mem_univ ρ))
  have hVGauge (η ρ : Configuration n) (z : VectorGaussianSpace n k) :
      V ρ (vectorGaussianGauge η z) = V (spinGauge η ρ) z := by
    simp only [V, F, hGauge]
  have hI (ρ : Configuration n) : Integrable (fun z => (A ρ z)^2*G ρ z)
      (vectorSpinPosteriorLaw s β t a ρ) := by
    obtain ⟨B,hb,hb₀⟩ := (hA ρ).2 0
    refine (hG ρ).bdd_mul (c := B^2) ?_ ?_
    · exact ((hA ρ).1.continuous.pow 2).aestronglyMeasurable
    · refine .of_forall fun z => ?_
      have hh : ‖A ρ z‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using hb₀ z
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  let v := variance (fun p => V p.2 p.1) (vectorEuclideanJointLaw s β t a)
  have hproof (ρ : Configuration n) : v ≤ ∫ z, (A ρ z)^2*G ρ z ∂vectorSpinPosteriorLaw s β t a ρ := by
    unfold v
    rw [variance_vectorEuclideanJointLaw_invariant s β t a hq V
      (fun u => (hV u).1.continuous) _ hB hVGauge ρ]
    refine (vectorSpinPosterior_brascamp_lieb s β t a hq ha ρ _ (hV ρ)).trans ?_
    apply integral_mono
      (integrable_vectorSpinPosterior_inverse_energy s β t a hq ha ρ _ (hV ρ)) (hI ρ)
    intro z
    have hg : gradient (V ρ) z = A ρ z • gradient (L ρ) z :=
      gradient_shifted_pow ((hL ρ).1.differentiable (by simp) z) c m
    dsimp only
    rw [hg,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two]
    exact mul_le_mul_of_nonneg_left (hEnergy ρ z) (sq_nonneg _)
  rw [integral_vectorEuclideanJointLaw_spin s β t a hq _ hI]
  change v ≤ _
  calc
    v = ∑ρ : Configuration n, vectorSpinPosteriorMass s β t a ρ * v := by
      rw [← Finset.sum_mul,vectorSpinPosteriorMass_sum s β t a hq,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hproof ρ)
      (vectorSpinPosteriorMass_pos s β t a hq ρ).le

theorem finitePlantedPowerVariance {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (hq : s.q 1 = 0) (ha : a ≤ s.m 1)
    (κ : ℝ → ℝ) (c : ℝ) (m : ℕ) :
    let F := fun (ρ : Configuration n) z => vectorEuclideanWeightedOverlapScore s β t a κ ρ z - c
    let G := vectorWeightedHessianEnergy (n := n) s β t a κ
    variance (fun p => (F p.2 p.1)^(m+1)) (vectorEuclideanJointLaw s β t a) ≤
      (∫ p, (((m:ℝ)+1)*(F p.2 p.1)^m)^2 * G p.2 p.1 ∂vectorEuclideanJointLaw s β t a) := by
  refine finitePosteriorPowerVariance s β t a hq ha _ _
    (boundedJets_vectorEuclideanWeightedOverlapScore s β t a κ)
    (integrable_vectorWeightedHessianEnergy s β t a hq κ)
    (fun η ρ z => vectorEuclideanWeightedOverlapScore_gauge s η ρ β t a κ z) ?_ c m
  intro ρ z
  simpa only [vectorWeightedHessianEnergy,vectorSpinHessianEnergy,vectorEuclideanMagnetization] using
    vectorEuclideanWeightedOverlapScore_inverse_energy_le hn s β t a hβ ht ha κ ρ z

end
end SKSharp.Energy
