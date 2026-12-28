module
public import EnergyPosterior
public import QuantitativePaper.VectorFiniteScoreBudget
public import QuantitativePaper.VectorMarkedTiltConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

theorem markedPowerVariance_limit (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (Fj Gj : ℕ → VectorDisorderBrownianSample n × Configuration n → ℝ)
    (F G : VectorDisorderBrownianSample n × Configuration n → ℝ)
    {CF CG : ℝ} (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hFj : ∀ j, Measurable (Fj j)) (hGj : ∀ j, Measurable (Gj j))
    (hF : Measurable F) (hG : Measurable G)
    (hBFj : ∀ j p, ‖Fj j p‖ ≤ CF) (hBGj : ∀ j p, ‖Gj j p‖ ≤ CG)
    (hBF : ∀ p, ‖F p‖ ≤ CF) (hBG : ∀ p, ‖G p‖ ≤ CG)
    (hFlim : ∀ sample σ, Tendsto (fun j => Fj j (sample,σ)) atTop (𝓝 (F (sample,σ))))
    (hGlim : ∀ sample σ, Tendsto (fun j => Gj j (sample,σ)) atTop (𝓝 (G (sample,σ))))
    (m : ℕ) (hle : ∀ j,
      let P := vectorFiniteSpinPathLaw (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t a ht
      variance (fun p => (Fj j p)^(m+1)) P ≤
        ∫ p, (((m:ℝ)+1)*(Fj j p)^m)^2 * Gj j p ∂P) :
    let P := vectorMeasureSpinPathLaw μ β t a ht
    variance (fun p => (F p)^(m+1)) P ≤
      ∫ p, (((m:ℝ)+1)*(F p)^m)^2 * G p ∂P := by
  let L := fun (f : VectorDisorderBrownianSample n × Configuration n → ℝ) p => (f p)^(m+1)
  let R := fun (f g : VectorDisorderBrownianSample n × Configuration n → ℝ) p =>
    (((m:ℝ)+1)*(f p)^m)^2 * g p
  have hL {f : VectorDisorderBrownianSample n × Configuration n → ℝ}
      (hf : Measurable f) : Measurable (L f) := hf.pow_const _
  have hR {f g : VectorDisorderBrownianSample n × Configuration n → ℝ}
      (hf : Measurable f) (hg : Measurable g) : Measurable (R f g) :=
    ((measurable_const.mul (hf.pow_const m)).pow_const 2).mul hg
  have hLb {f : VectorDisorderBrownianSample n × Configuration n → ℝ}
      (hf : ∀ p, ‖f p‖ ≤ CF) (p : VectorDisorderBrownianSample n × Configuration n) :
      ‖L f p‖ ≤ CF^(m+1) := by
    unfold L
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf p) _
  have hRb {f g : VectorDisorderBrownianSample n × Configuration n → ℝ}
      (hf : ∀ p, ‖f p‖ ≤ CF) (hg : ∀ p, ‖g p‖ ≤ CG)
      (p : VectorDisorderBrownianSample n × Configuration n) :
      ‖R f g p‖ ≤ ((((m:ℝ)+1)*CF^m)^2)*CG := by
    simp only [R,norm_mul,norm_pow,Real.norm_of_nonneg (show 0 ≤ (m:ℝ)+1 by positivity)]
    apply mul_le_mul _ (hg p) (norm_nonneg _) (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf p) m) (by positivity)
  have hv := tendsto_variance_vectorDyadicSpinPathLaw_bounded μ β t a ht
    (fun j => L (Fj j)) (L F) (CF^(m+1)) (by positivity)
    (fun j => hL (hFj j)) (hL hF) (fun j => hLb (hBFj j)) (hLb hBF)
    (fun sample σ => (hFlim sample σ).pow _)
  have hi := tendsto_integral_vectorDyadicSpinPathLaw_bounded μ β t a ht
    (fun j => R (Fj j) (Gj j)) (R F G) ((((m:ℝ)+1)*CF^m)^2*CG) (by positivity)
    (fun j => hR (hFj j) (hGj j)) (hR hF hG) (fun j => hRb (hBFj j) (hBGj j)) (hRb hBF hBG)
    (fun sample σ => ((tendsto_const_nhds.mul ((hFlim sample σ).pow m)).pow 2).mul
      (hGlim sample σ))
  exact le_of_tendsto_of_tendsto hv hi (.of_forall hle)

theorem finiteMarkedPowerVariance_transport (s : RSBScheme k) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1)
    (F G : FiniteHistory (VectorState n) (k+2) × Configuration n → ℝ)
    (hF : Measurable F) (hG : Measurable G) (m : ℕ)
    (h : variance (fun p => (F (vectorEuclideanJointMap s β t p))^(m+1))
        (vectorEuclideanJointLaw s β t a) ≤
      ∫ p, (((m:ℝ)+1)*(F (vectorEuclideanJointMap s β t p))^m)^2 *
        G (vectorEuclideanJointMap s β t p) ∂vectorEuclideanJointLaw s β t a) :
    variance (fun p => (F (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2))^(m+1))
        (vectorFiniteSpinPathLaw s β t a ht.le) ≤
      ∫ p, (((m:ℝ)+1)*(F (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2))^m)^2 *
        G (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2) ∂vectorFiniteSpinPathLaw s β t a ht.le := by
  let U := fun p => (F p)^(m+1)
  let V := fun p => (((m:ℝ)+1)*(F p)^m)^2 * G p
  have hU : Measurable U := hF.pow_const _
  have hV : Measurable V := ((measurable_const.mul (hF.pow_const m)).pow_const 2).mul hG
  have hl := (variance_vectorFiniteSpinPathLaw_history s β t a hβ ht U hU).trans
    (variance_vectorEuclideanJointLaw_history s β t a U hU).symm
  have hr := (integral_vectorFiniteSpinPathLaw_history s β t a hβ ht V hV).trans
    (integral_vectorEuclideanJointLaw_history s β t a V hV).symm
  change variance (fun p => U (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2))
    (vectorFiniteSpinPathLaw s β t a ht.le) ≤
      ∫ p, V (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2) ∂vectorFiniteSpinPathLaw s β t a ht.le
  rw [hl,hr]
  exact h

end
end SKSharp.Energy
