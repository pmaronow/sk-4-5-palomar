module
public import SX.Errors.Statements.Products

namespace SKSharp.Errors.Proofs

open MeasureTheory

private lemma errProduct_integral_bound {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (K : ℝ) (p j : ℕ) (u : Fin j → X → ℝ)
    (hu : ∀ i, Integrable (fun x => |u i x| ^ (2*(j+1))) μ ∧
      (∫ x, |u i x| ^ (2*(j+1)) ∂μ) ≤ (K * ((2*(j+1) : ℕ) : ℝ) ^ p) ^ (2*(j+1))) :
    Integrable (fun x => SKSharp.errProductEnvelope j (fun i => u i x)) μ ∧
      (∫ x, SKSharp.errProductEnvelope j (fun i => u i x) ∂μ) ≤
        SKSharp.errProductAllowance K p j := by
  have hint : ∀ i, Integrable (fun x => |u i x| ^ (2*(j+1))) μ := fun i => (hu i).1
  have hsum : Integrable (fun x => ∑ i, |u i x| ^ (2*(j+1))) μ :=
    integrable_finsetSum _ (fun i _ => hint i)
  have hbody : Integrable (fun x => (1:ℝ) + ∑ i, |u i x| ^ (2*(j+1))) μ :=
    (integrable_const (1:ℝ)).add hsum
  have hD : Integrable (fun x => ((j:ℝ)+1)^2 * 2^(2*(j+1)) *
      (1 + ∑ i, |u i x| ^ (2*(j+1)))) μ :=
    hbody.const_mul _

  have hbodyInt : (∫ x, (1:ℝ) + ∑ i, |u i x| ^ (2*(j+1)) ∂μ) =
      1 + ∑ i, ∫ x, |u i x| ^ (2*(j+1)) ∂μ := by
    rw [integral_add (integrable_const (1:ℝ)) hsum, integral_const,
      integral_finsetSum _ (fun i _ => hint i)]
    simp
  have hmain : (∫ x, ((j:ℝ)+1)^2 * 2^(2*(j+1)) *
      (1 + ∑ i, |u i x| ^ (2*(j+1))) ∂μ) =
      ((j:ℝ)+1)^2 * 2^(2*(j+1)) * (1 + ∑ i, ∫ x, |u i x| ^ (2*(j+1)) ∂μ) := by
    rw [integral_const_mul, hbodyInt]
  have hsumle : ∑ i, ∫ x, |u i x| ^ (2*(j+1)) ∂μ ≤
      (j:ℝ) * (K * ((2*(j+1) : ℕ) : ℝ) ^ p) ^ (2*(j+1)) := by
    calc ∑ i, ∫ x, |u i x| ^ (2*(j+1)) ∂μ
        ≤ ∑ _i : Fin j, (K * ((2*(j+1) : ℕ) : ℝ) ^ p) ^ (2*(j+1)) :=
          Finset.sum_le_sum (fun i _ => (hu i).2)
      _ = (j:ℝ) * (K * ((2*(j+1) : ℕ) : ℝ) ^ p) ^ (2*(j+1)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcoef : (0:ℝ) ≤ ((j:ℝ)+1)^2 * 2^(2*(j+1)) := by positivity
  refine ⟨hD, ?_⟩
  show (∫ x, ((j:ℝ)+1)^2 * 2^(2*(j+1)) *
      (1 + ∑ i, |u i x| ^ (2*(j+1))) ∂μ) ≤
      ((j:ℝ)+1)^2 * 2^(2*(j+1)) *
        (1 + (j:ℝ) * (K * ((2*(j+1) : ℕ) : ℝ) ^ p) ^ (2*(j+1)))
  rw [hmain]
  apply mul_le_mul_of_nonneg_left _ hcoef
  linarith [hsumle]

public theorem ProductEnvelope : SKSharp.ErrProductEnvelopeStatement := by
  intro X _ μ _ K p j u m D hu
  exact errProduct_integral_bound μ K p j u hu

end SKSharp.Errors.Proofs
