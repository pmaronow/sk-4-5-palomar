module
public import SX.Expand.Statements.PhysicalClip
public import UShortClip

namespace SKSharp.Expand.Proofs

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.UpperFlank
open scoped Classical

private theorem pathPairRead_eq (D : Trial) (q : Level) (ω : Sample D)
    (F : SKSharp.Path.PairSpin D → ℝ) :
    SKSharp.Heat.pathPairRead D q F ω =
      ∑ p : SKSharp.Path.PairSpin D,
        jointSpinWeight D q ω p.1 * jointSpinWeight D q ω p.2 * F p := by
  unfold SKSharp.Heat.pathPairRead
  have hp : IsProbabilityMeasure (SKSharp.Path.draw D q ω) :=
    (inferInstance : IsMarkovKernel (SKSharp.Path.draw D q)).isProbabilityMeasure ω
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨σ, τ⟩ := p
  dsimp only
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul]
  rfl

private theorem centered_pair_sum (D : Trial) (H : ℝ) (q : Level) (ω : Sample D) :
    (∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
      jointSpinWeight D q ω σ * jointSpinWeight D q ω τ *
        centeredPairClipAt D H q σ τ) = projectedClipAt D H q ω := by
  let w : Configuration D.N → ℝ := jointSpinWeight D q ω
  have hw : ∑ σ : Configuration D.N, w σ = 1 := by
    exact SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.w_sum D q ω
  have hww : ∑ σ : Configuration D.N, ∑ τ : Configuration D.N, w σ * w τ = 1 := by
    calc
      _ = ∑ σ : Configuration D.N, w σ * (∑ τ : Configuration D.N, w τ) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [← Finset.mul_sum]
      _ = 1 := by simp [hw]
  have hmass :
      (∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
        w σ * w τ * clipMeanAt D H q) = clipMeanAt D H q := by
    calc
      _ = ∑ σ : Configuration D.N, (∑ τ : Configuration D.N, w σ * w τ) *
          clipMeanAt D H q := by
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [← Finset.sum_mul]
      _ = (∑ σ : Configuration D.N, ∑ τ : Configuration D.N, w σ * w τ) *
          clipMeanAt D H q := by rw [← Finset.sum_mul]
      _ = clipMeanAt D H q := by rw [hww, one_mul]
  change (∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
      w σ * w τ *
        (SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q) - clipMeanAt D H q)) =
    (∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
      w σ * w τ * SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q)) -
      clipMeanAt D H q
  calc
    _ = (∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
          w σ * w τ * SKUpper.clip H (overlap D.N σ τ - expectedSelfOverlap D q)) -
        ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
          w σ * w τ * clipMeanAt D H q := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = _ := by rw [hmass]

public theorem PhysicalClipProjection : SKSharp.ExpPhysClipProjectionStatement := by
  intro D H q ω
  rw [pathPairRead_eq D q ω (expPhysSampleClip D H q)]
  unfold expPhysSampleClip
  rw [Fintype.sum_prod_type]
  exact centered_pair_sum D H q ω

end SKSharp.Expand.Proofs
