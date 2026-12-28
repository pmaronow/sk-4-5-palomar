module
public import SX.Long.Statements.SpineReadout

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites Heat.Spine UpperFlank
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c
open scoped Classical

noncomputable section

private def clipTest (D : Trial) (H : ℝ) (q : Level) : JointTest 1 D.N :=
  fun w => centeredPairClipAt D H q (w (some 0, false)) (w (some 0, true))

private theorem clipTest_ignores (D : Trial) (H : ℝ) (q : Level) :
    IgnoresMovingPair (D := D) (clipTest D H q) (none, false) (none, true) := by
  intro w w' hw
  unfold clipTest
  rw [hw (some 0, false) (by decide) (by decide),
    hw (some 0, true) (by decide) (by decide)]

private abbrev earlierLeft : Name (JointName 1) := .inl (some 0, false)
private abbrev earlierRight : Name (JointName 1) := .inl (some 0, true)
private abbrev earlierForest : CompactForest (Name (JointName 1)) :=
  Spine.two earlierLeft earlierRight
private abbrev earlierSpine (q : Level) : Spine (Name (JointName 1)) :=
  .fork q earlierForest .hole .nil

private theorem earlierNames_read (D : Trial) (q : Level)
    (y : SideOutcome D.N (earlierSpine q)) :
    readSideName D (earlierSpine q) y earlierLeft = y.1.1 ∧
      readSideName D (earlierSpine q) y earlierRight = y.1.2.1 := by
  let T : CompactShape (Name (JointName 1)) := .fork (earlierSpine q).sideShape
  have hleft : occurs earlierLeft y.1.1 T y :=
    .inl (.inl ⟨by simp, rfl⟩)
  have hright : occurs earlierRight y.1.2.1 T y :=
    .inl (.inr (.inl ⟨by simp, rfl⟩))
  refine ⟨readName_of_occurs T y earlierLeft ?_ hleft, readName_of_occurs T y earlierRight ?_ hright⟩ <;>
    simp [T, earlierForest, earlierLeft, earlierRight, Spine.two, Spine.sideShape,
      shapeLabels, forestShapeLabels, forestShapeOf, CompactShape.shapeOf, CompactTree.twig]

private theorem earlierForest_integral (D : Trial) (q : Level) (ω : Path.Point D)
    (F : Path.PairSpin D → ℝ) :
    (∫ y, F (y.1, y.2.1) ∂trialPathForest D q
      (forestShapeOf earlierForest).1 (forestShapeOf earlierForest).2 ω) =
      ∫ σ, F σ ∂(Path.draw D q ω).prod (Path.draw D q ω) := by
  let K := stateDraw D q
  let E := Kernel.const (VectorState D.N) (Measure.dirac ())
  let v := Thermal.vectorTrialObservation D q ω.1
  have hdraw : K v = Path.draw D q ω := rfl
  change (∫ y : Configuration D.N × Configuration D.N × Unit, F (y.1, y.2.1)
    ∂(K ×ₖ (K ×ₖ E)) v) = _
  rw [← hdraw, Kernel.prod_apply K (K ×ₖ E), integral_prod _ Integrable.of_finite,
    integral_prod F Integrable.of_finite]
  apply integral_congr_ae (.of_forall fun σ => ?_)
  rw [Kernel.prod_apply K E, integral_prod _ Integrable.of_finite]
  simp only [E, Kernel.const_apply, integral_dirac]

private theorem drawPair_integral_clip (D : Trial) (H : ℝ) (q : Level) (ω : Path.Point D) :
    (∫ y : Path.PairSpin D, centeredPairClipAt D H q y.1 y.2
      ∂(Path.draw D q ω).prod (Path.draw D q ω)) = projectedClipAt D H q ω := by
  let f : Path.PairSpin D → ℝ := fun y => SKUpper.clip H (overlap D.N y.1 y.2 - expectedSelfOverlap D q)
  let μ := Path.draw D q ω
  have hw (σ : Configuration D.N) : μ.real {σ} = jointSpinWeight D q ω σ := rfl
  change (∫ y, f y - clipMeanAt D H q ∂μ.prod μ) =
    pairClipAt D H q ω - clipMeanAt D H q
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul]
  congr 1
  rw [integral_fintype (Integrable.of_finite : Integrable f (μ.prod μ)), Fintype.sum_prod_type]
  unfold pairClipAt
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
  rw [← singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul, hw, hw]

private theorem sideAverage_clip (D : Trial) (H : ℝ) (q p : Level) (ω : Path.Point D) :
    jointSideAverage D (fun _ : Fin 1 => q, p) (clipTest D H q) ω =
      projectedClipAt D H q ω := by
  let slot : SideSlot q earlierForest (earlierSpine q) := .left .hole .nil
  let f : ForestOutcome (Configuration D.N) (forestShapeOf earlierForest).1 → ℝ :=
    fun y => centeredPairClipAt D H q y.1 y.2.1
  calc
    _ = ∫ y, f (slot.project D.N y) ∂(earlierSpine q).trialSideKernel D ω := by
      change (∫ y, clipTest D H q (fun o => readSideName D (earlierSpine q) y (.inl o))
        ∂(earlierSpine q).trialSideKernel D ω) = _
      apply integral_congr_ae (.of_forall fun y => ?_)
      have h := earlierNames_read D q y
      change centeredPairClipAt D H q (readSideName D (earlierSpine q) y earlierLeft)
        (readSideName D (earlierSpine q) y earlierRight) =
          centeredPairClipAt D H q y.1.1 y.1.2.1
      rw [h.1, h.2]
    _ = ∫ y, f y ∂trialPathForest D q
        (forestShapeOf earlierForest).1 (forestShapeOf earlierForest).2 ω :=
      slot.trialSideKernel_integral D ω f
    _ = ∫ y : Path.PairSpin D, centeredPairClipAt D H q y.1 y.2
        ∂(Path.draw D q ω).prod (Path.draw D q ω) :=
      earlierForest_integral D q ω (fun y => centeredPairClipAt D H q y.1 y.2)
    _ = _ := drawPair_integral_clip D H q ω

private theorem projectedClip_integral_zero (D : Trial) (hρ : 0 < D.ρ)
    {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    (∫ ω : Path.Point D, projectedClipAt D H q ω ∂Path.law D) = 0 := by
  have hm : Measurable (pairClipAt D H q) := mfix (pairClipAt_joint D hρ H) q
  have := P_prob D
  calc
    _ = ∫ ω, projectedClipAt D H q ω ∂physicalLaw D :=
      Thermal.integralCompletion (physicalLaw D) (hm.sub measurable_const)
    _ = 0 := by
      unfold projectedClipAt
      rw [integral_sub (intP D hm H (pairClipAt_abs_le D hH q)) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      exact sub_self _

private theorem projectedClip_integral_covariance (D : Trial) (hρ : 0 < D.ρ)
    (H : ℝ) (p q : Level) :
    (∫ ω : Path.Point D, projectedClipAt D H q ω * centeredSelf D p ω ∂Path.law D) =
      clippedCovarianceAt D H p q := by
  have hm : Measurable (projectedClipAt D H q) := mfix (projectedClipAt_joint D hρ H) q
  refine (Thermal.integralCompletion (physicalLaw D) (hm.mul (mcq D p))).trans ?_
  unfold clippedCovarianceAt
  exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)

public theorem SpineNamed : SKSharp.Long.Spine.NamedStatement := by
  intro exp _ d hd z hz
  have hN : 2 ≤ d.D.N := by
    have := d.hm
    rw [d.size]
    omega
  have hdom : (fun _ : Fin 1 => z.2, z.1) ∈ jointDomain d.D 1 (· ≤ ·) := hz.1
  let G := clipTest d.D d.H z.2
  obtain ⟨_, hY, hX⟩ := exp.2.2.1 d.D d.ht hN d.hc d.geo.mass 1
    (fun _ => z.2, z.1) hdom G (clipTest_ignores d.D d.H z.2)
  have hside : jointSideAverage d.D (fun _ : Fin 1 => z.2, z.1) G =
      fun ω => projectedClipAt d.D d.H z.2 ω :=
    funext (sideAverage_clip d.D d.H z.2 z.1)
  change Spine.Y d z = _ at hY
  change Spine.X d z - expectedSelfOverlap d.D z.1 * Spine.Y d z = _ at hX
  rw [hside, projectedClip_integral_zero d.D d.ht.1 hd.pos.1.le z.2] at hY
  rw [hside, projectedClip_integral_covariance d.D d.ht.1 d.H z.1 z.2,
    hY, mul_zero, sub_zero] at hX
  exact ⟨hY, hX⟩

end
end SKSharp.Long.Proofs
