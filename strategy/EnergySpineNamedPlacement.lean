module
public import EnergySpineEndpoint
public import ShortThermalNamedLaw

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}

theorem trialFork_namedEval (D : Trial) (hρ : 0 < D.ρ) (S : Spine X)
    (p : Level) (P : CompactForest X) (F : (X → Configuration D.N) → ℝ)
    (hClock : clockOrdered 0 (shapeOf (S.plug (.fork p P))).1 (shapeOf (S.plug (.fork p P))).2)
    (hNodup : (S.plug (.fork p P)).labels.Nodup) :
    (S.plug (.fork p P)).namedEval (trialCompleted D hρ) D.profile.val D.s F =
      ∫ y, F (readName (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P y))
        ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p P) := by
  have h := S.trialFork_endpoint D hρ p P (fun _ w => F w) hClock hNodup
  unfold endpointValue at h
  dsimp only at h
  rw [mapClocks_id, clip_eq _ _ _ hClock] at h
  exact h

theorem readPhysicalFork_activeName (D : Trial) (S : Spine X) (p : Level) (P : CompactForest X)
    (x : X) (hx : x ∈ forestShapeLabels (forestShapeOf P).1)
    (hc : (S.plug (.fork p P)).labels.count x ≤ 1)
    (ω : Sample D × (SideOutcome D.N S × ForkOutcome D.N P)) :
    readName (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P ω) x =
      readName (.fork (forestShapeOf P).1) ω.2.2 x := by
  let V := S.continuationShape (.fork p P)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [show shapeLabels V = (S.plug (.fork p P)).labels from S.continuationShape_labels _]
    exact hc
  have hP : (forestShapeLabels (forestShapeOf P).1).count x ≤ 1 := by
    rw [show shapeLabels V = forestShapeLabels S.sideShape + forestShapeLabels (forestShapeOf P).1 from by
      simp only [V,continuationShape,shapeLabels,forestShapeLabels,shapeOf,add_zero],Multiset.count_add] at hV
    omega
  obtain ⟨v,hv⟩ := occursForest_exists x (forestShapeOf P).1 ω.2.2 hx
  exact (readName_of_occurs V (S.readPhysicalFork D p P ω) x hV (.inr (.inl hv))).trans
    (readName_of_occurs (.fork (forestShapeOf P).1) ω.2.2 x hP hv).symm

theorem readPhysicalFork_sideName (D : Trial) (S : Spine X) (p : Level) (P : CompactForest X)
    (x : X) (hx : x ∈ forestShapeLabels S.sideShape)
    (hc : (S.plug (.fork p P)).labels.count x ≤ 1)
    (ω : Sample D × (SideOutcome D.N S × ForkOutcome D.N P)) :
    readName (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P ω) x =
      readName (.fork S.sideShape) ω.2.1 x := by
  let V := S.continuationShape (.fork p P)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [show shapeLabels V = (S.plug (.fork p P)).labels from S.continuationShape_labels _]
    exact hc
  have hP : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    rw [show shapeLabels V = forestShapeLabels S.sideShape + forestShapeLabels (forestShapeOf P).1 from by
      simp only [V,continuationShape,shapeLabels,forestShapeLabels,shapeOf,add_zero],Multiset.count_add] at hV
    omega
  obtain ⟨v,hv⟩ := occursForest_exists x S.sideShape ω.2.1 hx
  exact (readName_of_occurs V (S.readPhysicalFork D p P ω) x hV (.inl hv)).trans
    (readName_of_occurs (.fork S.sideShape) ω.2.1 x hP hv).symm

theorem trialFork_namedEval_separate (D : Trial) (hρ : 0 < D.ρ) (S : Spine X)
    (p : Level) (P : CompactForest X) (E A : Finset X)
    (F : Assignment (Configuration D.N) E → Assignment (Configuration D.N) A → ℝ)
    (hClock : clockOrdered 0 (shapeOf (S.plug (.fork p P))).1 (shapeOf (S.plug (.fork p P))).2)
    (hNodup : (S.plug (.fork p P)).labels.Nodup)
    (hE : ∀ x ∈ E, x ∈ forestShapeLabels S.sideShape)
    (hA : ∀ x ∈ A, x ∈ forestShapeLabels (forestShapeOf P).1) :
    (S.plug (.fork p P)).namedEval (trialCompleted D hρ) D.profile.val D.s
      (fun w => F (fun x : E => w x) (fun x : A => w x)) =
      ∫ ω, ∫ l, ∫ r, F (readNames E (.fork S.sideShape) l) (readNames A (.fork (forestShapeOf P).1) r)
        ∂trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2 ω ∂S.trialSideKernel D ω
        ∂physicalLaw D := by
  rw [S.trialFork_namedEval D hρ p P _ hClock hNodup]
  have hL (ω : Sample D × (SideOutcome D.N S × ForkOutcome D.N P)) :
      (fun x : E => readName (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P ω) x) =
        readNames E (.fork S.sideShape) ω.2.1 := by
    funext x
    exact S.readPhysicalFork_sideName D p P x (hE x x.property)
      (Multiset.nodup_iff_count_le_one.mp hNodup x) ω
  have hR (ω : Sample D × (SideOutcome D.N S × ForkOutcome D.N P)) :
      (fun x : A => readName (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P ω) x) =
        readNames A (.fork (forestShapeOf P).1) ω.2.2 := by
    funext x
    exact S.readPhysicalFork_activeName D p P x (hA x x.property)
      (Multiset.nodup_iff_count_le_one.mp hNodup x) ω
  simp_rw [hL,hR]
  let K := S.trialForkKernel D p P
  let _ : IsMarkovKernel K := S.trialForkKernel_markov D p P
  let _ := S.trialSideKernel_markov D
  let _ := trialPathForest_markov D p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let G : SideOutcome D.N S × ForkOutcome D.N P → ℝ :=
    fun u => F (readNames E (.fork S.sideShape) u.1) (readNames A (.fork (forestShapeOf P).1) u.2)
  let proj : Sample D × (SideOutcome D.N S × ForkOutcome D.N P) → SideOutcome D.N S × ForkOutcome D.N P :=
    Prod.snd
  have hi : Integrable (G ∘ proj) (physicalLaw D ⊗ₘ K) :=
    (Integrable.of_finite (μ := (physicalLaw D ⊗ₘ K).map proj)).comp_measurable measurable_snd
  change (∫ y, (G ∘ proj) y ∂(physicalLaw D ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ y, G y ∂S.trialForkKernel D p P ω) = _
  rw [trialForkKernel, Kernel.prod_apply]
  exact integral_prod G Integrable.of_finite

end
end SKSharp.Heat.Spine
