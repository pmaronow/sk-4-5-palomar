module
public import EnergySpineNamedPlacement

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}

abbrev sideFrame (t : Level) (R : CompactForest X) : Spine X :=
  .fork t R .hole .nil

private theorem sideFrame_name (D : Trial) (t : Level) (R : CompactForest X)
    (x : X) (hx : x ∈ forestShapeLabels (forestShapeOf R).1)
    (hc : (forestShapeLabels (forestShapeOf R).1).count x ≤ 1)
    (v : SideOutcome D.N (sideFrame t R)) :
    readName (.fork (sideFrame t R).sideShape) v x = readName (.fork (forestShapeOf R).1) v.1 x := by
  let S := CompactShape.fork (sideFrame t R).sideShape
  have hS : (shapeLabels S).count x ≤ 1 := by
    simpa only [S,sideFrame,sideShape,shapeLabels,forestShapeLabels,forestShapeOf,add_zero] using hc
  obtain ⟨u,hu⟩ := occursForest_exists x (forestShapeOf R).1 v.1 hx
  exact (readName_of_occurs S v x hS (.inl hu)).trans
    (readName_of_occurs (.fork (forestShapeOf R).1) v.1 x hc hu).symm

private theorem sideFrame_kernel_read (D : Trial) (t : Level) (R : CompactForest X) (E : Finset X)
    (F : Assignment (Configuration D.N) E → ℝ) (ω : Sample D)
    (hE : ∀ x ∈ E, x ∈ forestShapeLabels (forestShapeOf R).1)
    (hCount : ∀ x ∈ E, (forestShapeLabels (forestShapeOf R).1).count x ≤ 1) :
    (∫ v, F (readNames E (.fork (sideFrame t R).sideShape) v) ∂(sideFrame t R).trialSideKernel D ω) =
      ∫ l, F (readNames E (.fork (forestShapeOf R).1) l)
        ∂trialPathForest D t (forestShapeOf R).1 (forestShapeOf R).2 ω := by
  let A := (forestShapeOf R).1
  let K := trialPathForest D t A (forestShapeOf R).2
  let L := Kernel.const (Sample D) (Measure.dirac ())
  let _ : IsMarkovKernel K := trialPathForest_markov D t _ _
  let _ : IsMarkovKernel L := inferInstance
  have hread (v : SideOutcome D.N (sideFrame t R)) :
      readNames E (.fork (sideFrame t R).sideShape) v = readNames E (.fork A) v.1 := by
    funext x
    exact sideFrame_name D t R x (hE x x.property) (hCount x x.property) v
  have he : (∫ v, F (readNames E (.fork (sideFrame t R).sideShape) v) ∂(sideFrame t R).trialSideKernel D ω) =
      ∫ v, F (readNames E (.fork A) v.1) ∂(sideFrame t R).trialSideKernel D ω :=
    integral_congr_ae (.of_forall fun v => congrArg F (hread v))
  rw [he]
  let _ := forestOutcomeSingleton (S := Configuration D.N) A
  let f := fun l : ForestOutcome (Configuration D.N) A => F (readNames E (.fork A) l)
  have hf : Measurable f := measurable_of_finite _
  change (∫ v, f v.1 ∂(K ×ₖ (L ×ₖ L)) ω) = ∫ l, f l ∂K ω
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, ← Kernel.fst_apply, Kernel.fst_prod]

theorem trialFork_namedEval_oneSide (D : Trial) (hρ : 0 < D.ρ) (t p : Level)
    (R P : CompactForest X) (E A : Finset X)
    (F : Assignment (Configuration D.N) E → Assignment (Configuration D.N) A → ℝ)
    (hClock : clockOrdered 0 (shapeOf ((sideFrame t R).plug (.fork p P))).1
      (shapeOf ((sideFrame t R).plug (.fork p P))).2)
    (hNodup : ((sideFrame t R).plug (.fork p P)).labels.Nodup)
    (hE : ∀ x ∈ E, x ∈ forestShapeLabels (forestShapeOf R).1)
    (hA : ∀ x ∈ A, x ∈ forestShapeLabels (forestShapeOf P).1) :
    ((sideFrame t R).plug (.fork p P)).namedEval (trialCompleted D hρ) D.profile.val D.s
      (fun w => F (fun x : E => w x) (fun x : A => w x)) =
      ∫ ω, ∫ l, ∫ r, F (readNames E (.fork (forestShapeOf R).1) l) (readNames A (.fork (forestShapeOf P).1) r)
        ∂trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2 ω
        ∂trialPathForest D t (forestShapeOf R).1 (forestShapeOf R).2 ω ∂physicalLaw D := by
  let S := sideFrame t R
  have hL : forestShapeLabels S.sideShape = forestShapeLabels (forestShapeOf R).1 := by
    simp only [S,sideShape,forestShapeLabels,shapeLabels,forestShapeOf,add_zero]
  have hE' (x : X) (hx : x ∈ E) : x ∈ forestShapeLabels S.sideShape := by rw [hL]; exact hE x hx
  rw [S.trialFork_namedEval_separate D hρ p P E A F hClock hNodup hE' hA]
  have hCount (x : X) (hx : x ∈ E) : (forestShapeLabels (forestShapeOf R).1).count x ≤ 1 := by
    have h := Multiset.nodup_iff_count_le_one.mp hNodup x
    rw [Spine.plug_labels, Multiset.count_add, ← Spine.sideShape_labels, hL] at h
    omega
  apply integral_congr_ae (.of_forall fun ω => ?_)
  let G := fun v : Assignment (Configuration D.N) E =>
    ∫ r, F v (readNames A (.fork (forestShapeOf P).1) r)
      ∂trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2 ω
  exact sideFrame_kernel_read D t R E G ω hE hCount

end
end SKSharp.Heat.Spine
