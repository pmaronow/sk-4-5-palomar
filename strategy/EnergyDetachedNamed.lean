module
public import EnergyActiveTrim
public import EnergySpineSideFrame

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

namespace SKSharp.Energy
noncomputable section

variable {X : Type}

def detachedNamedCorrection (D : Trial) {Λ : Type} [MeasurableSpace Λ]
    (p : Level) (U : Option Level) (K : Kernel (Sample D) Λ) (e : Λ → Configuration D.N)
    (H : Λ → ℝ) (g : ℝ) (ω : Path.Point D) : ℝ :=
  (∫ v, H v ∂K ω) *
    ∫ v, ∫ z, selectedExteriorOverlap D (e v) g z
      ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω)) ∂K ω

theorem detachedNamed_decompose (D : Trial) (hρ : 0 < D.ρ) (t p : Level)
    (R P : CompactForest X) (a i d c : X) (U : Option Level)
    (E : Finset X) (e : E) (H : Assignment (Configuration D.N) E → ℝ) (g : ℝ)
    (hClock : clockOrdered 0 (shapeOf ((Spine.sideFrame t R).plug (.fork p P))).1
      (shapeOf ((Spine.sideFrame t R).plug (.fork p P))).2)
    (hNodup : ((Spine.sideFrame t R).plug (.fork p P)).labels.Nodup)
    (hSide : ∀ x ∈ E, x ∈ forestShapeLabels (forestShapeOf R).1)
    (hTrim : P.trimKeep (fun v => v ∈ ({a,i,d,c} : Finset X)) = activeForest a i d c U)
    (hActive : ∀ v ∈ ({a,i,d,c} : Finset X), (forestShapeLabels (forestShapeOf P).1).count v = 1) :
    let K := trialPathForest D t (forestShapeOf R).1 (forestShapeOf R).2
    let ext := fun (v : ForestOutcome (Configuration D.N) (forestShapeOf R).1) => readName (.fork (forestShapeOf R).1) v e
    let W := fun v => H (readNames E (.fork (forestShapeOf R).1) v)
    ((Spine.sideFrame t R).plug (.fork p P)).namedEval (trialCompleted D hρ) D.profile.val D.s (fun w =>
      H (fun x : E => w x) * selectedExteriorOverlap D (w e) g ((w a,w i),(w d,w c))) =
      ∫ ω, detachedPayoff D p U K ext W g ω + detachedNamedCorrection D p U K ext W g ω
        ∂physicalLaw D := by
  let A : Finset X := {a,i,d,c}
  let K := trialPathForest D t (forestShapeOf R).1 (forestShapeOf R).2
  let ext := fun (v : ForestOutcome (Configuration D.N) (forestShapeOf R).1) => readName (.fork (forestShapeOf R).1) v e
  let W := fun v => H (readNames E (.fork (forestShapeOf R).1) v)
  let F := fun (v : Assignment (Configuration D.N) E) (z : Assignment (Configuration D.N) A) =>
    H v * activeNamedTest D a i d c (selectedExteriorOverlap D (v e) g) z
  have hMem (v : X) (hv : v ∈ A) : v ∈ forestShapeLabels (forestShapeOf P).1 :=
    Multiset.count_pos.mp (by rw [hActive v hv]; omega)
  have hRead := Spine.trialFork_namedEval_oneSide D hρ t p R P E A F hClock hNodup hSide hMem
  dsimp only
  change ((Spine.sideFrame t R).plug (.fork p P)).namedEval (trialCompleted D hρ) D.profile.val D.s
    (fun w => F (fun x : E => w x) (fun x : A => w x)) = _
  rw [hRead]
  have hh := (Spine.clockOrdered_plug (Spine.sideFrame t R) 0 (.fork p P)).mp hClock
  have hp : P.forward p := hh.2.2.2
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf R).1
  let _ : IsMarkovKernel K := trialPathForest_markov D t _ _
  let _ := rawActiveArm_markov D p U
  have hA (v : ForestOutcome (Configuration D.N) (forestShapeOf R).1) :=
    trialActiveRead_trim D hρ p a i d c U P hp hTrim hActive (selectedExteriorOverlap D (ext v) g)
  have ht : ∀ᵐ ω : Sample D ∂physicalLaw D, ∀ v,
      trialNamedForestRead D p P A (activeNamedTest D a i d c (selectedExteriorOverlap D (ext v) g)) ω =
        ∫ z, selectedExteriorOverlap D (ext v) g z
          ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω)) :=
    ae_all_iff.mpr hA
  apply integral_congr_ae
  filter_upwards [ht] with ω hw
  let B := fun v => ∫ z, selectedExteriorOverlap D (ext v) g z
    ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))
  have hE (v) :
      (∫ z, F (readNames E (.fork (forestShapeOf R).1) v) (readNames A (.fork (forestShapeOf P).1) z)
        ∂trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2 ω) = W v * B v := by
    unfold F
    rw [integral_const_mul]
    exact congrArg (fun b : ℝ => W v*b) (hw v)
  have hC : (∫ v, W v*B v ∂K ω) = detachedPayoff D p U K ext W g ω +
      detachedNamedCorrection D p U K ext W g ω := by
    change (∫ v, W v*B v ∂K ω) =
      (∫ v, (W v-(∫ u, W u ∂K ω))*B v ∂K ω) + (∫ u, W u ∂K ω)*(∫ v, B v ∂K ω)
    simp_rw [sub_mul]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, sub_add_cancel]
  exact (integral_congr_ae (.of_forall hE)).trans hC

end
end SKSharp.Energy
