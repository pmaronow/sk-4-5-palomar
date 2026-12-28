module
public import EnergyPhysicalTrimNamed
public import EnergyActiveRawKernel
public import HeatNativeSidePair
public import SpineThermal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal SKSharp.Path
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

def namedPairTest (D : Trial) (x y : X) (F : PairSpin D → ℝ)
    (v : Assignment (Configuration D.N) ({x,y} : Finset X)) : ℝ :=
  F (v ⟨x,Finset.mem_insert_self _ _⟩,v ⟨y,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

def delayedPairForest (x y : X) (q : Level) : CompactForest X :=
  .cons (.fork q (Spine.two x y)) .nil

private theorem pair_named_value (D : Trial) (x y : X) (hxy : x ≠ y) (q : Level)
    (F : PairSpin D → ℝ)
    (σ : ForestOutcome (Configuration D.N) (forestShapeOf (delayedPairForest x y q)).1) :
    namedPairTest D x y F (readNames {x,y} (.fork (forestShapeOf (delayedPairForest x y q)).1) σ) =
      F (σ.1.1,σ.1.2.1) := by
  let S := CompactShape.fork (forestShapeOf (delayedPairForest x y q)).1
  have hcx : (shapeLabels S).count x ≤ 1 := by
    simp [S,delayedPairForest,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy]
  have hcy : (shapeLabels S).count y ≤ 1 := by
    simp [S,delayedPairForest,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy.symm]
  have hx : occurs x σ.1.1 S σ := by
    change occursForest x σ.1.1 (forestShapeOf (delayedPairForest x y q)).1 σ
    exact .inl (.inl ⟨by simp,rfl⟩)
  have hy : occurs y σ.1.2.1 S σ := by
    change occursForest y σ.1.2.1 (forestShapeOf (delayedPairForest x y q)).1 σ
    exact .inl (.inr (.inl ⟨by simp,rfl⟩))
  unfold namedPairTest
  change F (readName S σ x,readName S σ y) = _
  rw [readName_of_occurs S σ x hcx hx, readName_of_occurs S σ y hcy hy]

private theorem pairProduct_read (D : Trial)
    (K : Kernel (AnisotropicObservationState D.N) (Configuration D.N)) [IsMarkovKernel K]
    (F : PairSpin D → ℝ) (z : AnisotropicObservationState D.N) :
    (∫ σ : Configuration D.N × Configuration D.N × Unit, F (σ.1,σ.2.1)
      ∂(K ×ₖ (K ×ₖ Kernel.const _ (Measure.dirac ()))) z) = ∫ σ, F σ ∂(K ×ₖ K) z := by
  let E := Kernel.const (AnisotropicObservationState D.N) (Measure.dirac ())
  let _ : IsMarkovKernel E := inferInstance
  change (∫ σ : Configuration D.N × Configuration D.N × Unit, F (σ.1,σ.2.1)
    ∂(K ×ₖ (K ×ₖ E)) z) = _
  calc
    _ = ∫ x, ∫ y : Configuration D.N × Unit, F (x,y.1) ∂(K ×ₖ E) z ∂K z := by
      rw [Kernel.prod_apply K (K ×ₖ E)]
      exact integral_prod (fun σ : Configuration D.N × Configuration D.N × Unit => F (σ.1,σ.2.1))
        Integrable.of_finite
    _ = ∫ x, ∫ y, F (x,y) ∂K z ∂K z := by
      apply integral_congr_ae (.of_forall fun x => ?_)
      rw [Kernel.prod_apply K E, integral_prod _ Integrable.of_finite]
      simp only [E, Kernel.const_apply, integral_dirac]
    _ = _ := by
      rw [Kernel.prod_apply K K]
      exact (integral_prod F Integrable.of_finite).symm

private theorem native_delayed_pair_read (D : Trial) (hρ : 0 < D.ρ) (t q : Level)
    (x y : X) (hxy : x ≠ y) (F : PairSpin D → ℝ) (z : AnisotropicObservationState D.N) :
    let P := forestShapeOf (delayedPairForest x y q)
    (∫ σ, namedPairTest D x y F (readNames {x,y} (.fork P.1) σ)
      ∂forestKernel (trialCompleted D hρ) D.profile.val t P.1 P.2 z) =
      nativePairFuture D hρ t q F z := by
  let K := nativeTerminal D hρ q
  let J := nativeAdvance D hρ t q
  let E := Kernel.const (AnisotropicObservationState D.N) (Measure.dirac ())
  let _ : IsMarkovKernel K := inferInstance
  let _ : IsMarkovKernel J := inferInstance
  let _ : IsMarkovKernel E := inferInstance
  change (∫ σ, namedPairTest D x y F
      (readNames {x,y} (.fork (forestShapeOf (delayedPairForest x y q)).1) σ)
        ∂(((K ×ₖ (K ×ₖ E)) ∘ₖ J) ×ₖ E) z) = _
  trans ∫ σ : (Configuration D.N × Configuration D.N × Unit) × Unit, F (σ.1.1,σ.1.2.1)
    ∂(((K ×ₖ (K ×ₖ E)) ∘ₖ J) ×ₖ E) z
  · exact integral_congr_ae (.of_forall fun σ => pair_named_value D x y hxy q F σ)
  rw [Kernel.prod_apply]
  change (∫ σ : (Configuration D.N × Configuration D.N × Unit) × Unit,
    F (σ.1.1,σ.1.2.1) ∂(((K ×ₖ (K ×ₖ E)) ∘ₖ J) z).prod (Measure.dirac ())) = _
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_dirac]
  rw [Kernel.integral_comp Integrable.of_finite]
  unfold nativePairFuture nativePairRead
  apply integral_congr_ae (.of_forall fun z' => ?_)
  exact pairProduct_read D K F z'

private theorem native_direct_pair_read (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (x y : X) (hxy : x ≠ y) (F : PairSpin D → ℝ) (z : AnisotropicObservationState D.N) :
    let P := forestShapeOf (Spine.two x y)
    (∫ σ, namedPairTest D x y F (readNames {x,y} (.fork P.1) σ)
      ∂forestKernel (trialCompleted D hρ) D.profile.val q P.1 P.2 z) =
      nativePairFuture D hρ q q F z := by
  let P := forestShapeOf (Spine.two x y)
  let S := CompactShape.fork P.1
  let K := nativeTerminal D hρ q
  let E := Kernel.const (AnisotropicObservationState D.N) (Measure.dirac ())
  let _ : IsMarkovKernel K := inferInstance
  let _ : IsMarkovKernel E := inferInstance
  have hcx : (shapeLabels S).count x ≤ 1 := by
    simp [S,P,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy]
  have hcy : (shapeLabels S).count y ≤ 1 := by
    simp [S,P,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy.symm]
  have hF (σ : ForestOutcome (Configuration D.N) P.1) :
      namedPairTest D x y F (readNames {x,y} S σ) = F (σ.1,σ.2.1) := by
    have hx : occurs x σ.1 S σ := .inl ⟨by simp,rfl⟩
    have hy : occurs y σ.2.1 S σ := .inr (.inl ⟨by simp,rfl⟩)
    change F (readName S σ x,readName S σ y) = _
    rw [readName_of_occurs S σ x hcx hx, readName_of_occurs S σ y hcy hy]
  change (∫ σ, namedPairTest D x y F (readNames {x,y} S σ) ∂(K ×ₖ (K ×ₖ E)) z) = _
  trans ∫ σ : Configuration D.N × Configuration D.N × Unit, F (σ.1,σ.2.1) ∂(K ×ₖ (K ×ₖ E)) z
  · exact integral_congr_ae (.of_forall fun σ => hF σ)
  unfold nativePairFuture nativeAdvance
  rw [anisotropicObservationTransition_same_time, Kernel.id_apply, integral_dirac]
  unfold nativePairRead
  exact pairProduct_read D K F z

private theorem trialNamedForest_pair_projection_of_native (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t q : Level} (htq : t ≤ q) (x y : X) (F : PairSpin D → ℝ)
    (R : CompactForest X) (hR : R.forward t)
    (hNative : ∀ z : AnisotropicObservationState D.N,
      (∫ σ, namedPairTest D x y F (readNames {x,y} (.fork (forestShapeOf R).1) σ)
        ∂forestKernel (trialCompleted D hρ) D.profile.val t (forestShapeOf R).1 (forestShapeOf R).2 z) =
        nativePairFuture D hρ t q F z) :
    trialNamedForestRead D t R {x,y} (namedPairTest D x y F) =ᵐ[Path.law D]
      (Path.law D)[pathPairRead D q F|Path.past D t] := by
  let A := trialNamedForestRead D t R {x,y} (namedPairTest D x y F)
  let B : Sample D → ℝ := (Path.law D)[pathPairRead D q F|Path.past D t]
  have hm : Measurable[Path.past D t] B :=
    (stronglyMeasurable_condExp (μ := Path.law D) (m := Path.past D t)
      (f := pathPairRead D q F)).measurable
  have hB : NullMeasurable B (physicalLaw D) := hm.mono (Path.pastLe hN hρ t) le_rfl
  have hA := trialNamedForestRead_measurable D t R {x,y} (namedPairTest D x y F)
  change A =ᵐ[physicalLaw D] B
  apply Energy.raw_eq_of_completed D hρ A B hA hB.aemeasurable.aestronglyMeasurable
  filter_upwards [nativePairFuture_projection D hN hρ htq F] with z hz
  change A (standardSKMarkedCompression z) = B (standardSKMarkedCompression z)
  unfold A trialNamedForestRead
  rw [← trialPathForest_completed D hρ t _ _ hR]
  exact (hNative (trialState D hρ t z)).trans hz

theorem trialNamedForest_pair_projection (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t q : Level} (htq : t ≤ q) (x y : X) (hxy : x ≠ y) (F : PairSpin D → ℝ) :
    trialNamedForestRead D t (delayedPairForest x y q) {x,y} (namedPairTest D x y F) =ᵐ[Path.law D]
      (Path.law D)[pathPairRead D q F|Path.past D t] :=
  trialNamedForest_pair_projection_of_native D hN hρ htq x y F (delayedPairForest x y q)
    ⟨⟨htq, ⟨trivial, trivial, trivial⟩⟩, trivial⟩ (native_delayed_pair_read D hρ t q x y hxy F)

theorem trialNamedForest_pair_projection_direct (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (t : Level) (x y : X) (hxy : x ≠ y) (F : PairSpin D → ℝ) :
    trialNamedForestRead D t (Spine.two x y) {x,y} (namedPairTest D x y F) =ᵐ[Path.law D]
      (Path.law D)[pathPairRead D t F|Path.past D t] :=
  trialNamedForest_pair_projection_of_native D hN hρ (le_rfl (a := t)) x y F (Spine.two x y)
    ⟨trivial,trivial,trivial⟩ (native_direct_pair_read D hρ t x y hxy F)

theorem trialNamedForest_pair_square (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t q : Level} (htq : t ≤ q) (P : CompactForest X) (hP : P.forward t)
    (x y : X) (hxy : x ≠ y) (w : ℝ) (j : ℕ)
    (hTrim : P.trimKeep (fun z => z ∈ ({x,y} : Finset X)) = delayedPairForest x y q)
    (hMP : ∀ z ∈ ({x,y} : Finset X), (forestShapeLabels (forestShapeOf P).1).count z = 1) :
    trialNamedForestRead D t P {x,y} (namedPairTest D x y
      (fun z => (|(overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^j)^2)) =ᵐ[Path.law D]
      (Path.law D)[Path.sidePair D q w (2*j)|Path.past D t] := by
  let F : PairSpin D → ℝ := fun z => |(overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^(2*j)
  have hMR (z : X) (hz : z ∈ ({x,y} : Finset X)) :
      (forestShapeLabels (forestShapeOf (delayedPairForest x y q)).1).count z = 1 := by
    rcases Finset.mem_insert.mp hz with rfl|h
    · simp [delayedPairForest,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy]
    · have he := Finset.mem_singleton.mp h
      subst z
      simp [delayedPairForest,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy.symm]
  have he : pathPairRead D q F = Path.sidePair D q w (2*j) :=
    funext (pathPairRead_power D q w (2*j))
  have hProj := trialNamedForest_pair_projection D hN hρ htq x y hxy F
  rw [he] at hProj
  simpa only [F, ← pow_mul, mul_comm j 2] using
    (trialNamedForest_trim D hρ t P _ hP {x,y} (namedPairTest D x y F) hTrim hMP hMR).trans hProj

theorem trialNamedForest_pair_square_direct (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (t : Level) (P : CompactForest X) (hP : P.forward t)
    (x y : X) (hxy : x ≠ y) (w : ℝ) (j : ℕ)
    (hTrim : P.trimKeep (fun z => z ∈ ({x,y} : Finset X)) = Spine.two x y)
    (hMP : ∀ z ∈ ({x,y} : Finset X), (forestShapeLabels (forestShapeOf P).1).count z = 1) :
    trialNamedForestRead D t P {x,y} (namedPairTest D x y
      (fun z => (|(overlap D.N z.1 z.2-expectedSelfOverlap D t)/w|^j)^2)) =ᵐ[Path.law D]
      (Path.law D)[Path.sidePair D t w (2*j)|Path.past D t] := by
  let F : PairSpin D → ℝ := fun z => |(overlap D.N z.1 z.2-expectedSelfOverlap D t)/w|^(2*j)
  have hMR (z : X) (hz : z ∈ ({x,y} : Finset X)) :
      (forestShapeLabels (forestShapeOf (Spine.two x y)).1).count z = 1 := by
    rcases Finset.mem_insert.mp hz with rfl|h
    · simp [Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy]
    · have he := Finset.mem_singleton.mp h
      subst z
      simp [Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy.symm]
  have he : pathPairRead D t F = Path.sidePair D t w (2*j) :=
    funext (pathPairRead_power D t w (2*j))
  have hProj := trialNamedForest_pair_projection_direct D hN hρ t x y hxy F
  rw [he] at hProj
  simpa only [F, ← pow_mul, mul_comm j 2] using
    (trialNamedForest_trim D hρ t P _ hP {x,y} (namedPairTest D x y F) hTrim hMP hMR).trans hProj

end
end SKSharp.Heat
