module
public import ShortThermalNamedOldNew
public import ShortThermalEarlyCompact

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def earlyNames (isNew : Bool) (i : Fin 6) : Multiset (Fin 6) :=
  if isNew = false ∧ i=0 then 0 ::ₘ 2 ::ₘ 0 else i ::ₘ 0

def earlyNameSource (isNew : Bool) (j : Fin 6) : Fin 6 :=
  if isNew = false ∧ j=2 then 0 else j

def earlyNamedShape (isNew : Bool) : CompactShape (Fin 6) :=
  decorateShape (earlyNames isNew) (earlyShape isNew)

def earlyNamedClocks (isNew : Bool) (p q u : Level) : clocks (earlyNamedShape isNew) :=
  decorateClocks (earlyNames isNew) (earlyShape isNew)
    (leafSpineClocks (0:Fin 6) (earlySide isNew) [3,4,5] [1] p q u)

def earlySpinAt {n : ℕ} {isNew : Bool} (σ : EarlyOutcome n isNew) (i : Fin 6) :
    Configuration n :=
  ![earlyAnchor σ,earlyExterior σ,earlyEndpoint isNew σ,earlyB σ,earlyC σ,earlyD σ] i

set_option maxHeartbeats 650000 in
theorem earlySpinAt_read {n : ℕ} (isNew : Bool) (σ : EarlyOutcome n isNew) (i : Fin 6)
    (hi : i ∈ shapeLabels (earlyShape isNew)) :
    readName (earlyShape isNew) σ i = earlySpinAt σ i := by
  apply readName_of_occurs _ _ _ (by
    cases isNew <;> fin_cases i <;> simp [earlyShape,leafSpineShape,threeSpineShape,twoSpineShape,
      leafSideForest,earlySide,shapeLabels,forestShapeLabels])
  cases isNew <;> fin_cases i <;>
    simp [earlyShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,earlySide,
      shapeLabels,forestShapeLabels,occurs,occursForest,earlySpinAt,earlyAnchor,earlyExterior,
      earlyEndpoint,earlyB,earlyC,earlyD] at hi ⊢

set_option maxHeartbeats 850000 in
theorem earlyNamed_read {n : ℕ} (isNew : Bool) (σ : EarlyOutcome n isNew) (j : Fin 6) :
    readName (earlyNamedShape isNew)
      (decorateOutcome (S := Configuration n) (earlyNames isNew) (earlyShape isNew) σ) j =
      earlySpinAt σ j := by
  let i := earlyNameSource isNew j
  have h₁ : j ∈ earlyNames isNew i := by
    cases isNew <;> fin_cases j <;> decide
  have h₂ : i ∈ shapeLabels (earlyShape isNew) := by
    cases isNew <;> fin_cases j <;> decide
  have h₃ : (shapeLabels (earlyShape isNew)).count i ≤ 1 := by
    cases isNew <;> fin_cases j <;> simp [i,earlyNameSource,earlyShape,leafSpineShape,threeSpineShape,
      twoSpineShape,leafSideForest,earlySide,shapeLabels,forestShapeLabels]
  have h₄ : (shapeLabels (earlyNamedShape isNew)).count j ≤ 1 := by
    cases isNew <;> fin_cases j <;> simp [earlyNamedShape,decorateShape,decorateForestShape,earlyNames,
      earlyShape,leafSpineShape,threeSpineShape,twoSpineShape,leafSideForest,earlySide,shapeLabels,forestShapeLabels]
  calc
    _ = readName (earlyShape isNew) σ i :=
      readName_decorate (earlyNames isNew) i j h₁ (earlyShape isNew) σ h₂
        (by convert h₃ using 2) (by convert h₄ using 2; rfl)
    _ = earlySpinAt σ i := earlySpinAt_read isNew σ i h₂
    _ = _ := by cases isNew <;> fin_cases j <;> rfl

set_option maxHeartbeats 700000 in
theorem earlyNamed_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (isNew : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, namedOverlapTest (0:Fin 6) 4 5 1 2 (expectedSelfOverlap D p) (earlyNamedShape isNew) σ ∂
      spinLaw (trialCompleted D ht) D.profile.val D.s (earlyNamedShape isNew)
        (earlyNamedClocks isNew p q u)) =
      residualCovariance D p q q - (if isNew then residualCovariance D p q u else 0) := by
  let F := namedOverlapTest (n := D.N) (0:Fin 6) 4 5 1 2 (expectedSelfOverlap D p) (earlyNamedShape isNew)
  let _ := outcomeSingleton (S := Configuration D.N) (earlyNamedShape isNew)
  have hF : Measurable F := measurable_of_finite F
  let Q : clocks (earlyShape isNew) := leafSpineClocks (0:Fin 6) (earlySide isNew) [3,4,5] [1] p q u
  change (∫ σ, F σ ∂spinLaw (trialCompleted D ht) D.profile.val D.s
    (decorateShape (earlyNames isNew) (earlyShape isNew)) (decorateClocks (earlyNames isNew) (earlyShape isNew) Q)) = _
  rw [← spinLaw_decorateShape (trialCompleted D ht) D.profile.val D.s (earlyNames isNew) (earlyShape isNew) Q,
    integral_map (decorateOutcome (S := Configuration D.N) (earlyNames isNew) (earlyShape isNew)).measurable.aemeasurable
      hF.aestronglyMeasurable]
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans
    (early_sharedLeaf_payoff D hN ht isNew hpq hqu)
  unfold F namedOverlapTest
  simp only [earlyNamed_read]
  rfl

end
end SKSharp.Thermal
