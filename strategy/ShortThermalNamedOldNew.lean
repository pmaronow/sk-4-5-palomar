module
public import ShortThermalDecoratedLaw
public import ShortThermalOldNewResponse
public import ShortThermalReplicaBridge

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def oldNewNames : Fin 5 → Multiset (Fin 6) :=
  ![0 ::ₘ 4 ::ₘ 0,5 ::ₘ 0,1 ::ₘ 0,2 ::ₘ 0,3 ::ₘ 0]

def oldNewNamedShape : CompactShape (Fin 6) := decorateShape oldNewNames oldNewShape

def oldNewNamedClocks (p q : Level) : clocks oldNewNamedShape :=
  decorateClocks oldNewNames oldNewShape (oldNewClocks p q)

def oldNewNameSource (j : Fin 6) : Fin 5 := ![0,2,3,4,0,1] j

def oldNewSpinAt {n : ℕ} (σ : OldNewOutcome n) (i : Fin 5) : Configuration n :=
  ![oldNewOldSpin σ,oldNewNewSpin σ,oldNewBSpin σ,oldNewCSpin σ,oldNewDSpin σ] i

set_option maxHeartbeats 500000 in
theorem oldNewSpinAt_read {n : ℕ} (σ : OldNewOutcome n) (i : Fin 5) :
    readName oldNewShape σ i = oldNewSpinAt σ i := by
  apply readName_of_occurs _ _ _ (by
    fin_cases i <;> simp [oldNewShape,twoSpineShape,oldNewSideP,oldNewSideQ,shapeLabels,forestShapeLabels])
  fin_cases i <;>
    simp [oldNewShape,twoSpineShape,oldNewSideP,oldNewSideQ,occurs,occursForest,
      oldNewSpinAt,oldNewOldSpin,oldNewNewSpin,oldNewBSpin,oldNewCSpin,oldNewDSpin]

theorem oldNewNamed_read {n : ℕ} (σ : OldNewOutcome n) (j : Fin 6) :
    readName oldNewNamedShape (decorateOutcome (S := Configuration n) oldNewNames oldNewShape σ) j =
      oldNewSpinAt σ (oldNewNameSource j) := by
  rw [← oldNewSpinAt_read]
  exact readName_decorate oldNewNames (oldNewNameSource j) j (by fin_cases j <;> decide)
    oldNewShape σ (by fin_cases j <;> decide)
    (by fin_cases j <;> simp [oldNewNameSource,oldNewShape,twoSpineShape,oldNewSideP,oldNewSideQ,
      shapeLabels,forestShapeLabels])
    (by fin_cases j <;> simp [decorateShape,decorateForestShape,oldNewNames,oldNewShape,twoSpineShape,
      oldNewSideP,oldNewSideQ,shapeLabels,forestShapeLabels])

def namedOverlapTest {X : Type} {n : ℕ} (A C D X₁ X₂ : X) (g : ℝ)
    (t : CompactShape X) (σ : Outcome (Configuration n) t) : ℝ :=
  (overlap n (readName t σ X₁) (readName t σ X₂)-g) *
    (overlap n (readName t σ A) (readName t σ C) - overlap n (readName t σ D) (readName t σ C))

set_option maxHeartbeats 700000 in
theorem oldNewNamed_sharedLeaf_payoff (D : Trial) (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q) :
    (∫ σ, namedOverlapTest (0:Fin 6) 2 3 4 5 (expectedSelfOverlap D q) oldNewNamedShape σ ∂
      spinLaw (trialCompleted D ht) D.profile.val D.s oldNewNamedShape (oldNewNamedClocks p q)) =
      laterOldNew D p q := by
  let F := namedOverlapTest (n := D.N) (0:Fin 6) 2 3 4 5 (expectedSelfOverlap D q) oldNewNamedShape
  let _ := outcomeSingleton (S := Configuration D.N) oldNewNamedShape
  have hF : Measurable F := measurable_of_finite F
  change (∫ σ, F σ ∂spinLaw (trialCompleted D ht) D.profile.val D.s
    (decorateShape oldNewNames oldNewShape) (decorateClocks oldNewNames oldNewShape (oldNewClocks p q))) = _
  rw [← spinLaw_decorateShape (trialCompleted D ht) D.profile.val D.s oldNewNames oldNewShape (oldNewClocks p q),
    integral_map (decorateOutcome (S := Configuration D.N) oldNewNames oldNewShape).measurable.aemeasurable
      hF.aestronglyMeasurable]
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (oldNew_sharedLeaf_payoff D ht hpq)
  unfold F namedOverlapTest
  simp only [oldNewNamed_read]
  rfl

end
end SKSharp.Thermal
