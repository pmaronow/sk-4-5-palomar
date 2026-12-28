module
public import ShortThermalSameLevelPhysical
public import ShortThermalNamedOldNew

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X S Y : Type}

def indexedChild : {k : ℕ} → (T : Fin k → CompactShape X) →
    ForestOutcome S (indexedForestShape T) → (i : Fin k) → Outcome S (T i)
  | 0, _, _, i => i.elim0
  | _+1, T, z, i => Fin.cases z.1 (indexedChild (fun j => T j.succ) z.2) i

theorem readForestIndices_indexedChild {k : ℕ} (T : Fin k → CompactShape X)
    (f : ∀ i, Outcome S (T i) → Y) (z : ForestOutcome S (indexedForestShape T)) (i : Fin k) :
    readForestIndices T f z i = f i (indexedChild T z i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih _ _ _ _

theorem occursForest_indexedChild {k : ℕ} (T : Fin k → CompactShape X) (x : X) (s : S)
    (z : ForestOutcome S (indexedForestShape T)) (i : Fin k)
    (hi : occurs x s (T i) (indexedChild T z i)) : occursForest x s (indexedForestShape T) z := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl
    · exact fun h => Or.inr (ih _ _ _ h)

theorem indexedForestShape_count {k : ℕ} (T : Fin k → CompactShape X) (x : X) :
    (forestShapeLabels (indexedForestShape T)).count x = ∑ i, (shapeLabels (T i)).count x := by
  induction k with
  | zero => simp [indexedForestShape,forestShapeLabels]
  | succ k ih =>
    rw [indexedForestShape,forestShapeLabels,count_add,ih,Fin.sum_univ_succ]

end
end SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

theorem pairedArmShape_labels (k : Fin 5) (U : Option Level) :
    shapeLabels (pairedArmShape k U) = ({(k,false),(k,true)} : Multiset StarName) := by
  cases U
  · rfl
  · simp [pairedArmShape,shapeLabels,forestShapeLabels]

theorem starShape_count (U : Fin 5 → Option Level) (k : Fin 5) (b : Bool) :
    (shapeLabels (starShape U)).count (k,b) = 1 := by
  unfold starShape
  rw [shapeLabels]
  have hh := indexedForestShape_count (fun k => pairedArmShape k (U k)) ((k,b) : StarName)
  trans ∑ i, (shapeLabels (pairedArmShape i (U i))).count ((k,b) : StarName)
  · convert hh using 2
    apply congrArg (fun d : DecidableEq (Fin 5 × Bool) =>
      @Multiset.count _ d (k,b) (shapeLabels (pairedArmShape _ (U _))))
    exact Subsingleton.elim _ _
  simp only [pairedArmShape_labels]
  rw [Finset.sum_eq_single k]
  · cases b <;> simp
  · intro i _ hik
    have h₁ : (k,b) ≠ (i,false) := fun h => hik ((congrArg Prod.fst h).symm)
    have h₂ : (k,b) ≠ (i,true) := fun h => hik ((congrArg Prod.fst h).symm)
    simp [h₁,h₂]
  · simp

theorem pairedArmRead_occurs {n : ℕ} (k : Fin 5) (U : Option Level)
    (σ : Outcome (Configuration n) (pairedArmShape k U)) (b : Bool) :
    occurs (k,b) (if b then (pairedArmRead k U σ).2 else (pairedArmRead k U σ).1) (pairedArmShape k U) σ := by
  cases U <;> cases b <;> simp [pairedArmShape,pairedArmRead,occurs,occursForest] <;> rfl

theorem starNamed_read {n : ℕ} (U : Fin 5 → Option Level)
    (σ : Outcome (Configuration n) (starShape U)) (k : Fin 5) (b : Bool) :
    readName (starShape U) σ (k,b) = if b then (starRead U σ k).2 else (starRead U σ k).1 := by
  apply readName_of_occurs _ _ _ (by convert (starShape_count U k b).le using 2)
  let T := fun j => pairedArmShape j (U j)
  let z : ForestOutcome (Configuration n) (indexedForestShape T) := σ
  change occursForest (k,b) (if b then (readForestIndices T (fun j => pairedArmRead j (U j)) z k).2
    else (readForestIndices T (fun j => pairedArmRead j (U j)) z k).1) (indexedForestShape T) z
  rw [readForestIndices_indexedChild]
  exact occursForest_indexedChild T (k,b) _ z k (pairedArmRead_occurs k (U k) _ b)

theorem starNamed_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) (hab : a ≠ b) :
    (∫ σ, namedOverlapTest ((0:Fin 5),false) (2,false) (3,false) (a,true) (b,true)
      (expectedSelfOverlap D q) (starShape U) σ ∂
        spinLaw (trialCompleted D ht) D.profile.val D.s (starShape U) (starClocks q U)) =
      ∫ z, starPhysicalResponse D q U a b z ∂physicalLaw D := by
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans
    (star_sharedLeaf_payoff D hN ht q U hU a b hab)
  simp only [namedOverlapTest,starNamed_read,forkOverlapTest,Bool.false_eq_true,↓reduceIte]

end
end SKSharp.Thermal
