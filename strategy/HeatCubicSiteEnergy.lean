module
public import WeakClock
public import HeatCubicSitePayoff

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic MarkedNames Cavity

variable {O : Type} [Fintype O] (D : Trial) {n k : ℕ}

set_option maxHeartbeats 1800000 in
theorem cubicArmEnergy_le_replicaPowers (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (S : Spine (Name O)) {u v : Level} (hS : S.ordered u) (hcut : S.cut u≤v)
    (T : Fin k → CompactTree (Name O)) (A : Labels)
    (hT : (S.plug (.fork v (indexedForest T))).labels=(active (O := O) A).val)
    (ho : (S.plug (.fork v (indexedForest T))).orderedForks)
    (hOff : ∀ i∈A,(S.plug (.fork v (indexedForest T))).sharedLevel (mark i false) (mark i true)≠v)
    (j : Fin k) (hj : j∈usedChildren T A (fun i => mark i false) (fun i => mark i true))
    (F : ℕ → Configuration D.N → Configuration D.N → ℝ)
    (hF : ∀ i∈A,∀ σ τ,|F i σ τ|≤|sitePairPayoff D (S.plug (.fork v (indexedForest T))) i σ τ|) :
    let B := armPairSet T A (fun i => mark i false) (fun i => mark i true) j
    sideArmEnergy D (T j) (armProduct D S T A (fun i => mark i false) (fun i => mark i true) F j)
      (trialSideMass D S) v ≤
      ∑ i ∈ B,productReplicaPower D (2*B.card) (S.plug (.fork v (indexedForest T))) i := by
  let U := S.plug (.fork v (indexedForest T))
  let B := armPairSet T A (fun i => mark i false) (fun i => mark i true) j
  change sideArmEnergy D (T j) _ _ v ≤ ∑ i ∈ B,productReplicaPower D (2*B.card) U i
  have hBA : B⊆A := Finset.filter_subset _ _
  have hB : B.Nonempty := armPairSet_nonempty T A _ _ hj
  have hN' : U.labels.Nodup := hT ▸ (active A).nodup
  have hc : clockOrdered 0 (shapeOf U).1 (shapeOf U).2 := Sites.forward 0 U (Deletion.from_strict ho)
  have hA (i : ℕ) (hi : i∈A) (b : Bool) : mark i b∈U.labels := hT ▸ (active_mark A i b).mpr hi
  rw [sideArmEnergy_eq_pairSquares D hρ.1 S hS hcut T j hN' hc A _ _ F
    (fun i hi => ⟨hA i hi false,hA i hi true⟩) hOff]
  let V := (shapeOf U).1
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s V (shapeOf U).2
  let _ := outcomeSingleton (S := Configuration D.N) V
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let f (z : Outcome (Configuration D.N) V) :=
    ∏ i ∈ B,(F i (readName V z (mark i false)) (readName V z (mark i true)))^2
  let g (i : ℕ) (z : Outcome (Configuration D.N) V) :=
    |markedFluctuation D i U (readName V z)|^(2*B.card)
  change (∫ z,f z ∂P)≤∑ i ∈ B,productReplicaPower D (2*B.card) U i
  have hPoint (z : Outcome (Configuration D.N) V) : f z≤∑ i ∈ B,g i z := by
    calc
      _ ≤ ∏ i ∈ B,|markedFluctuation D i U (readName V z)|^2 := by
        unfold f
        apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        intro i hi
        have hSq (x : ℝ) : x^2=|x|^2 := by rw [←abs_pow,abs_of_nonneg (sq_nonneg _)]
        rw [hSq (F i _ _),← sitePairPayoff_marked]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF i (hBA hi) _ _) 2
      _ ≤ _ := by
        simpa only [g,← pow_mul] using
          (prod_le_sum_powers B hB (a := fun i => |markedFluctuation D i U (readName V z)|^2)
            (fun _ _ => sq_nonneg _))
  refine (integral_mono Integrable.of_finite Integrable.of_finite hPoint).trans_eq ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i hi
  exact fluctuationPower_read D hn hN hρ clock hν U ho hT (hBA hi) (by have := Finset.card_pos.mpr hB; omega)

end
end SKSharp.Heat.Sites
