module
public import HeatCubicSubsetPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {I X : Type} {k : ℕ} (D : Trial)

def armPairSet (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X) (j : Fin k) : Finset I :=
  A.filter (fun i => pairChild T (a i) (b i)=some j)

theorem armPairSet_nonempty (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    {j : Fin k} (hj : j∈usedChildren T A a b) : (armPairSet T A a b j).Nonempty := by
  obtain ⟨i,hi,h⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩

set_option maxHeartbeats 1700000 in
theorem sideArmEnergy_eq_pairSquares (ht : 0 < D.ρ) (S : Spine X) {u v : Level} (hS : S.ordered u)
    (hcut : S.cut u≤v) (T : Fin k → CompactTree X) (j : Fin k)
    (hN : (S.plug (.fork v (indexedForest T))).labels.Nodup)
    (hc : clockOrdered 0 (shapeOf (S.plug (.fork v (indexedForest T)))).1
      (shapeOf (S.plug (.fork v (indexedForest T)))).2)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (hA : ∀ i∈A,a i∈(S.plug (.fork v (indexedForest T))).labels ∧ b i∈(S.plug (.fork v (indexedForest T))).labels)
    (hOff : ∀ i∈A,(S.plug (.fork v (indexedForest T))).sharedLevel (a i) (b i)≠v) :
    sideArmEnergy D (T j) (armProduct D S T A a b F j) (trialSideMass D S) v =
      (S.plug (.fork v (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
        (fun w => ∏ i ∈ armPairSet T A a b j,(F i (w (a i)) (w (b i)))^2) := by
  let B := armPairSet T A a b j
  let F₂ (i : I) (x y : Configuration D.N) := (F i x y)^2
  let G (_ : X → Configuration D.N) := (1:ℝ)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hB : B⊆A := Finset.filter_subset _ _
  have hb (i : I) (hi : i∈B) : pairChild T (a i) (b i)=some j := (Finset.mem_filter.mp hi).2
  have hL := offFork_namedEval_product D ht S v T hN hc B a b F₂ G ∅
    (fun _ _ _ => rfl) (fun x hx => False.elim (by simp only [Finset.notMem_empty] at hx))
    (fun i hi => hA i (hB hi)) (fun i hi => hOff i (hB hi))
  change (S.plug (.fork v (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => G w*∏ i ∈ B,F₂ i (w (a i)) (w (b i))) = _ at hL
  simp only [G,one_mul] at hL
  change _ = (S.plug (.fork v (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => ∏ i ∈ B,F₂ i (w (a i)) (w (b i)))
  rw [hL]
  have hExt (ζ : SideOutcome D.N S) : exteriorProduct D S T B a b F₂ G ζ=1 := by
    unfold exteriorProduct
    rw [show B.filter (fun i => pairChild T (a i) (b i)=none)=∅ by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      rw [hb i hi]
      exact Option.some_ne_none _]
    simp only [G,Finset.prod_empty,one_mul]
  have hArm (ζ : SideOutcome D.N S) :
      armProduct D S T B a b F₂ j ζ=(fun z => (armProduct D S T A a b F j ζ z)^2) := by
    funext z
    unfold armProduct
    rw [Finset.filter_eq_self.mpr hb,Finset.prod_pow]
    rfl
  have hProd (ζ : SideOutcome D.N S) (ω : Sample D) :
      (∏ i,compactArm D v (T i) (armProduct D S T B a b F₂ i ζ) ω) =
      compactArm D v (T j) (fun z => (armProduct D S T A a b F j ζ z)^2) ω := by
    rw [Finset.prod_eq_single j (fun i _ hij => ?_) (fun h => False.elim (h (Finset.mem_univ _))),hArm]
    have hE (l : I) (hl : l∈B) : pairChild T (a l) (b l)≠some i := by
      rw [hb l hl]
      exact fun h => hij (Option.some_inj.mp h).symm
    have H := funext (armProduct_eq_one D S T B a b F₂ i hE ζ)
    rw [H,armProjection_one]
  let f (ζ : SideOutcome D.N S) (ω : Sample D) :=
    trialSideMass D S ζ ω*compactArm D v (T j) (fun z => (armProduct D S T A a b F j ζ z)^2) ω
  symm
  calc
    _ = ∫ ω,∑ ζ,f ζ ω ∂physicalLaw D := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      apply Finset.sum_congr rfl
      intro ζ _
      change trialSideMass D S ζ ω*(exteriorProduct D S T B a b F₂ G ζ*
        ∏ i,compactArm D v (T i) (armProduct D S T B a b F₂ i ζ) ω)=f ζ ω
      rw [hExt ζ,one_mul,hProd ζ ω]
    _ = _ := by
      unfold sideArmEnergy
      rw [integral_finsetSum]
      intro ζ _
      have hW : MemLp (trialSideMass D S ζ) ⊤ (physicalLaw D) := by
        simpa only [mul_one] using (sideWeighted_memLp D S ζ v u hS hcut 1).2
      exact (hW.fun_mul (r := ⊤) (armProjection_memLp D v _ _
        (fun z => (armProduct D S T A a b F j ζ z)^2))).integrable le_top

end
end SKSharp.Heat.Cubic
