module
public import HeatCubicIndexedChange
public import HeatCubicPairSlide

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {I X : Type} {k : ℕ} (D : Trial)

def forkPairValue (ht : 0 < D.ρ) (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) : ℝ :=
  (S.plug (.fork p (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
    (fun w => G w*∏ i ∈ A,F i (w (a i)) (w (b i)))

set_option maxHeartbeats 1700000 in
theorem forkPairValue_compatible (ht : 0 < D.ρ) (S : Spine X) {u p p' : Level} (hS : S.ordered u)
    (hp : S.cut u≤p) (hpp : p≤p') (T : Fin k → CompactTree X)
    (hT : ∀ i,clockOrdered p (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hT' : ∀ i,clockOrdered p' (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (hc : ∀ q∈({p,p'} : Finset Level),clockOrdered 0 (shapeOf (S.plug (.fork q (indexedForest T)))).1
      (shapeOf (S.plug (.fork q (indexedForest T)))).2)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (E : Finset X)
    (hG : ∀ v w : X → Configuration D.N,(∀ x∈E,v x=w x) → G v=G w)
    (hE : ∀ x∈E,x∈S.labels)
    (hA : ∀ i∈A,a i∈(S.plug (.fork p (indexedForest T))).labels ∧ b i∈(S.plug (.fork p (indexedForest T))).labels)
    (hOff : Compatible T A a b) :
    let B := usedChildren T A a b
    let V (ζ : SideOutcome D.N S) (i : Fin k) := compactArm D p' (T i) (armProduct D S T A a b F i ζ)
    let U (ζ : SideOutcome D.N S) (i : Fin k) := compactArm D p (T i) (armProduct D S T A a b F i ζ)
    let H (ζ : SideOutcome D.N S) := exteriorProduct D S T A a b F G ζ
    forkPairValue D ht S p' T A a b F G-forkPairValue D ht S p T A a b F G =
      ∑ J ∈ B.powerset with 2≤J.card,∑ ζ,
        ∫ ω,(trialSideMass D S ζ ω*H ζ)*incrementProduct B J (V ζ) (U ζ) ω ∂physicalLaw D := by
  intro B V U H
  let P := physicalLaw D
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hp₀ : p∈({p,p'} : Finset Level) := Finset.mem_insert_self _ _
  have hp₁ : p'∈({p,p'} : Finset Level) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have heL : (S.plug (.fork p' (indexedForest T))).labels=(S.plug (.fork p (indexedForest T))).labels := by
    simp only [Spine.plug_labels,CompactTree.labels]
  have hN' := heL ▸ hN
  have hA' := fun i hi => show a i∈(S.plug (.fork p' (indexedForest T))).labels ∧
      b i∈(S.plug (.fork p' (indexedForest T))).labels from heL ▸ hA i hi
  unfold forkPairValue
  rw [compatible_namedEval_product D ht S p' T hN' (hc _ hp₁) A a b F G E hG hE hA' hOff,
    compatible_namedEval_product D ht S p T hN (hc _ hp₀) A a b F G E hG hE hA hOff]
  simp_rw [product_armProjection_used,← mul_assoc]
  have hx (q : Level) (ζ : SideOutcome D.N S) :
      Integrable (fun ω => trialSideMass D S ζ ω*H ζ*
        ∏ j ∈ B,compactArm D q (T j) (armProduct D S T A a b F j ζ) ω) P := by
    have hW := (sideWeighted_memLp D S ζ p u hS hp (H ζ)).2
    have hu := memLp_product_top (P := P) B
      (fun j => compactArm D q (T j) (armProduct D S T A a b F j ζ))
      (fun j _ => armProjection_memLp D q _ _ _)
    exact (hW.fun_mul (r := ⊤) hu).integrable le_top
  rw [integral_finsetSum _ (fun ζ _ => hx p' ζ),integral_finsetSum _ (fun ζ _ => hx p ζ),←Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl (fun ζ _ => ?_)).trans (Finset.sum_comm (s := Finset.univ) (t := B.powerset.filter (fun J => 2≤J.card)))
  rw [← integral_sub (hx p' ζ) (hx p ζ)]
  simp_rw [←mul_sub]
  exact trialFork_indexed_change_summand D S hS hp hpp T hT hT'
    (fun j => armProduct D S T A a b F j ζ) B ζ (H ζ)

theorem forkPairValue_change (ht : 0 < D.ρ) (S : Spine X) {u p p' : Level} (hS : S.ordered u)
    (hp : S.cut u≤p) (hpp : p≤p') (T : Fin k → CompactTree X)
    (hT : ∀ i,clockOrdered p (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hT' : ∀ i,clockOrdered p' (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (hc : ∀ q∈({p,p'} : Finset Level),clockOrdered 0 (shapeOf (S.plug (.fork q (indexedForest T)))).1
      (shapeOf (S.plug (.fork q (indexedForest T)))).2)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (E : Finset X)
    (hG : ∀ v w : X → Configuration D.N,(∀ x∈E,v x=w x) → G v=G w)
    (hE : ∀ x∈E,x∈S.labels)
    (hA : ∀ i∈A,a i∈(S.plug (.fork p (indexedForest T))).labels ∧ b i∈(S.plug (.fork p (indexedForest T))).labels)
    (hOff : ∀ q∈({p,p'} : Finset Level),∀ i∈A,(S.plug (.fork q (indexedForest T))).sharedLevel (a i) (b i)≠q) :
    let B := usedChildren T A a b
    let V (ζ : SideOutcome D.N S) (i : Fin k) := compactArm D p' (T i) (armProduct D S T A a b F i ζ)
    let U (ζ : SideOutcome D.N S) (i : Fin k) := compactArm D p (T i) (armProduct D S T A a b F i ζ)
    let H (ζ : SideOutcome D.N S) := exteriorProduct D S T A a b F G ζ
    forkPairValue D ht S p' T A a b F G-forkPairValue D ht S p T A a b F G =
      ∑ J ∈ B.powerset with 2≤J.card,∑ ζ,
        ∫ ω,(trialSideMass D S ζ ω*H ζ)*incrementProduct B J (V ζ) (U ζ) ω ∂physicalLaw D :=
  forkPairValue_compatible D ht S hS hp hpp T hT hT' hN hc A a b F G E hG hE hA
    (compatible_of_away hN (hOff p (Finset.mem_insert_self ..)))

end
end SKSharp.Heat.Cubic
