module
public import HeatCubicArmTests

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {I X : Type} {k : ℕ} (D : Trial)

def Compatible (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X) :=
  ∀ i∈A, ∀ j, pairChild T (a i) (b i) = some j →
    (activeChild T (a i)=none ∨ activeChild T (a i)=some j) ∧
    (activeChild T (b i)=none ∨ activeChild T (b i)=some j)

theorem compatible_of_away {T : Fin k → CompactTree X} {A : Finset I} {a b : I → X}
    {S : Spine X} {p : Level} (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (hOff : ∀ i∈A,(S.plug (.fork p (indexedForest T))).sharedLevel (a i) (b i)≠p) :
    Compatible T A a b :=
  fun i hi => pairChild_split_away S p T hN (a i) (b i) (hOff i hi)

set_option maxHeartbeats 1400000 in
theorem compatible_product_read (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (E : Finset X)
    (hG : ∀ u v : X → Configuration D.N,(∀ x∈E,u x=v x) → G u=G v)
    (hE : ∀ x∈E,x∈S.labels)
    (hA : ∀ i∈A,a i∈(S.plug (.fork p (indexedForest T))).labels ∧ b i∈(S.plug (.fork p (indexedForest T))).labels)
    (hOff : Compatible T A a b)
    (z : Sample D × (SideOutcome D.N S × ForkOutcome D.N (indexedForest T))) :
    G (fullForkSpin D S p T z)*(∏ i ∈ A,F i (fullForkSpin D S p T z (a i)) (fullForkSpin D S p T z (b i))) =
      exteriorProduct D S T A a b F G z.2.1*
        ∏ j,armProduct D S T A a b F j z.2.1 (forkChildOutcome D T z.2.2 j) := by
  rw [hG _ _ (fun x hx => sideSpin_eq D S p T hN z x (hE x hx))]
  let f (i : I) := F i (fullForkSpin D S p T z (a i)) (fullForkSpin D S p T z (b i))
  have h := Finset.prod_fiberwise A (fun i => pairChild T (a i) (b i)) f
  rw [Fintype.prod_option] at h
  change G (sideSpin D S z.2.1)*(∏ i ∈ A,f i)=_
  rw [←h,exteriorProduct,mul_assoc]
  apply congrArg (G (sideSpin D S z.2.1)*·)
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := (pairChild_none T (a i) (b i)).mp (Finset.mem_filter.mp hi).2
    obtain ⟨ha',hb'⟩ := hA i (Finset.mem_filter.mp hi).1
    unfold f
    rw [sideSpin_eq_of_none D S p T hN z _ ha' ha,sideSpin_eq_of_none D S p T hN z _ hb' hb]
  · apply Finset.prod_congr rfl
    intro j _
    unfold armProduct
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    obtain ⟨ha,hb⟩ := hOff i hi j hj
    obtain ⟨ha',hb'⟩ := hA i hi
    unfold f
    rw [armSpin_eq D S p T hN z _ ha' j ha,armSpin_eq D S p T hN z _ hb' j hb]

set_option maxHeartbeats 1300000 in
theorem compatible_namedEval_product (ht : 0 < D.ρ) (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (hc : clockOrdered 0 (shapeOf (S.plug (.fork p (indexedForest T)))).1
      (shapeOf (S.plug (.fork p (indexedForest T)))).2)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (E : Finset X)
    (hG : ∀ u v : X → Configuration D.N,(∀ x∈E,u x=v x) → G u=G v)
    (hE : ∀ x∈E,x∈S.labels)
    (hA : ∀ i∈A,a i∈(S.plug (.fork p (indexedForest T))).labels ∧ b i∈(S.plug (.fork p (indexedForest T))).labels)
    (hOff : Compatible T A a b) :
    (S.plug (.fork p (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => G w*∏ i ∈ A,F i (w (a i)) (w (b i))) =
      ∫ ω,∑ ζ,trialSideMass D S ζ ω*(exteriorProduct D S T A a b F G ζ*
        ∏ j,compactArm D p (T j) (armProduct D S T A a b F j ζ) ω) ∂physicalLaw D := by
  rw [S.trialFork_namedEval D ht p (indexedForest T) _ hc hN]
  exact (integral_congr_ae (.of_forall (compatible_product_read D S p T hN A a b F G E hG hE hA hOff))).trans
    (trialFork_indexed_read D S p T (exteriorProduct D S T A a b F G) (armProduct D S T A a b F))

theorem offFork_namedEval_product (ht : 0 < D.ρ) (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (hc : clockOrdered 0 (shapeOf (S.plug (.fork p (indexedForest T)))).1
      (shapeOf (S.plug (.fork p (indexedForest T)))).2)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (E : Finset X)
    (hG : ∀ u v : X → Configuration D.N,(∀ x∈E,u x=v x) → G u=G v)
    (hE : ∀ x∈E,x∈S.labels)
    (hA : ∀ i∈A,a i∈(S.plug (.fork p (indexedForest T))).labels ∧ b i∈(S.plug (.fork p (indexedForest T))).labels)
    (hOff : ∀ i∈A,(S.plug (.fork p (indexedForest T))).sharedLevel (a i) (b i)≠p) :
    (S.plug (.fork p (indexedForest T))).namedEval (trialCompleted D ht) D.profile.val D.s
      (fun w => G w*∏ i ∈ A,F i (w (a i)) (w (b i))) =
      ∫ ω,∑ ζ,trialSideMass D S ζ ω*(exteriorProduct D S T A a b F G ζ*
        ∏ j,compactArm D p (T j) (armProduct D S T A a b F j ζ) ω) ∂physicalLaw D :=
  compatible_namedEval_product D ht S p T hN hc A a b F G E hG hE hA (compatible_of_away hN hOff)

end
end SKSharp.Heat.Cubic
