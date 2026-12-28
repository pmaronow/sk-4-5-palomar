module
public import HeatCubicGroup
public import HeatCubicProductChange

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {I X : Type} {k : ℕ} (D : Trial)

def usedChildren (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X) : Finset (Fin k) :=
  Finset.univ.filter (fun j => ∃ i∈A,pairChild T (a i) (b i)=some j)

theorem usedChildren_card (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X) :
    (usedChildren T A a b).card≤A.card := by
  let B := usedChildren T A a b
  have hex (j : B) : ∃ i∈A,pairChild T (a i) (b i)=some j.val := (Finset.mem_filter.mp j.property).2
  let h (j : B) : A := ⟨(hex j).choose,(hex j).choose_spec.1⟩
  have hh (j : B) : pairChild T (a (h j).val) (b (h j).val)=some j.val := (hex j).choose_spec.2
  have hi : Function.Injective h := by
    intro i j hij
    have H := (hh i).symm.trans ((congrArg (fun z : A => pairChild T (a z.val) (b z.val)) hij).trans (hh j))
    exact Subtype.ext (Option.some_inj.mp H)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective h hi

theorem armProjection_one (p : Level) (T : CompactTree X) (ω : Sample D) :
    compactArm D p T (fun _ => 1) ω=1 := by
  let _ := trialTreeKernel_markov D p (shapeOf T).1 (shapeOf T).2
  simp only [armProjection,integral_const,probReal_univ,one_smul]

theorem product_armProjection_used (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (ζ : SideOutcome D.N S) (ω : Sample D) :
    (∏ j,compactArm D p (T j) (armProduct D S T A a b F j ζ) ω) =
      ∏ j ∈ usedChildren T A a b,compactArm D p (T j) (armProduct D S T A a b F j ζ) ω := by
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have h (i : I) (hi : i∈A) : pairChild T (a i) (b i)≠some j :=
    fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,h⟩)
  have H : armProduct D S T A a b F j ζ=(fun _ => 1) :=
    funext (armProduct_eq_one D S T A a b F j h ζ)
  rw [H,armProjection_one]

theorem trialFork_indexed_change_summand (S : Spine X) {a p p' : Level} (hS : S.ordered a)
    (hp : S.cut a≤p) (hpp : p≤p') (T : Fin k → CompactTree X)
    (hT : ∀ i,clockOrdered p (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hT' : ∀ i,clockOrdered p' (shapeOf (T i)).1 (shapeOf (T i)).2)
    (F : ∀ i,ForkChild D (T i) → ℝ) (B : Finset (Fin k)) (ζ : SideOutcome D.N S) (H : ℝ) :
    let V (i : Fin k) := compactArm D p' (T i) (F i)
    let U (i : Fin k) := compactArm D p (T i) (F i)
    let W (ω : Sample D) := trialSideMass D S ζ ω*H
    (∫ ω,W ω*((∏ i ∈ B,V i ω)-(∏ i ∈ B,U i ω)) ∂physicalLaw D) =
      ∑ J ∈ B.powerset with 2≤J.card,∫ ω,W ω*incrementProduct B J V U ω ∂physicalLaw D := by
  have hw := sideWeighted_memLp D S ζ p a hS hp H
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  exact conditional_product_change (mΩ := Prod.instMeasurableSpace) (m := brownianPast D p) (P := physicalLaw D)
    (vectorSpinPast_le _ _) B _ _ _ (fun i => armProjection_memLp D p' _ _ (F i))
    (fun i => armProjection_memLp D p _ _ (F i)) hw.1 hw.2
    (fun i => (armProjection_adapted D p _ _ (F i)).stronglyMeasurable)
    (fun i => armProjection_condExp_between D hpp _ _ (hT i) (hT' i) (F i))

end
end SKSharp.Heat.Cubic
