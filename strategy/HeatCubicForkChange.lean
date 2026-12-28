module
public import HeatCubicFork

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

def separatedThree (p : Level) (A B C : CompactTree X) (F : ForkChild D A → ℝ)
    (G : ForkChild D B → ℝ) (K : ForkChild D C → ℝ) : Fin 3 → Sample D → ℝ :=
  ![compactArm D p A F,compactArm D p B G,compactArm D p C K]

def secondIncrementTerms {Ω : Type*} (F G : Fin 3 → Ω → ℝ) (ω : Ω) : ℝ :=
  (F 0 ω-G 0 ω)*(F 1 ω-G 1 ω)*F 2 ω+
    (F 0 ω-G 0 ω)*(F 2 ω-G 2 ω)*G 1 ω+
    (F 1 ω-G 1 ω)*(F 2 ω-G 2 ω)*G 0 ω

set_option maxHeartbeats 1000000 in
theorem separatedThree_change {p p' : Level} (hpp : p≤p') (A B C : CompactTree X)
    (hA : clockOrdered p (shapeOf A).1 (shapeOf A).2) (hA' : clockOrdered p' (shapeOf A).1 (shapeOf A).2)
    (hB : clockOrdered p (shapeOf B).1 (shapeOf B).2) (hB' : clockOrdered p' (shapeOf B).1 (shapeOf B).2)
    (hC : clockOrdered p (shapeOf C).1 (shapeOf C).2) (hC' : clockOrdered p' (shapeOf C).1 (shapeOf C).2)
    (F : ForkChild D A → ℝ) (G : ForkChild D B → ℝ) (K : ForkChild D C → ℝ)
    (W : Sample D → ℝ) (hW : StronglyMeasurable[brownianPast D p] W) (hWb : MemLp W ⊤ (physicalLaw D)) :
    let V := separatedThree D p' A B C F G K
    let U := separatedThree D p A B C F G K
    (∫ ω,W ω*(V 0 ω*V 1 ω*V 2 ω-U 0 ω*U 1 ω*U 2 ω) ∂physicalLaw D) =
      ∫ ω,W ω*secondIncrementTerms V U ω ∂physicalLaw D := by
  intro V U
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hm : brownianPast D p ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hLp (q : Level) (i : Fin 3) : MemLp (separatedThree D q A B C F G K i) ⊤ (physicalLaw D) := by
    fin_cases i
    · exact armProjection_memLp D q _ _ F
    · exact armProjection_memLp D q _ _ G
    · exact armProjection_memLp D q _ _ K
  have hU : ∀ i, StronglyMeasurable[brownianPast D p] (U i) := by
    intro i
    fin_cases i
    · exact (armProjection_adapted D p _ _ F).stronglyMeasurable
    · exact (armProjection_adapted D p _ _ G).stronglyMeasurable
    · exact (armProjection_adapted D p _ _ K).stronglyMeasurable
  have hTower (i : Fin 3) : (physicalLaw D)[V i | brownianPast D p]=ᵐ[physicalLaw D] U i := by
    fin_cases i
    · exact armProjection_condExp_between D hpp _ _ hA hA' F
    · exact armProjection_condExp_between D hpp _ _ hB hB' G
    · exact armProjection_condExp_between D hpp _ _ hC hC' K
  exact conditional_triple_change (mΩ := Prod.instMeasurableSpace) (m := brownianPast D p) (P := physicalLaw D)
    hm V U W (hLp p') (hLp p) hW hWb hU hTower

theorem sideWeighted_memLp (S : Spine X) (ζ : SideOutcome D.N S) (p a : Level) (hS : S.ordered a) (hp : S.cut a≤p)
    (H : ℝ) :
    let W (ω : Sample D) := trialSideMass D S ζ ω*H
    StronglyMeasurable[brownianPast D p] W ∧ MemLp W ⊤ (physicalLaw D) := by
  let W (ω : Sample D) := trialSideMass D S ζ ω*H
  have hW : StronglyMeasurable[brownianPast D p] W := ((trialSideMass_adapted D p S a hS hp ζ).mul_const H).stronglyMeasurable
  refine ⟨hW,MemLp.of_bound (hW.mono (vectorSpinPast_le _ _)).aestronglyMeasurable ‖H‖ (.of_forall fun ω => ?_)⟩
  change ‖trialSideMass D S ζ ω*H‖≤‖H‖
  rw [norm_mul,Real.norm_of_nonneg (trialSideMass_nonneg D S ζ ω)]
  exact (mul_le_mul_of_nonneg_right (trialSideMass_le_one D S ζ ω) (norm_nonneg _)).trans_eq (one_mul _)

theorem trialForkThree_change_summand (S : Spine X) {a p p' : Level} (hS : S.ordered a)
    (hp : S.cut a≤p) (hpp : p≤p') (A B C : CompactTree X)
    (hA : clockOrdered p (shapeOf A).1 (shapeOf A).2) (hA' : clockOrdered p' (shapeOf A).1 (shapeOf A).2)
    (hB : clockOrdered p (shapeOf B).1 (shapeOf B).2) (hB' : clockOrdered p' (shapeOf B).1 (shapeOf B).2)
    (hC : clockOrdered p (shapeOf C).1 (shapeOf C).2) (hC' : clockOrdered p' (shapeOf C).1 (shapeOf C).2)
    (F : ForkChild D A → ℝ) (G : ForkChild D B → ℝ) (K : ForkChild D C → ℝ)
    (ζ : SideOutcome D.N S) (H : ℝ) :
    let V := separatedThree D p' A B C F G K
    let U := separatedThree D p A B C F G K
    let W (ω : Sample D) := trialSideMass D S ζ ω*H
    (∫ ω,W ω*(V 0 ω*V 1 ω*V 2 ω-U 0 ω*U 1 ω*U 2 ω) ∂physicalLaw D) =
      ∫ ω,W ω*secondIncrementTerms V U ω ∂physicalLaw D := by
  have h := sideWeighted_memLp D S ζ p a hS hp H
  exact separatedThree_change D hpp A B C hA hA' hB hB' hC hC' F G K _ h.1 h.2

end
end SKSharp.Heat.Cubic
