module
public import UQMixedPair
public import EnergyForestTrialMarginal
public import HeatTwoProjection
public import HeatCubicSide

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat CompactShape CompactTree Spine Cubic
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Type}

def exteriorDeparture (a : Level) : Spine X → X → Level
  | .hole, _ => a
  | .fork z l S r, x => if x ∈ forestLabels l ∨ x ∈ forestLabels r then z
      else exteriorDeparture z S x

theorem exteriorDeparture_le_cut (S : Spine X) {a : Level} (hS : S.ordered a) (x : X) :
    exteriorDeparture a S x ≤ S.cut a := by
  induction S generalizing a with
  | hole => exact le_rfl
  | fork z l S r ih =>
    change exteriorDeparture a (.fork z l S r) x ≤ S.cut z
    rw [exteriorDeparture]
    split
    · exact S.le_cut hS.2
    · exact ih hS.2

private theorem side_forest_labels (t : CompactForest X) :
    forestShapeLabels (forestShapeOf t).1 = forestLabels t := by
  rw [← labels_realizeForest _ (forestShapeOf t).2,realize_forestShapeOf]

private theorem sideKernel_fork_apply (D : Trial) (z : Level) (l r : CompactForest X)
    (S : Spine X) (ω : Sample D) :
    (.fork z l S r : Spine X).trialSideKernel D ω =
      (trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2 ω).prod
        ((trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2 ω).prod (S.trialSideKernel D ω)) := by
  let L := trialPathForest D z (forestShapeOf l).1 (forestShapeOf l).2
  let R := trialPathForest D z (forestShapeOf r).1 (forestShapeOf r).2
  let J := S.trialSideKernel D
  let _ : IsMarkovKernel L := trialPathForest_markov D z _ _
  let _ : IsMarkovKernel R := trialPathForest_markov D z _ _
  let _ : IsMarkovKernel J := S.trialSideKernel_markov D
  change (L ×ₖ (R ×ₖ J)) ω = (L ω).prod ((R ω).prod (J ω))
  rw [Kernel.prod_apply,Kernel.prod_apply]

theorem trialSideKernel_map_exterior (D : Trial) (hρ : 0 < D.ρ)
    (S : Spine X) (hS : S.sideOrdered) (a : Level) (x : X) (hx : S.labels.count x = 1) :
    ∀ᵐ ω ∂Path.law D,
      (S.trialSideKernel D ω).map (fun ζ => sideSpin D S ζ x) =
        Path.draw D (exteriorDeparture a S x) ω := by
  induction S generalizing a with
  | hole => simp [Spine.labels] at hx
  | fork z l S r ih =>
    let A := (forestShapeOf l).1
    let B := (forestShapeOf r).1
    let L := trialPathForest D z A (forestShapeOf l).2
    let R := trialPathForest D z B (forestShapeOf r).2
    let J := S.trialSideKernel D
    let T : Spine X := .fork z l S r
    let f : SideOutcome D.N T → Configuration D.N := fun ζ => sideSpin D T ζ x
    let fL := forestReadName (Configuration D.N) A x
    let fR := forestReadName (Configuration D.N) B x
    let fJ : SideOutcome D.N S → Configuration D.N := fun ζ => sideSpin D S ζ x
    let _ := forestOutcomeSingleton (S := Configuration D.N) A
    let _ := forestOutcomeSingleton (S := Configuration D.N) B
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    let _ := forestOutcomeSingleton (S := Configuration D.N) T.sideShape
    let _ : IsMarkovKernel L := trialPathForest_markov D z _ _
    let _ : IsMarkovKernel R := trialPathForest_markov D z _ _
    let _ : IsMarkovKernel J := S.trialSideKernel_markov D
    have hA : forestShapeLabels A = forestLabels l := side_forest_labels l
    have hB : forestShapeLabels B = forestLabels r := side_forest_labels r
    have hcnt : (forestShapeLabels A).count x + (forestShapeLabels B).count x + S.labels.count x = 1 := by
      simp only [hA,hB,Spine.labels,count_add] at hx ⊢
      omega
    have ht : (shapeLabels (.fork T.sideShape)).count x ≤ 1 := by
      rw [shapeLabels,T.sideShape_labels]
      exact hx.le
    have hp (ω : Path.Point D) : T.trialSideKernel D ω = (L ω).prod ((R ω).prod (J ω)) :=
      sideKernel_fork_apply D z l r S ω
    by_cases hl : x ∈ forestLabels l
    · have hxL : (forestShapeLabels A).count x = 1 := by
        have h := count_pos.mpr (hA ▸ hl : x ∈ forestShapeLabels A)
        omega
      have he : f = fL ∘ (Prod.fst : SideOutcome D.N T → ForestOutcome (Configuration D.N) A) := by
        funext ζ
        obtain ⟨b,hb⟩ := occursForest_exists x A ζ.1 (count_pos.mp (by omega : 0 < (forestShapeLabels A).count x))
        exact (readName_of_occurs (.fork T.sideShape) ζ x ht (.inl hb)).trans
          (readName_of_occurs (.fork A) ζ.1 x hxL.le hb).symm
      filter_upwards [trialPathForest_readName_marginal D hρ z A (forestShapeOf l).2 hS.1 x hxL] with ω hω
      change (T.trialSideKernel D ω).map f = Path.draw D (exteriorDeparture a T x) ω
      rw [hp,he,← Measure.map_map (measurable_of_finite fL) measurable_fst,Measure.map_fst_prod,
        measure_univ,one_smul,show exteriorDeparture a T x = z from ite_eq_left (Or.inl hl)]
      exact hω
    · by_cases hr : x ∈ forestLabels r
      · have hxR : (forestShapeLabels B).count x = 1 := by
          have h := count_pos.mpr (hB ▸ hr : x ∈ forestShapeLabels B)
          omega
        have he : f = (fR ∘ Prod.fst) ∘ (Prod.snd :
            SideOutcome D.N T → ForestOutcome (Configuration D.N) B × SideOutcome D.N S) := by
          funext ζ
          obtain ⟨b,hb⟩ := occursForest_exists x B ζ.2.1 (count_pos.mp (by omega : 0 < (forestShapeLabels B).count x))
          exact (readName_of_occurs (.fork T.sideShape) ζ x ht (.inr (.inl hb))).trans
            (readName_of_occurs (.fork B) ζ.2.1 x hxR.le hb).symm
        filter_upwards [trialPathForest_readName_marginal D hρ z B (forestShapeOf r).2 hS.2.1 x hxR] with ω hω
        change (T.trialSideKernel D ω).map f = Path.draw D (exteriorDeparture a T x) ω
        rw [hp,he,← Measure.map_map ((measurable_of_finite fR).comp measurable_fst) measurable_snd,
          Measure.map_snd_prod,measure_univ,one_smul,← Measure.map_map (measurable_of_finite fR) measurable_fst,
          Measure.map_fst_prod,measure_univ,one_smul,show exteriorDeparture a T x = z from ite_eq_left (Or.inr hr)]
        exact hω
      · have hxL : (forestShapeLabels A).count x = 0 := count_eq_zero_of_notMem (by rwa [hA])
        have hxR : (forestShapeLabels B).count x = 0 := count_eq_zero_of_notMem (by rwa [hB])
        have hxJ : S.labels.count x = 1 := by omega
        have he : f = (fJ ∘ Prod.snd) ∘ (Prod.snd :
            SideOutcome D.N T → ForestOutcome (Configuration D.N) B × SideOutcome D.N S) := by
          funext ζ
          have hmem : x ∈ forestShapeLabels S.sideShape := by
            rw [S.sideShape_labels]
            exact count_pos.mp (by omega)
          obtain ⟨b,hb⟩ := occursForest_exists x S.sideShape ζ.2.2 hmem
          have htJ : (shapeLabels (.fork S.sideShape)).count x ≤ 1 := by
            rw [shapeLabels,S.sideShape_labels,hxJ]
          exact (readName_of_occurs (.fork T.sideShape) ζ x ht (.inr (.inr hb))).trans
            (readName_of_occurs (.fork S.sideShape) ζ.2.2 x htJ hb).symm
        filter_upwards [ih hS.2.2 z hxJ] with ω hω
        change (T.trialSideKernel D ω).map f = Path.draw D (exteriorDeparture a T x) ω
        rw [hp,he,← Measure.map_map ((measurable_of_finite fJ).comp measurable_snd) measurable_snd,
          Measure.map_snd_prod,measure_univ,one_smul,← Measure.map_map (measurable_of_finite fJ) measurable_snd,
          Measure.map_snd_prod,measure_univ,one_smul,show exteriorDeparture a T x = exteriorDeparture z S x from
            ite_eq_right (not_or.mpr ⟨hl,hr⟩)]
        exact hω

end
end SKSharp.UpperFlank
