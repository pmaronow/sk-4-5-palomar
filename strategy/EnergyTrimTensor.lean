module
public import EnergyTrimClock
public import EnergySpineTensor
public import ShortThermalTensorPrune

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type} {n : ℕ}

private theorem filter_leaf_payoff (keep : X → Prop) (F : X → Configuration n → ℝ)
    (hF : ∀ x, ¬keep x → ∀ σ, F x σ = 1) (A : Multiset X) (σ : Configuration n) :
    (A.map (fun x => F x σ)).prod = ((A.filter keep).map (fun x => F x σ)).prod := by
  have hnot : ((A.filter fun x => ¬keep x).map (fun x => F x σ)).prod = 1 := by
    rw [show (A.filter fun x => ¬keep x).map (fun x => F x σ) =
      (A.filter fun x => ¬keep x).map (fun _ => (1:ℝ)) from
        Multiset.map_congr rfl fun x hx => hF x (Multiset.mem_filter.mp hx).2 σ,
      Multiset.prod_map_one]
  nth_rw 1 [← Multiset.filter_add_not keep A]
  rw [Multiset.map_add, Multiset.prod_add,hnot,mul_one]

mutual
  theorem conditionalTensor_trim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (keep : X → Prop) (F : X → Configuration n → ℝ)
      (hF : ∀ x, ¬keep x → ∀ σ, F x σ = 1)
      (a : ClockLevel) (T : CompactTree X) (hT : T.forward a) (z : AnisotropicObservationState n) :
      conditionalTensor D μ F a T z =
        (T.trimKeep keep).elim 1 (fun U => conditionalTensor D μ F a U z) := by
    cases T with
    | leaf A =>
      have he (σ : Configuration n) :
          (A.map (fun x => F x σ)).prod = ((A.filter keep).map (fun x => F x σ)).prod :=
        filter_leaf_payoff keep F hF A σ
      rw [conditionalTensor, CompactTree.trimKeep]
      simp only [he]
      split_ifs with hA
      · simp only [Option.elim, hA, Multiset.map_zero, Multiset.prod_zero,
          Thermal.terminalRead, integral_const, probReal_univ, one_smul]
      · rfl
    | fork q P =>
      change a ≤ q ∧ P.forward q at hT
      rw [conditionalTensor, CompactTree.trimKeep]
      dsimp only
      have he :
          (∫ y, conditionalForestTensor D μ F q P y ∂anisotropicObservationTransition D μ a q z) =
          ∫ y, conditionalForestTensor D μ F q (P.trimKeep keep) y ∂anisotropicObservationTransition D μ a q z :=
        integral_congr_ae (.of_forall (conditionalForestTensor_trim D μ keep F hF q P hT.2))
      rw [he]
      have hP := CompactForest.trimKeep_forward keep q P hT.2
      cases h : P.trimKeep keep with
      | nil =>
        simp only [conditionalForestTensor, Option.elim, integral_const, probReal_univ, one_smul]
      | cons U R =>
        rw [h] at hP
        cases R with
        | nil =>
          change conditionalTensor D μ F a (.fork q (.cons U .nil)) z = conditionalTensor D μ F a U z
          cases U with
          | leaf A => exact conditionalTensor_unaryLeaf D μ F hT.1 A z
          | fork u R =>
            have hqu : q ≤ u := hP.1.1
            obtain ⟨hm,C,_,hb⟩ := conditionalForestTensor_data D μ F u R
            have hi : Integrable (conditionalForestTensor D μ F u R) (anisotropicObservationTransition D μ a u z) :=
              Integrable.of_bound hm.aestronglyMeasurable C (.of_forall hb)
            exact conditionalTensor_unaryFork D μ F hT.1 hqu R z hi
        | cons V R => rfl
  theorem conditionalForestTensor_trim (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (keep : X → Prop) (F : X → Configuration n → ℝ)
      (hF : ∀ x, ¬keep x → ∀ σ, F x σ = 1)
      (a : ClockLevel) (P : CompactForest X) (hP : P.forward a) (z : AnisotropicObservationState n) :
      conditionalForestTensor D μ F a P z = conditionalForestTensor D μ F a (P.trimKeep keep) z := by
    cases P with
    | nil => rfl
    | cons T P =>
      change T.forward a ∧ P.forward a at hP
      rw [conditionalForestTensor]
      dsimp only
      rw [conditionalTensor_trim D μ keep F hF a T hP.1,
        conditionalForestTensor_trim D μ keep F hF a P hP.2, CompactForest.trimKeep]
      cases h : T.trimKeep keep with
      | none => simp only [Option.elim, one_mul]
      | some U => rfl
end

end
end SKSharp.Heat
