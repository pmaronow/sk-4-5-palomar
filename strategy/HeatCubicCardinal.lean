module
public import HeatCubicPanelPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactTree

variable {I X : Type} {k : ℕ}

theorem armPairSet_partition_card (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X) :
    (exteriorPairSet T A a b).card+∑ j ∈ usedChildren T A a b,(armPairSet T A a b j).card=A.card := by
  have h := Finset.sum_fiberwise A (fun i => pairChild T (a i) (b i)) (fun _ => (1:ℕ))
  rw [Fintype.sum_option] at h
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.mul_one] at h
  unfold exteriorPairSet armPairSet
  refine Eq.trans (congrArg (_ + ·) ?_) h
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi h
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,h⟩)

theorem armPairSet_card_pos (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    {j : Fin k} (hj : j∈usedChildren T A a b) : 0<(armPairSet T A a b j).card :=
  Finset.card_pos.mpr (armPairSet_nonempty T A a b hj)

theorem remainingIncrementCap_three {B K : Finset I} (hK : K⊆B)
    {i j : I} (hi : i∈K) (hj : j∈K) (hne : i≠j) (d : I→ℕ) {e : ℕ}
    (hSum : e+(∑ a ∈ B,d a)=3) (hD : ∀ a∈B,0<d a)
    {b : ℝ} (hb : 0≤b) :
    b^e*remainingIncrementCap B K i j b d≤2*b^(3-d i-d j) ∧ d i+d j≤3 := by
  have hj' : j∈K.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  have h₁ := Finset.sum_erase_add K d hi
  have h₂ := Finset.sum_erase_add (K.erase i) d hj'
  have h₃ : (∑ a ∈ B\K,d a)+(∑ a ∈ K,d a)=∑ a ∈ B,d a := Finset.sum_sdiff hK
  have hE : e+((∑ a ∈ (K.erase i).erase j,d a)+(∑ a ∈ B\K,d a))=3-d i-d j := by omega
  have hCard : B.card≤∑ a ∈ B,d a := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.mul_one,Nat.cast_id] using
      (Finset.sum_le_sum (f := fun _ => (1:ℕ)) (fun a ha => hD a ha))
  have hCardK : K.card≤B.card := Finset.card_le_card hK
  have hSize : ((K.erase i).erase j).card≤1 := by
    rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]
    omega
  refine ⟨?_,by omega⟩
  calc
    _ = (2:ℝ)^((K.erase i).erase j).card * b^(3-d i-d j) := by
      unfold remainingIncrementCap
      rw [←hE,pow_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hSize)

end
end SKSharp.Heat.Cubic
