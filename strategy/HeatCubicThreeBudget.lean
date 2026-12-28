module
public import HeatCubicFrozen

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic
open SKSharp.Heat.Placement MarkedNames Cavity

variable {O : Type} (D : Trial) {k : ℕ}

def frozenReplicaTotal (V : CompactTree (Name O)) (A : Labels) (σ : Times) (m : ℕ) : ℝ :=
  ∑ i ∈ A,frozenReplicaCharge D V σ m i

theorem frozenReplicaTotal_nonneg (V : CompactTree (Name O)) (A : Labels) (σ : Times) (m : ℕ) :
    0≤frozenReplicaTotal D V A σ m := Finset.sum_nonneg fun i _ => frozenReplicaCharge_nonneg D V σ m i

theorem frozenArmCharge_le_total (V : CompactTree (Name O)) (T : Fin k → CompactTree (Name O))
    (A : Labels) (σ : Times) (j : Fin k) :
    frozenArmCharge D V T A σ j ≤
      frozenReplicaTotal D V A σ (armPairSet T A (fun i => mark i false) (fun i => mark i true) j).card :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => frozenReplicaCharge_nonneg D V σ _ i)

set_option maxHeartbeats 1900000 in
theorem panelMovementBudget_three (V : CompactTree (Name O)) (T : Fin k → CompactTree (Name O))
    (A : Labels) (hA : A.card=3) (σ τ : Times) (hτ : τ 1=1)
    (hAgree : ∀ i∈A,τ (V.sharedLevel (mark i false) (mark i true))=σ (V.sharedLevel (mark i false) (mark i true)))
    {C b h : ℝ} (hC : 0≤C) (hb : 0≤b) (hh : 0≤h) :
    panelMovementBudget D (V.retimeClocks τ) (fun j => (T j).retimeClocks σ) A C b h ≤
      16*C*h*(b*frozenReplicaTotal D V A σ 1+
        Real.sqrt (frozenReplicaTotal D V A σ 1)*Real.sqrt (frozenReplicaTotal D V A σ 2)) := by
  let T' := fun j => (T j).retimeClocks σ
  let left (i : ℕ) : Name O := mark i false
  let right (i : ℕ) : Name O := mark i true
  let J := usedChildren T' A left right
  let L := J.powerset.filter (fun K => 2≤K.card)
  let Q (K : Finset (Fin k)) := panelSubsetBudget D (V.retimeClocks τ) T' A K C b h
  let E (m : ℕ) := frozenReplicaTotal D V A σ m
  let d (j : Fin k) := (armPairSet T' A left right j).card
  let e := (exteriorPairSet T' A left right).card
  let P := 2*C*h*(b*E 1+Real.sqrt (E 1)*Real.sqrt (E 2))
  have hE (m : ℕ) : 0≤E m := frozenReplicaTotal_nonneg D V A σ m
  have hP : 0≤P := by unfold P; positivity [hE 1,hE 2]
  have hSum : e+(∑ j ∈ J,d j)=3 := (armPairSet_partition_card T' A left right).trans hA
  have hD : ∀ j∈J,0<d j := fun j hj => armPairSet_card_pos T' A left right hj
  have hArm (j : Fin k) : panelArmCharge D (V.retimeClocks τ) T' A j≤E (d j) := by
    rw [panelArmCharge_eq_frozen D V T A σ τ hτ j hAgree]
    change frozenArmCharge D V T A σ j≤
      frozenReplicaTotal D V A σ (armPairSet (fun i => (T i).retimeClocks σ) A left right j).card
    rw [armPairSet_retime]
    exact frozenArmCharge_le_total D V T A σ j
  have hLocal (K : Finset (Fin k)) (hK : K∈L) : Q K≤P := by
    obtain ⟨hSub,hCard⟩ := Finset.mem_filter.mp hK
    let ij := twoChanges K hCard
    obtain ⟨hi,hj,hne⟩ := twoChanges_spec K hCard
    have hSub : K⊆J := Finset.mem_powerset.mp hSub
    obtain ⟨hPower,hIJ⟩ := remainingIncrementCap_three hSub hi hj hne d hSum hD hb
    have hi₀ := hD ij.1 (hSub hi)
    have hj₀ := hD ij.2 (hSub hj)
    change d ij.1 + d ij.2 ≤ 3 at hIJ
    have hI := Real.sqrt_le_sqrt (hArm ij.1)
    have hJ := Real.sqrt_le_sqrt (hArm ij.2)
    have hPair : Real.sqrt (panelArmCharge D (V.retimeClocks τ) T' A ij.1)*
        Real.sqrt (panelArmCharge D (V.retimeClocks τ) T' A ij.2)≤Real.sqrt (E (d ij.1))*Real.sqrt (E (d ij.2)) :=
      mul_le_mul hI hJ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hProd : b^(3-d ij.1-d ij.2)*(Real.sqrt (E (d ij.1))*Real.sqrt (E (d ij.2))) ≤
        b*E 1+Real.sqrt (E 1)*Real.sqrt (E 2) := by
      rcases (show (d ij.1=1 ∧ d ij.2=1) ∨ (d ij.1=1 ∧ d ij.2=2) ∨ (d ij.1=2 ∧ d ij.2=1) by omega) with h|h|h
      · rw [h.1,h.2,show (3-1-1:ℕ)=1 by decide,pow_one,←pow_two,Real.sq_sqrt (hE 1)]
        exact le_add_of_nonneg_right (by positivity)
      · rw [h.1,h.2,show (3-1-2:ℕ)=0 by decide,pow_zero,one_mul]
        exact le_add_of_nonneg_left (mul_nonneg hb (hE 1))
      · rw [h.1,h.2,show (3-2-1:ℕ)=0 by decide,pow_zero,one_mul,mul_comm (Real.sqrt (E 2))]
        exact le_add_of_nonneg_left (mul_nonneg hb (hE 1))
    unfold Q panelSubsetBudget
    rw [dite_eq_left hCard]
    change (C*b^e*remainingIncrementCap J K ij.1 ij.2 b d)*h*_ ≤ _
    rw [show C*b^e*remainingIncrementCap J K ij.1 ij.2 b d*h=
      C*h*(b^e*remainingIncrementCap J K ij.1 ij.2 b d) by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hPower (mul_nonneg hC hh)) hPair (by positivity) (by positivity)).trans ?_
    change C*h*(2*b^(3-d ij.1-d ij.2))*(Real.sqrt (E (d ij.1))*Real.sqrt (E (d ij.2))) ≤ P
    rw [show C*h*(2*b^(3-d ij.1-d ij.2))*(Real.sqrt (E (d ij.1))*Real.sqrt (E (d ij.2))) =
      (2*C*h)*(b^(3-d ij.1-d ij.2)*(Real.sqrt (E (d ij.1))*Real.sqrt (E (d ij.2)))) by ring]
    exact mul_le_mul_of_nonneg_left hProd (by positivity)
  have hCardJ : J.card≤3 := (usedChildren_card T' A left right).trans_eq hA
  have hCardL : L.card≤8 := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_powerset]
    exact (Nat.pow_le_pow_right (by decide) hCardJ).trans_eq (by decide)
  change (∑ K ∈ L,Q K)≤_
  refine (Finset.sum_le_sum (fun K hK => hLocal K hK)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (L.card:ℝ)≤8 by exact_mod_cast hCardL) hP).trans_eq (by unfold P; ring)

end
end SKSharp.Heat.Sites
