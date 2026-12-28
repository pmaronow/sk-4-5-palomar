module
public import WeakClock
public import ShortThermalPrefixArms

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem prefixRootArm_dropLaterGate (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (H : NativeMarkedSample D → ℝ) (w : CompactWeights) {p : Level} (hp : p < 1) (i : Fin 4) :
    (CompactTree.run w p [4,5] (originalArm i) fun U =>
      laterSplitTest p 4 5 (fun _ => 1) (clippedPrefixCharge D h ht p H)
        (indexedFork p (Function.update originalArm i U))) =
    CompactTree.run w p [4,5] (originalArm i) (fun U =>
      clippedPrefixCharge D h ht p H (indexedFork p (Function.update originalArm i U))) := by
  apply runTwoTwig_congr_after_labels
  intro U hU hUL
  have hL : (indexedFork p (Function.update originalArm i U)).sharedLevel 4 5 = U.sharedLevel 4 5 := by
    rw [sharedLevel_indexedFork_of_same p 4 5 _ i]
    · rw [Function.update_self]
    · rw [Function.update_self,hUL]
      simp
    · intro j hj hbad
      rw [Function.update_of_ne hj] at hbad
      have hj' : (Fin.castLE (by decide : 4 ≤ 6) j) ≠ (4:Fin 6) :=
        fun he => j.isLt.ne (congrArg Fin.val he)
      exact hj' (by simpa [originalArm,CompactTree.twig,CompactTree.labels,eq_comm] using hbad.1)
  let T := indexedFork p (Function.update originalArm i U)
  have hu : p < T.sharedLevel 4 5 := hL.symm ▸ U.forksAfter_sharedLevel_gt p hp 4 5 hU
  change laterSplitTest p 4 5 (fun _ => 1) (clippedPrefixCharge D h ht p H) T =
    clippedPrefixCharge D h ht p H T
  by_cases hs : T.shareLeaf 4 5
  · simp [laterSplitTest,clippedPrefixCharge,hs]
  · simp [laterSplitTest,hs,hu]

theorem run_current_later_weighted (D : Trial) (h : WeakClock D)
    (ht : 0 < D.ρ) (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    CompactTree.run (.ofFree D.s (freeMeasure D)) p [4,5] (observedFour p)
      (laterSplitTest p 4 5 (fun _ => 1) (clippedPrefixCharge D h ht p (H ∘ standardSKMarkedCompression))) =
        thermalLaterWeighted D p H := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let K := H ∘ standardSKMarkedCompression
  let F := clippedPrefixCharge D h ht p K
  have hK : Measurable K := (hH.mono (vectorSpinPast_le _ _) le_rfl).comp measurable_standardSKMarkedCompression
  have hKb : ∀ᵐ z ∂trialNativeLaw D ht, ‖K z‖ ≤ C := by
    have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
      ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
    exact hMP.quasiMeasurePreserving.ae hHb
  have hx (i : Fin 4) : (4:Fin 6) ∉ (originalArm i).labels := by
    fin_cases i <;> decide
  have hy (i : Fin 4) : (5:Fin 6) ∉ (originalArm i).labels := by
    fin_cases i <;> decide
  rw [observedFour,run_later_indexed_from_fork w p originalArm (by decide : (4:Fin 6) ≠ 5) hx hy F
    (fun U hU => clippedPrefixExtra_zero D h ht p K U hU)]
  dsimp only [F]
  simp_rw [prefixRootArm_dropLaterGate D h ht K w hp]
  have hz (i : Fin 4) (hi₀ : i ≠ 0) (hi₃ : i ≠ 3) :
      (CompactTree.run w p [4,5] (originalArm i) fun U =>
        F (indexedFork p (Function.update originalArm i U))) = 0 := by
    calc
      _ = CompactTree.run w p [4,5] (originalArm i) (fun _ => 0) := by
        apply CompactTree.run_labels
        intro U hU
        apply clippedPrefixInactive_zero D h ht p K i hi₀ hi₃ U
        change U.labels = 5 ::ₘ 4 ::ₘ (originalArm i).labels
        change U.labels = (4 ::ₘ 5 ::ₘ (0 : Multiset FourNames)) + (originalArm i).labels at hU
        rwa [Multiset.cons_add,Multiset.cons_add,zero_add,Multiset.cons_swap 4 5] at hU
      _ = _ := by simpa only [zero_mul] using Sites.run_mul w p [4,5] (originalArm i) 0 (fun _ => 1)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (CompactTree.run w p [4,5] (originalArm 0) fun U => F (indexedFork p (Function.update originalArm 0 U))) +
    ((CompactTree.run w p [4,5] (originalArm 1) fun U => F (indexedFork p (Function.update originalArm 1 U))) +
      ((CompactTree.run w p [4,5] (originalArm 2) fun U => F (indexedFork p (Function.update originalArm 2 U))) +
        ((CompactTree.run w p [4,5] (originalArm 3) fun U => F (indexedFork p (Function.update originalArm 3 U))) + 0))) = _
  rw [hz (1:Fin 4) (by decide) (by decide),hz (2:Fin 4) (by decide) (by decide)]
  simp only [add_zero,zero_add]
  have hr :
      (CompactTree.run w p [4,5] (originalArm 3) fun U => F (indexedFork p (Function.update originalArm 3 U))) =
        -CompactTree.run w p [4,5] (originalArm 0) (clippedPrefixOther D h ht p K) := by
    have he :
        CompactTree.run w p [4,5] (originalArm 3) (fun U => F (indexedFork p (Function.update originalArm 3 U))) =
          CompactTree.run w p [4,5] (originalArm 0) (fun U =>
            F (indexedFork p (Function.update originalArm 3 (U.rename activeExchange)))) := by
      exact CompactTree.run_rename activeExchange w p [4,5] (originalArm 0) _
    rw [he]
    calc
      _ = CompactTree.run w p [4,5] (originalArm 0) (fun U => -(clippedPrefixOther D h ht p K U)) := by
        apply CompactTree.run_labels
        intro U hU
        have hNodup : (activeArm p U).labels.Nodup := by
          change (U.labels + (((1:Fin 6) ::ₘ 0) + (((2:Fin 6) ::ₘ 0) + (((3:Fin 6) ::ₘ 0) + 0)))).Nodup
          rw [hU]
          decide
        exact clippedPrefixOther_eq D h ht p K U hNodup
      _ = _ := by
        simpa only [neg_one_mul] using Sites.run_mul w p [4,5] (originalArm 0) (-1) (clippedPrefixOther D h ht p K)
  rw [hr]
  change CompactTree.run w p [4,5] (originalArm 0) (fun U => F (activeArm p U)) -
      CompactTree.run w p [4,5] (originalArm 0) (clippedPrefixOther D h ht p K) = _
  rw [← (admissible_activeArm (clippedPrefixCharge_admissible D h ht p K hK hC hKb) p).run_sub
    (clippedPrefixOther_admissible D h ht p K hK hC hKb) D.s ν]
  change CompactTree.run w p [4,5] (originalArm 0)
    (fun U => clippedPrefixCharge D h ht p K (activeArm p U)-clippedPrefixOther D h ht p K U) = _
  rw [show (fun U => clippedPrefixCharge D h ht p K (activeArm p U)-clippedPrefixOther D h ht p K U) =
    clippedPrefixLaterDifference D h ht p K from funext (clippedPrefixLaterDifference_sub D h ht p K)]
  exact clippedPrefixLaterDifference_run D h ht νnoAtom p hH hC hHb

end
end SKSharp.Thermal
