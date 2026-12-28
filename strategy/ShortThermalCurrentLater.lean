module
public import WeakClock
public import ShortThermalLaterGate
public import ShortThermalLaterBlock
public import ShortThermalClippedSymmetry

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

local infixr:65 " +++ " => CompactForest.append

theorem clippedPhysicalResponse_zero_unhit (D : Trial) (ht : 0 < D.ρ)
    (p : Level) (L M R : CompactForest FourNames)
    (hL : L.rename activeExchange = L) (hM : M.rename activeExchange = M) (hR : R.rename activeExchange = R)
    (hn : (CompactTree.forestLabels (L +++ .cons (.twig 0) (M +++ .cons (.twig 3) R))).Nodup) :
    clippedPhysicalResponse D ht (.fork p (L +++ .cons (.twig 0) (M +++ .cons (.twig 3) R))) = 0 := by
  let T := CompactTree.fork p (L +++ .cons (.twig 0) (M +++ .cons (.twig 3) R))
  have rename_append (A B : CompactForest FourNames) :
      (A.append B).rename activeExchange = (A.rename activeExchange).append (B.rename activeExchange) := by
    induction A using CompactForest.rec (motive_1 := fun _ => True) with
    | leaf => trivial
    | fork => trivial
    | nil => rfl
    | cons _ _ _ ih => simp only [CompactForest.append,CompactForest.rename,ih]
  have h : T.rename activeExchange = .fork p (L +++ .cons (.twig 3) (M +++ .cons (.twig 0) R)) := by
    simp only [T,CompactTree.rename,rename_append,CompactForest.rename,CompactTree.rename_twig,hL,hM,hR]
    rfl
  exact clippedPhysicalResponse_zero_of_exchange D ht T hn (h.symm ▸
    Rearranged.swapArms p L M R (.twig 0) (.twig 3))

theorem rootInactiveCharge_zero (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (i : Fin 4) (hi₀ : i ≠ 0) (hi₃ : i ≠ 3) (U : CompactTree FourNames)
    (hU : U.labels = 5 ::ₘ 4 ::ₘ (Fin.castLE (by decide : 4 ≤ 6) i) ::ₘ 0) :
    clippedSixNameThermalCharge D h ht (indexedFork p (Function.update originalArm i U)) = 0 := by
  have hfix : U.rename activeExchange = U := by
    apply CompactTree.rename_eq_self
    intro k hk
    rw [hU] at hk
    fin_cases i <;> fin_cases k <;> simp_all [activeExchange,Equiv.swap_apply_def]
  unfold clippedSixNameThermalCharge
  have he : clippedPhysicalResponse D ht (indexedFork p (Function.update originalArm i U)) = 0 := by
    fin_cases i
    · exact (hi₀ rfl).elim
    · refine clippedPhysicalResponse_zero_unhit D ht p .nil (.cons U (.cons (.twig 2) .nil)) .nil
        rfl (by simp only [CompactForest.rename,CompactTree.rename_twig,hfix]; rfl) rfl ?_
      simp [CompactTree.forestLabels,CompactForest.append,CompactTree.twig,CompactTree.labels,hU,Multiset.nodup_cons]
    · refine clippedPhysicalResponse_zero_unhit D ht p .nil (.cons (.twig 1) (.cons U .nil)) .nil
        rfl (by simp only [CompactForest.rename,CompactTree.rename_twig,hfix]; rfl) rfl ?_
      simp [CompactTree.forestLabels,CompactForest.append,CompactTree.twig,CompactTree.labels,hU,Multiset.nodup_cons]
    · exact (hi₃ rfl).elim
  rw [he,mul_zero]

theorem rootExtraCharge_zero (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (U : CompactTree FourNames) (hU : U.labels = 5 ::ₘ 4 ::ₘ 0) :
    clippedSixNameThermalCharge D h ht (.fork p (.cons U (indexedForest originalArm))) = 0 := by
  have hfix : U.rename activeExchange = U := by
    apply CompactTree.rename_eq_self
    intro k hk
    rw [hU] at hk
    fin_cases k <;> simp_all [activeExchange,Equiv.swap_apply_def]
  unfold clippedSixNameThermalCharge
  have he : clippedPhysicalResponse D ht (.fork p (.cons U (indexedForest originalArm))) = 0 := by
    refine clippedPhysicalResponse_zero_unhit D ht p (.cons U .nil) (.cons (.twig 1) (.cons (.twig 2) .nil)) .nil
      (by simp only [CompactForest.rename,hfix]) rfl rfl ?_
    simp [CompactTree.forestLabels,CompactForest.append,CompactTree.twig,CompactTree.labels,hU,Multiset.nodup_cons]
  rw [he,mul_zero]

theorem runTwoTwig_congr_after_labels {X : Type} (w : CompactWeights) (p : Level) (old x y : X)
    (F G : CompactTree X → ℝ) (hFG : ∀ U, U.forksAfter p → U.labels = y ::ₘ x ::ₘ old ::ₘ 0 → F U = G U) :
    CompactTree.run w p [x,y] (CompactTree.twig old) F =
      CompactTree.run w p [x,y] (CompactTree.twig old) G := by
  simp only [CompactTree.run]
  apply CompactTree.choose_congr_after_labels w x p p le_rfl (CompactTree.twig old) trivial
  intro T hT hL
  apply CompactTree.choose_congr_after_labels w y p p le_rfl _ hT
  intro U hU hUL
  exact hFG U hU (by rw [hUL,hL]; rfl)

theorem rootArm_dropLaterGate (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (w : CompactWeights) {p : Level} (hp : p < 1) (i : Fin 4) :
    (CompactTree.run w p [4,5] (originalArm i) fun U =>
      laterSplitTest p 4 5 (fun _ => 1) (clippedSixNameThermalCharge D h ht)
        (indexedFork p (Function.update originalArm i U))) =
    CompactTree.run w p [4,5] (originalArm i) (fun U =>
      clippedSixNameThermalCharge D h ht (indexedFork p (Function.update originalArm i U))) := by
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
  change laterSplitTest p 4 5 (fun _ => 1) (clippedSixNameThermalCharge D h ht) T =
    clippedSixNameThermalCharge D h ht T
  by_cases hs : T.shareLeaf 4 5
  · rw [laterSplitTest_eq_zero_of_share _ _ _ _ _ _ hs,clippedSixNameThermalCharge,
      clippedPhysicalResponse_zero D ht T hs,mul_zero]
  · simp [laterSplitTest,hs,hu]

theorem run_current_later (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N)
    (ht : 0 < D.ρ) (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1) :
    CompactTree.run (.ofFree D.s (freeMeasure D)) p [4,5] (observedFour p)
      (laterSplitTest p 4 5 (fun _ => 1) (clippedSixNameThermalCharge D h ht)) =
        thermalLaterRaw D p := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := clippedSixNameThermalCharge D h ht
  have hx (i : Fin 4) : (4:Fin 6) ∉ (originalArm i).labels := by
    fin_cases i <;> decide
  have hy (i : Fin 4) : (5:Fin 6) ∉ (originalArm i).labels := by
    fin_cases i <;> decide
  rw [observedFour,run_later_indexed_from_fork w p originalArm (by decide : (4:Fin 6) ≠ 5) hx hy F
    (fun U hU => rootExtraCharge_zero D h ht p U hU)]
  dsimp only [F]
  simp_rw [rootArm_dropLaterGate D h ht w hp]
  have hz (i : Fin 4) (hi₀ : i ≠ 0) (hi₃ : i ≠ 3) :
      (CompactTree.run w p [4,5] (originalArm i) fun U =>
        F (indexedFork p (Function.update originalArm i U))) = 0 := by
    calc
      _ = CompactTree.run w p [4,5] (originalArm i) (fun _ => 0) := by
        apply CompactTree.run_labels
        intro U hU
        apply rootInactiveCharge_zero D h ht p i hi₀ hi₃ U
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
        -CompactTree.run w p [4,5] (originalArm 0) (clippedOtherArmCharge D h ht p) := by
    have he :
        CompactTree.run w p [4,5] (originalArm 3) (fun U => F (indexedFork p (Function.update originalArm 3 U))) =
          CompactTree.run w p [4,5] (originalArm 0) (fun U =>
            F (indexedFork p (Function.update originalArm 3 (U.rename activeExchange)))) := by
      exact CompactTree.run_rename activeExchange w p [4,5] (originalArm 0) _
    rw [he]
    calc
      _ = CompactTree.run w p [4,5] (originalArm 0) (fun U => -(clippedOtherArmCharge D h ht p U)) := by
        apply CompactTree.run_labels
        intro U hU
        have hNodup : (activeArm p U).labels.Nodup := by
          change (U.labels + (((1:Fin 6) ::ₘ 0) + (((2:Fin 6) ::ₘ 0) + (((3:Fin 6) ::ₘ 0) + 0)))).Nodup
          rw [hU]
          decide
        exact clippedOtherArmCharge_eq D h ht p U hNodup
      _ = _ := by
        simpa only [neg_one_mul] using Sites.run_mul w p [4,5] (originalArm 0) (-1) (clippedOtherArmCharge D h ht p)
  rw [hr]
  change CompactTree.run w p [4,5] (originalArm 0) (fun U => F (activeArm p U)) -
      CompactTree.run w p [4,5] (originalArm 0) (clippedOtherArmCharge D h ht p) = _
  rw [← (admissible_activeArm (clippedSixNameThermalCharge_admissible D h ht) p).run_sub
    (clippedOtherArmCharge_admissible D h ht p) D.s ν]
  change CompactTree.run w p [4,5] (originalArm 0)
    (fun U => clippedSixNameThermalCharge D h ht (activeArm p U)-clippedOtherArmCharge D h ht p U) = _
  rw [show (fun U => clippedSixNameThermalCharge D h ht (activeArm p U)-clippedOtherArmCharge D h ht p U) =
    clippedLaterChargeDifference D h ht p from (funext fun U => clippedLaterChargeDifference_sub D h ht p U).symm]
  exact clippedLaterCharge_run D h hN ht νnoAtom p

end
end SKSharp.Thermal
