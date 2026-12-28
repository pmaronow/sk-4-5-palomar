module
public import WeakClock
public import ShortThermalPrefixGrouped

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

local infixr:65 " +++ " => CompactForest.append

theorem restore_sameRoot (p : Level) (T : CompactForest FourNames) :
    Rearranged.restore id p (.fork p T) = .fork p (Rearranged.restoreForest id p T) := by
  simp only [Rearranged.restore,max_self,id_eq]

theorem clippedPrefixPhysical_rearranged (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) {T U : CompactForest FourNames}
    (e : Rearranged (.fork p T) (.fork p U)) (hn : (CompactTree.forestLabels T).Nodup) :
    clippedPrefixPhysical D ht p q H (.fork p T) = clippedPrefixPhysical D ht p q H (.fork p U) := by
  rw [clippedPrefixPhysical_fork_eq,clippedPrefixPhysical_fork_eq]
  have h := e.clock id p
  rw [restore_sameRoot,restore_sameRoot] at h ⊢
  exact prefixPhysicalNamedResponse_rearranged D ht p q H h (by rwa [CompactForest.restoreForest_labels])

theorem clippedPrefixPhysical_activeExchange (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactForest FourNames) (hn : (CompactTree.forestLabels T).Nodup) :
    clippedPrefixPhysical D ht p q H ((CompactTree.fork p T).rename activeExchange) =
      -clippedPrefixPhysical D ht p q H (.fork p T) := by
  change clippedPrefixPhysical D ht p q H (.fork p (T.rename activeExchange)) = _
  rw [clippedPrefixPhysical_fork_eq,clippedPrefixPhysical_fork_eq,
    show CompactTree.fork p (T.rename activeExchange) = (CompactTree.fork p T).rename activeExchange from rfl,
    CompactTree.restore_rename]
  exact prefixPhysicalNamedResponse_activeExchange D ht p q H _ (by rwa [CompactTree.restore_labels])

theorem clippedPrefixCharge_rearranged (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) {T U : CompactForest FourNames}
    (e : Rearranged (.fork p T) (.fork p U)) (hn : (CompactTree.forestLabels T).Nodup) :
    clippedPrefixCharge D h ht p H (.fork p T) = clippedPrefixCharge D h ht p H (.fork p U) := by
  unfold clippedPrefixCharge
  rw [e.share,e.level _ _ hn,sixNameScalarCovariance_rearranged D h e hn]
  split_ifs
  · rfl
  · rw [clippedPrefixPhysical_rearranged D ht p _ H e hn]

theorem clippedPrefixPhysical_zero_unhit (D : Trial) (ht : 0 < D.ρ)
    (p q : Level) (H : NativeMarkedSample D → ℝ) (L M R : CompactForest FourNames)
    (hL : L.rename activeExchange = L) (hM : M.rename activeExchange = M) (hR : R.rename activeExchange = R)
    (hn : (CompactTree.forestLabels (L +++ .cons (.twig 0) (M +++ .cons (.twig 3) R))).Nodup) :
    clippedPrefixPhysical D ht p q H (.fork p (L +++ .cons (.twig 0) (M +++ .cons (.twig 3) R))) = 0 := by
  let T := L +++ .cons (.twig 0) (M +++ .cons (.twig 3) R)
  have rename_append (A B : CompactForest FourNames) :
      (A.append B).rename activeExchange = (A.rename activeExchange).append (B.rename activeExchange) := by
    induction A using CompactForest.rec (motive_1 := fun _ => True) with
    | leaf => trivial
    | fork => trivial
    | nil => rfl
    | cons _ _ _ ih => simp only [CompactForest.append,CompactForest.rename,ih]
  have h : T.rename activeExchange = L +++ .cons (.twig 3) (M +++ .cons (.twig 0) R) := by
    simp only [T,rename_append,CompactForest.rename,CompactTree.rename_twig,hL,hM,hR]
    rfl
  have he := clippedPrefixPhysical_rearranged D ht p q H (h.symm ▸
    Rearranged.swapArms p L M R (.twig 0) (.twig 3)) hn
  change clippedPrefixPhysical D ht p q H (.fork p T) =
    clippedPrefixPhysical D ht p q H ((CompactTree.fork p T).rename activeExchange) at he
  rw [clippedPrefixPhysical_activeExchange D ht p q H T hn] at he
  linarith only [he]

theorem clippedPrefixInactive_zero (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (i : Fin 4) (hi₀ : i ≠ 0) (hi₃ : i ≠ 3) (U : CompactTree FourNames)
    (hU : U.labels = 5 ::ₘ 4 ::ₘ (Fin.castLE (by decide : 4 ≤ 6) i) ::ₘ 0) :
    clippedPrefixCharge D h ht p H (indexedFork p (Function.update originalArm i U)) = 0 := by
  have hfix : U.rename activeExchange = U := by
    apply CompactTree.rename_eq_self
    intro k hk
    rw [hU] at hk
    fin_cases i <;> fin_cases k <;> simp_all [activeExchange,Equiv.swap_apply_def]
  let T := indexedFork p (Function.update originalArm i U)
  have he : clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T = 0 := by
    fin_cases i
    · exact (hi₀ rfl).elim
    · refine clippedPrefixPhysical_zero_unhit D ht p _ H .nil (.cons U (.cons (.twig 2) .nil)) .nil
        rfl (by simp only [CompactForest.rename,CompactTree.rename_twig,hfix]; rfl) rfl ?_
      simp [CompactTree.forestLabels,CompactForest.append,CompactTree.twig,CompactTree.labels,hU,Multiset.nodup_cons]
    · refine clippedPrefixPhysical_zero_unhit D ht p _ H .nil (.cons (.twig 1) (.cons U .nil)) .nil
        rfl (by simp only [CompactForest.rename,CompactTree.rename_twig,hfix]; rfl) rfl ?_
      simp [CompactTree.forestLabels,CompactForest.append,CompactTree.twig,CompactTree.labels,hU,Multiset.nodup_cons]
    · exact (hi₃ rfl).elim
  unfold clippedPrefixCharge
  change (if T.shareLeaf 4 5 then 0 else _ * clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T) = 0
  rw [he,mul_zero,ite_self]

theorem clippedPrefixExtra_zero (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (U : CompactTree FourNames) (hU : U.labels = 5 ::ₘ 4 ::ₘ 0) :
    clippedPrefixCharge D h ht p H (.fork p (.cons U (indexedForest originalArm))) = 0 := by
  have hfix : U.rename activeExchange = U := by
    apply CompactTree.rename_eq_self
    intro k hk
    rw [hU] at hk
    fin_cases k <;> simp_all [activeExchange,Equiv.swap_apply_def]
  let T := CompactTree.fork p (.cons U (indexedForest originalArm))
  have he : clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T = 0 := by
    refine clippedPrefixPhysical_zero_unhit D ht p _ H (.cons U .nil) (.cons (.twig 1) (.cons (.twig 2) .nil)) .nil
      (by simp only [CompactForest.rename,hfix]) rfl rfl ?_
    simp [CompactTree.forestLabels,CompactForest.append,CompactTree.twig,CompactTree.labels,hU,Multiset.nodup_cons]
  unfold clippedPrefixCharge
  change (if T.shareLeaf 4 5 then 0 else _ * clippedPrefixPhysical D ht p (T.sharedLevel 4 5) H T) = 0
  rw [he,mul_zero,ite_self]

def clippedPrefixOther (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) : ℝ :=
  let U := activeArm p T
  if U.shareLeaf 4 5 then 0 else sixNameScalarCovariance D h U 3 1 4 5 *
    clippedPrefixPhysical D ht p (U.sharedLevel 4 5) H U

theorem clippedPrefixOther_admissible (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂trialNativeLaw D ht, ‖H z‖ ≤ C) :
    Sites.Admissible (clippedPrefixOther D h ht p H) := by
  have E := admissible_activeArm ((sixNameScalarCovariance_admissible D h 3 1 4 5).mul
    (clippedPrefixPhysical_admissible D ht p H hH hC hHb)) p
  rw [show clippedPrefixOther D h ht p H = (fun T => let U := activeArm p T
    sixNameScalarCovariance D h U 3 1 4 5 *
      (if U.shareLeaf 4 5 then 0 else clippedPrefixPhysical D ht p (U.sharedLevel 4 5) H U)) from funext fun T => by
    unfold clippedPrefixOther
    dsimp only
    split_ifs
    · exact (mul_zero _).symm
    · rfl]
  exact E

theorem clippedPrefixOther_eq (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) (hn : (activeArm p T).labels.Nodup) :
    clippedPrefixCharge D h ht p H (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) =
      -clippedPrefixOther D h ht p H T := by
  let U := activeArm p T
  let R := U.rename activeExchange
  have hRen : R.labels.Nodup := (CompactTree.rename_labels _ _).symm ▸ Multiset.Nodup.map activeExchange.injective hn
  have he := clippedPrefixCharge_rearranged D h ht p H (activeExchange_rightArm p T) hRen
  change clippedPrefixCharge D h ht p H R =
    clippedPrefixCharge D h ht p H (indexedFork p (Function.update originalArm 3 (T.rename activeExchange))) at he
  rw [← he]
  have hShare := CompactTree.shareLeaf_rename activeExchange activeExchange.injective U 4 5
  have hsplit := CompactTree.sharedLevel_rename activeExchange activeExchange.injective U 4 5
  have hCov := sixNameScalarCovariance_renamed D h U activeExchange hn 3 1 4 5
  change R.shareLeaf 4 5 ↔ U.shareLeaf 4 5 at hShare
  change R.sharedLevel 4 5 = U.sharedLevel 4 5 at hsplit
  change sixNameScalarCovariance D h R 0 1 4 5 = sixNameScalarCovariance D h U 3 1 4 5 at hCov
  simp only [clippedPrefixCharge,clippedPrefixOther,hShare,hsplit,hCov]
  have hP : clippedPrefixPhysical D ht p (U.sharedLevel 4 5) H R =
      -clippedPrefixPhysical D ht p (U.sharedLevel 4 5) H U :=
    clippedPrefixPhysical_activeExchange D ht p _ H _ hn
  rw [hP]
  split_ifs <;> ring

theorem clippedPrefixLaterDifference_sub (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) :
    clippedPrefixCharge D h ht p H (activeArm p T)-clippedPrefixOther D h ht p H T =
      clippedPrefixLaterDifference D h ht p H T := by
  unfold clippedPrefixCharge clippedPrefixOther clippedPrefixLaterDifference
  dsimp only
  split_ifs <;> ring

end
end SKSharp.Thermal
