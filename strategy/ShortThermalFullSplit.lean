module
public import WeakClock
public import ShortThermalClippedSymmetry
public import SpinePair
public import SpineUnhit

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def guardedThermalCharge (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (T : CompactTree FourNames) : ℝ :=
  if T.labels.Nodup then clippedSixNameThermalCharge D h ht T else 0

theorem guardedThermalCharge_admissible (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) :
    Sites.Admissible (guardedThermalCharge D h ht) := by
  have hF := clippedSixNameThermalCharge_admissible D h ht
  constructor
  · intro t
    simp only [guardedThermalCharge,labels_realize]
    split_ifs
    · exact hF.meas t
    · exact measurable_const
  · obtain ⟨C,hC,hB⟩ := hF.bdd
    refine ⟨C,hC,fun T => ?_⟩
    unfold guardedThermalCharge
    split_ifs
    · exact hB T
    · exact norm_zero.trans_le hC

theorem guardedThermalCharge_stable (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) :
    Rearranged.Stable (guardedThermalCharge D h ht) := by
  intro T U e
  unfold guardedThermalCharge
  rw [← e.labels]
  split_ifs with hn
  · exact clippedSixNameThermalCharge_rearranged D h ht e hn
  · rfl

theorem guardedThermalCharge_ready (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) :
    Deletion.Ready (guardedThermalCharge D h ht) := by
  have hF := guardedThermalCharge_admissible D h ht
  obtain ⟨C,hC,hB⟩ := hF.bdd
  exact ⟨guardedThermalCharge_stable D h ht,fun t => (hF.meas t).comp measurable_snd,
    fun _ => ⟨C,hC,fun T _ => hB T⟩⟩

theorem guardedThermalCharge_unhit (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (L M : CompactForest FourNames) (S : Spine FourNames) :
    guardedThermalCharge D h ht (S.plug (Spine.unhit p 0 3 L M)) = 0 := by
  let T := S.plug (Spine.unhit p 0 3 L M)
  unfold guardedThermalCharge
  split_ifs with hn
  · have he : Rearranged T (T.rename activeExchange) := by
      have he := Spine.unhit_exchange p (0:Fin 6) (3:Fin 6) L M S hn
      have hswap : (⇑(@Equiv.swap FourNames (Classical.decEq _) 0 3)) = (activeExchange : FourNames → FourNames) := by
        funext x
        fin_cases x <;> simp [activeExchange,Equiv.swap_apply_def]
      exact (by simpa only [hswap] using he)
    unfold clippedSixNameThermalCharge
    rw [clippedPhysicalResponse_zero_of_exchange D ht T hn he,mul_zero]
  · rfl

theorem guardedObservedFour_unhit (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (S : Spine FourNames) : guardedThermalCharge D h ht (S.plug (observedFour p)) = 0 := by
  exact guardedThermalCharge_unhit D h ht p .nil (.cons (.twig 1) (.cons (.twig 2) .nil)) S

theorem exterior_hole (w : CompactWeights) (x : FourNames) (a p : Level) (f : CompactTree FourNames → ℝ)
    (T : CompactTree FourNames) :
    (Spine.hole : Spine FourNames).exterior w x a p (fun S => f (S.plug T)) =
      -(∫ z in Ioo a p, f (CompactTree.branchAt z x T) ∂w.free) := by
  simp only [Spine.exterior,Spine.outside,Spine.cut,zero_sub,Spine.onEdge_plug,Spine.plug]

set_option maxHeartbeats 850000 in
theorem run_unweighted_split (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (νnoAtom : ∀ p, freeMeasure D {p} = 0) (p : Level) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let F := guardedThermalCharge D h ht
    (observedFour p).run w 0 [4,5] F =
      (observedFour p).run w p [4,5] F +
      ((observedFour p).choose w 4 p (fun U => -(∫ z in Ioo 0 p, F (CompactTree.branchAt z 5 U) ∂freeMeasure D))) -
      ∫ z in Ioo 0 p, (observedFour p).choose w 5 p (fun U => F (CompactTree.branchAt z 4 U)) ∂freeMeasure D := by
  intro w F
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hb := Spine.split_pair D.s νnoAtom (4:Fin 6) (5:Fin 6) 0 p (.hole : Spine FourNames)
    (indexedForest originalArm) (guardedThermalCharge_ready D h ht) (guardedObservedFour_unhit D h ht p)
  change (observedFour p).run w 0 [4,5] F = _
  refine hb.trans ?_
  simp only [Spine.exterior,Spine.outside,Spine.cut,Spine.onEdge_plug,Spine.plug,sub_eq_add_neg,zero_add]
  rfl

end
end SKSharp.Thermal
