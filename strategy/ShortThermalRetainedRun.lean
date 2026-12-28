module
public import WeakClock
public import ShortThermalRetainedRead
public import ShortThermalLaterGate
public import KScalarNativeWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem retained_vertex_coefficient (D : Trial) (p : Level) (νnoAtom : ∀ q, freeMeasure D {q} = 0) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    w.left p - (4:ℝ)*w.right p = -3*cdf D p := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hr : w.right p = cdf D p := (nativeScalarWeights_right_eq_ofFree D.profile.val D.s hs D.profile.property p).symm
  change w.left p-(4:ℝ)*w.right p = _
  rw [CompactWeights.ofFree_agree D.s (freeMeasure D) νnoAtom,hr]
  ring

theorem originallyFour_no_extra (i : Fin 4) : (4:FourNames) ∉ (originalArm i).labels := by
  fin_cases i <;> decide

theorem originallyFour_no_last (i : Fin 4) : (5:FourNames) ∉ (originalArm i).labels := by
  fin_cases i <;> decide

def retainedStarRaw (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  let ν := (freeMeasure D).restrict (Ioi p)
  let a := -3*cdf D p
  let F (i j : Fin 5) (U V : Option Level) := starWeightedCharge D p (twoRootOptions i j U V) i j H
  (∑ i : Fin 4, signedArm ν (fun U =>
    (∑ j : Fin 4, if j=i then 0 else signedArm ν (fun V => F i.castSucc j.castSucc U V)) +
    a * F i.castSucc 4 U none)) + a * (∑ j : Fin 4, signedArm ν (fun V => F j.castSucc 4 V none))

theorem prefixBothFresh_zero (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ)
    (p : Level) (H : NativeMarkedSample D → ℝ) :
    prefixSixNameThermalCharge D h ht p H (.fork p (.cons (.twig 5) (.cons (.twig 4) (indexedForest originalArm)))) = 0 := by
  let L : CompactForest FourNames := .cons (.twig 5) (.cons (.twig 4) .nil)
  let M : CompactForest FourNames := .cons (.twig 1) (.cons (.twig 2) .nil)
  let T := L.append (.cons (.twig 0) (M.append (.cons (.twig 3) .nil)))
  have he : Rearranged (.fork p T) ((CompactTree.fork p T).rename activeExchange) :=
    Rearranged.swapArms p L M .nil (.twig 0) (.twig 3)
  have hn : (CompactTree.forestLabels T).Nodup := by decide
  have hep (q : Level) := prefixPhysicalNamedResponse_zero_unhit D ht p q H T hn he
  change prefixSixNameThermalCharge D h ht p H (.fork p T) = 0
  unfold prefixSixNameThermalCharge
  rw [hep,mul_zero,ite_self]

theorem extraOld_prefixCharge (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (i : Fin 4) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (H : Sample D → ℝ) (hH : Measurable H) :
    prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression)
      (atFork p (Function.update originalArm i (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 5 U)) 4) =
        starWeightedCharge D p (twoRootOptions i.castSucc 4 U none) i.castSucc 4 H := by
  let T := atFork p (Function.update originalArm i (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U)) 5
  have hn : T.labels.Nodup := by
    have h₁ := finiteStarTree_nodup p (twoRootOptions i.castSucc 4 U none) i.castSucc 4
    rw [finiteStarTree_oldExtra p i U] at h₁
    have he := (Rearranged.snoc_to_head p
      (indexedForest (Function.update originalArm i (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U)))
      (CompactTree.twig 5)).labels
    exact he ▸ h₁
  have hren : T.rename endExchange = atFork p
      (Function.update originalArm i (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 5 U)) 4 := by
    cases U with
    | none => fin_cases i <;> rfl
    | some u => fin_cases i <;> rfl
  rw [← hren,prefixSixNameThermalCharge_endExchange D h ht p _ T hn]
  exact oldExtra_prefixCharge D h hN ht p i U hU H hH

theorem signedArm_tail_congr (D : Trial) (p : Level) (F G : Option Level → ℝ)
    (h : ∀ U, (∀ u ∈ U, p ≤ u) → F U = G U) :
    signedArm ((freeMeasure D).restrict (Ioi p)) F = signedArm ((freeMeasure D).restrict (Ioi p)) G := by
  unfold signedArm
  rw [h none (by simp)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => h (some u) (by
    intro z hz
    exact (Option.some.inj hz : u=z) ▸ hu.le)

theorem choose_originalArm_signed (D : Trial) (p : Level) (x : FourNames) (i : Fin 4)
    (F : CompactTree FourNames → ℝ) :
    CompactTree.choose (.ofFree D.s (freeMeasure D)) x p (originalArm i) F =
      signedArm ((freeMeasure D).restrict (Ioi p))
        (fun U => F (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) x U)) := by
  unfold originalArm
  rw [choose_leaf_option]
  have h : Ioc p (1:Level) = Ioi p := Set.ext fun k => ⟨And.left,fun hk => ⟨hk,k.property.2⟩⟩
  rw [show (CompactWeights.ofFree D.s (freeMeasure D)).free = freeMeasure D from rfl,h]

set_option maxHeartbeats 950000 in
theorem run_current_retained (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1) (H : Sample D → ℝ) (hH : Measurable H) :
    CompactTree.run (.ofFree D.s (freeMeasure D)) p [4,5] (observedFour p)
      (retainedSplitTest p 4 5 (prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression))) =
        retainedStarRaw D p H := by
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let ν := (freeMeasure D).restrict (Ioi p)
  let a := -3*cdf D p
  let W := prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression)
  let A (i j : Fin 5) (U V : Option Level) := starWeightedCharge D p (twoRootOptions i j U V) i j H
  rw [observedFour,run_retained_indexed_grouped w p p hp (νnoAtom p) originalArm 4 5 (by decide)
    originallyFour_no_extra originallyFour_no_last (fun i => by unfold originalArm; trivial) W]
  unfold retainedIndexedGrouped retainedStarRaw
  have ha : w.left p - (↑(4:ℕ):ℝ)*w.right p = -3*cdf D p := retained_vertex_coefficient D p νnoAtom
  have hBoth : W (.fork p (.cons (.twig 5) (.cons (.twig 4) (indexedForest originalArm)))) = 0 :=
    prefixBothFresh_zero D h ht p _
  rw [ha,hBoth,mul_zero,add_zero]
  dsimp only
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [choose_originalArm_signed]
    apply signedArm_tail_congr D p
    intro U hU
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j=i
      · simp only [ite_eq_left hji]
      · simp only [ite_eq_right hji]
        rw [choose_originalArm_signed]
        apply signedArm_tail_congr D p
        intro V hV
        exact twoRootAttachments_prefixCharge D h hN ht p i j (Ne.symm hji) U V hU hV H hH
    · exact congrArg ((-3*cdf D p) * ·) (oldExtra_prefixCharge D h hN ht p i U hU H hH)
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [choose_originalArm_signed]
    apply signedArm_tail_congr D p
    intro U hU
    exact extraOld_prefixCharge D h hN ht p i U hU H hH

end
end SKSharp.Thermal
