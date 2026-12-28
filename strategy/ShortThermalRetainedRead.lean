module
public import WeakClock
public import ShortThermalStarClock
public import ShortThermalScalarStarTable
public import ShortThermalPrefixRename

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def starScalarCoefficient (D : Trial) (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) : ℝ :=
  let β := thermalBeta D
  let μ := imageProfile D
  let q := varianceMap D p
  compactTransition β μ 0 q
    (starArmDensity β μ q (fun k => (U k).map (varianceMap D)) a b (thermalJointKeep 0)) 0 -
      (compactTransition β μ 0 q (fun x => (singleScalarArm β μ q x)^2) 0)^2

def starWeightedCharge (D : Trial) (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) (H : Sample D → ℝ) : ℝ :=
  starScalarCoefficient D p U a b * (∫ z, H z * starPhysicalResponse D p U a b z ∂physicalLaw D)

theorem finiteStar_prefixCharge (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (U : Fin 5 → Option Level) (hU : ∀ k u, u ∈ U k → p ≤ u) (a b : Fin 5) (hab : a ≠ b)
    (H : Sample D → ℝ) (hH : Measurable H) :
    prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression) (finiteStarTree p U a b) =
      starWeightedCharge D p U a b H := by
  obtain ⟨hs,hl⟩ := finiteStarTree_pair_separate p U a b hab
  rw [prefixSixNameThermalCharge,ite_eq_right hs,hl,finiteStar_prefixPhysical D hN ht p U hU a b hab H hH]
  unfold starWeightedCharge starScalarCoefficient sixNameScalarCovariance
  have hm : ∀ k u, u ∈ (U k).map (varianceMap D) → varianceMap D p ≤ u := by
    intro k u hu
    obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hu
    exact (CompactRow.trialVarianceClock_properties D h).2.1.monotone (hU k v hv)
  rw [finiteStarTree_restore _ p U a b hU,finiteStar_scalarCovariance _ _ _ _ _ _ hm _ _ hab]

theorem scalarNamedMoment_append_empty {X : Type} (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure)
    (s : ℝ) (p : Level) (T : CompactForest X) (keep : X → Bool) (hn : (CompactTree.forestLabels T).Nodup) :
    scalarNamedMoment β hβ μ s (.fork p T) keep =
      scalarNamedMoment β hβ μ s (.fork p (T.append (.cons (.leaf 0) .nil))) keep := by
  unfold scalarNamedMoment
  have hl : (CompactTree.fork p T).labels = (CompactTree.fork p (T.append (.cons (.leaf 0) .nil))).labels := by
    simp [CompactTree.labels,Spine.append_labels,CompactTree.forestLabels]
  have he : scalarNamedProduct (.fork p T) keep =
      scalarNamedProduct (.fork p (T.append (.cons (.leaf 0) .nil))) keep := by
    unfold scalarNamedProduct
    rw [hl]
  rw [← he]
  exact namedEval_fork_append_empty _ _ _ _ _ hn _

theorem sixNameScalarCovariance_append_empty (D : Trial) (h : WeakClock D)
    (p : Level) (T : CompactForest FourNames) (hn : (CompactTree.forestLabels T).Nodup) :
    sixNameScalarCovariance D h (.fork p T) 0 1 4 5 =
      sixNameScalarCovariance D h (.fork p (T.append (.cons (.leaf 0) .nil))) 0 1 4 5 := by
  unfold sixNameScalarCovariance scalarThermalCovariance
  simp only [Rearranged.restore,Rearranged.restore_append,Rearranged.restoreForest]
  have hn' : (CompactTree.forestLabels (Rearranged.restoreForest (varianceMap D) (max 0 p) T)).Nodup := by
    have he := CompactTree.restore_labels (φ := varianceMap D) (a := 0) (.fork p T)
    change CompactTree.forestLabels (Rearranged.restoreForest (varianceMap D) (max 0 p) T) =
      CompactTree.forestLabels T at he
    rwa [he]
  simp_rw [← scalarNamedMoment_append_empty _ _ _ _ _ _ _ hn']

theorem twoRootAttachments_pair_separate (p : Level) (i j : Fin 4) (_hij : i ≠ j) (U V : Option Level) :
    ¬(twoRootAttachments p i j U V).shareLeaf 4 5 ∧ (twoRootAttachments p i j U V).sharedLevel 4 5 = p := by
  unfold twoRootAttachments
  apply indexedFork_pair_separate
  intro k hk
  have h4 (l : Fin 4) : (4:Fin 6) ≠ Fin.castLE (by decide : 4 ≤ 6) l :=
    fun he => l.isLt.ne (congrArg Fin.val he.symm)
  have h5 (l : Fin 4) : (5:Fin 6) ≠ Fin.castLE (by decide : 4 ≤ 6) l :=
    fun he => (show l.val < 5 from l.isLt.trans (by decide)).ne (congrArg Fin.val he.symm)
  by_cases hkj : k = j
  · subst k
    rw [Function.update_self,armAttachment_labels] at hk
    exact (by simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false, h4 j,show (4:Fin 6) ≠ 5 by decide] using hk.1)
  · rw [Function.update_of_ne hkj] at hk
    by_cases hki : k = i
    · subst k
      rw [Function.update_self,armAttachment_labels] at hk
      exact (by simpa only [Multiset.mem_cons,Multiset.notMem_zero,or_false,h5 i,show (5:Fin 6) ≠ 4 by decide] using hk.2)
    · rw [Function.update_of_ne hki] at hk
      exact (by simpa only [originalArm,CompactTree.twig,CompactTree.labels,Multiset.mem_cons,Multiset.notMem_zero,
        or_false,h4 k] using hk.1)

theorem twoRootAttachments_prefixCharge (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (i j : Fin 4) (hij : i ≠ j) (U V : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) (hV : ∀ v ∈ V, p ≤ v) (H : Sample D → ℝ) (hH : Measurable H) :
    prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression) (twoRootAttachments p i j U V) =
      starWeightedCharge D p (twoRootOptions i.castSucc j.castSucc U V) i.castSucc j.castSucc H := by
  let a := i.castSucc
  let b := j.castSucc
  let W := twoRootOptions a b U V
  let T := indexedForest (Function.update (Function.update originalArm i
    (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U)) j
      (armAttachment (Fin.castLE (by decide : 4 ≤ 6) j) 5 V))
  have e : finiteStarTree p W a b = .fork p (T.append (.cons (.leaf 0) .nil)) := finiteStarTree_oldOld p i j hij U V
  have hF := finiteStar_prefixCharge D h hN ht p W (twoRootOptions_ordered p a b U V hU hV)
    a b ((Fin.castSucc_injective 4).ne hij) H hH
  have hNodup : (CompactTree.forestLabels T).Nodup := by
    have hn := finiteStarTree_nodup p W a b
    rw [e] at hn
    simpa only [CompactTree.labels,Spine.append_labels,CompactTree.forestLabels,add_zero] using hn
  rw [← hF, e, prefixSixNameThermalCharge, prefixSixNameThermalCharge]
  have hsep := twoRootAttachments_pair_separate p i j hij U V
  have hsep' := finiteStarTree_pair_separate p W a b ((Fin.castSucc_injective 4).ne hij)
  rw [e] at hsep'
  rw [ite_eq_right hsep.1,ite_eq_right hsep'.1,hsep.2,hsep'.2]
  change sixNameScalarCovariance D h (.fork p T) 0 1 4 5 * prefixForestPhysicalResponse D ht p p _ T = _
  rw [sixNameScalarCovariance_append_empty D h p T hNodup,
    prefixForestPhysicalResponse_append_empty D ht p p _ T hNodup]
  rfl

theorem oldExtra_prefixCharge (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (i : Fin 4) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (H : Sample D → ℝ) (hH : Measurable H) :
    prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression)
      (atFork p (Function.update originalArm i (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U)) 5) =
        starWeightedCharge D p (twoRootOptions i.castSucc 4 U none) i.castSucc 4 H := by
  let a := i.castSucc
  let W := twoRootOptions a 4 U none
  let T := indexedForest (Function.update originalArm i (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U))
  have hab : a ≠ 4 := fun e => i.isLt.ne (congrArg Fin.val e)
  have e := finiteStarTree_oldExtra p i U
  have hn := finiteStarTree_nodup p W a 4
  change (finiteStarTree p W a 4).labels.Nodup at hn
  rw [e] at hn
  rw [← finiteStar_prefixCharge D h hN ht p W (twoRootOptions_ordered p a 4 U none hU (by simp)) a 4 hab H hH,
    e]
  exact (prefixSixNameThermalCharge_rearranged D h ht p _ (Rearranged.snoc_to_head p T (.twig 5)) hn).symm

end
end SKSharp.Thermal
