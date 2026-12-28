module
public import ShortThermalStarPlacement
public import ShortThermalRootPair

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem finiteStarTree_nodup (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) :
    (finiteStarTree p U a b).labels.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro i
  rw [finiteStarTree,labels_realize,selectedStar_count]

theorem matchedArm_labels (a b k : Fin 5) (U : Option Level) :
    (matchedArm a b k U).labels = starSelected a b (k,false) + starSelected a b (k,true) := by
  cases U with
  | none => rw [matchedArm_none,CompactTree.labels]
  | some u => rw [matchedArm_some]; simp [CompactTree.labels,CompactTree.forestLabels]

theorem finiteStarTree_pair_separate (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) (hab : a ≠ b) :
    ¬(finiteStarTree p U a b).shareLeaf 4 5 ∧ (finiteStarTree p U a b).sharedLevel 4 5 = p := by
  rw [finiteStarTree_eq_indexed]
  apply indexedFork_pair_separate
  intro k hk
  simp only [matchedArm_labels,Multiset.mem_add,mem_starSelected] at hk
  have hka : a = k := by
    rcases hk.1 with hh | hh
    · exact False.elim (by have h' := congrArg Prod.snd hh; change true = false at h'; exact Bool.noConfusion h')
    · exact congrArg Prod.fst hh
  have hkb : b = k := by
    rcases hk.2 with hh | hh
    · exact False.elim (by have h' := congrArg Prod.snd hh; change true = false at h'; exact Bool.noConfusion h')
    · exact congrArg Prod.fst hh
  exact hab (hka.trans hkb.symm)

theorem restoreForest_indexed {X : Type} {k : ℕ} (φ : Level → Level) (p : Level)
    (T : Fin k → CompactTree X) :
    Rearranged.restoreForest φ p (indexedForest T) =
      indexedForest (fun i => Rearranged.restore φ p (T i)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [indexedForest,indexedForest,Rearranged.restoreForest,ih]

theorem matchedArm_restore (φ : Level → Level) (p : Level) (a b k : Fin 5) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) :
    Rearranged.restore φ p (matchedArm a b k U) = matchedArm a b k (U.map φ) := by
  cases U with
  | none => rw [Option.map_none,matchedArm_none]; rfl
  | some u =>
    rw [Option.map_some,matchedArm_some,matchedArm_some]
    simp only [Rearranged.restore,Rearranged.restoreForest,max_eq_right (hU u rfl)]

theorem finiteStarTree_restore (φ : Level → Level) (p : Level) (U : Fin 5 → Option Level)
    (a b : Fin 5) (hU : ∀ k u, u ∈ U k → p ≤ u) :
    Rearranged.restore φ 0 (finiteStarTree p U a b) = finiteStarTree (φ p) (fun k => (U k).map φ) a b := by
  rw [finiteStarTree_eq_indexed,finiteStarTree_eq_indexed]
  simp only [indexedFork,Rearranged.restore,max_eq_right (show (0:Level) ≤ p from p.property.1),restoreForest_indexed]
  congr 2
  funext k
  exact matchedArm_restore φ p a b k (U k) (hU k)

theorem twoRootOptions_ordered (p : Level) (a b : Fin 5) (U V : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) (hV : ∀ v ∈ V, p ≤ v) :
    ∀ k u, u ∈ twoRootOptions a b U V k → p ≤ u := by
  intro k u hu
  unfold twoRootOptions at hu
  split_ifs at hu
  · exact hU u hu
  · exact hV u hu
  · simp only [Option.not_mem_none] at hu

theorem finiteStarTree_oldExtra (p : Level) (i : Fin 4) (U : Option Level) :
    finiteStarTree p (twoRootOptions i.castSucc 4 U none) i.castSucc 4 =
      .fork p ((indexedForest (Function.update originalArm i
        (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U))).append (.cons (.twig 5) .nil)) := by
  let a := i.castSucc
  let W := twoRootOptions a 4 U none
  have h4a : a ≠ 4 := fun e => i.isLt.ne (congrArg Fin.val e)
  have hU (k : Fin 5) (ha : k ≠ a) (hb : k ≠ 4) : W k = none := by simp [W,twoRootOptions,ha,hb]
  rw [finiteStarTree_eq_indexed,indexedFork,indexedForest_five_snoc]
  change CompactTree.fork p ((indexedForest fun k : Fin 4 => matchedArm a 4 k.castSucc (W k.castSucc)).append
    (.cons (matchedArm a 4 4 (W 4)) .nil)) = _
  have h44 : W 4 = none := by simp [W,twoRootOptions,Ne.symm h4a]
  rw [h44,matchedArm_extra_second a h4a]
  congr 2
  apply congrArg indexedForest
  funext k
  have hk4 : k.castSucc ≠ (4:Fin 5) := fun h => k.isLt.ne (congrArg Fin.val h)
  rw [matchedArm_original a 4 h4a k W hU]
  by_cases hk : k=i
  · subst k
    simp [W,twoRootOptions,a]
  · rw [Function.update_of_ne hk,ite_eq_right ((Fin.castSucc_injective 4).ne hk),ite_eq_right hk4]

theorem Rearranged.snoc_to_head {X : Type} (p : Level) (T : CompactForest X) (u : CompactTree X) :
    Rearranged (.fork p (T.append (.cons u .nil))) (.fork p (.cons u T)) := by
  simpa only [CompactForest.append_nil,CompactForest.append] using
    (Rearranged.swap p .nil T (.cons u .nil) .nil)

end
end SKSharp.Thermal
