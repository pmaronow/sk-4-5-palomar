module
public import ShortThermalStarScalarRead
public import ShortThermalPhysicalGeometry

@[expose] public section

open MeasureTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

def matchedArm (a b : Fin 5) (k : Fin 5) (U : Option Level) : CompactTree (Fin 6) :=
  (realize (pairedArmShape k U) (pairedArmClocks k U)).decorate (starSelected a b)

theorem matchedArm_none (a b k : Fin 5) :
    matchedArm a b k none = .leaf (starSelected a b (k,false)+starSelected a b (k,true)) := by
  change CompactTree.leaf (((k,false) ::ₘ ({(k,true)} : Multiset StarName)).bind (starSelected a b)) = _
  rw [Multiset.cons_bind,Multiset.singleton_bind]

theorem matchedArm_some (a b k : Fin 5) (u : Level) :
    matchedArm a b k (some u) =
      .fork u (.cons (.leaf (starSelected a b (k,false))) (.cons (.leaf (starSelected a b (k,true))) .nil)) := by
  dsimp [matchedArm,pairedArmShape,pairedArmClocks,realize,realizeForest,CompactTree.decorate,CompactForest.decorate]
  rw [Multiset.singleton_bind,Multiset.singleton_bind]

theorem starSelected_oldMark (a b k : Fin 5) (hab : a ≠ b) :
    starSelected a b (k,false) = if k=4 then 0 else {Fin.castLE (by decide : 5 ≤ 6) k} := by
  fin_cases k
  · change starSelected a b ((0:Fin 5),false) = if (0:Fin 5)=4 then 0 else {(0:Fin 6)}
    rw [ite_eq_right (by decide : (0:Fin 5) ≠ 4)]
    exact starSelected_eq_singleton a b hab (0:Fin 6)
  · change starSelected a b ((1:Fin 5),false) = if (1:Fin 5)=4 then 0 else {(1:Fin 6)}
    rw [ite_eq_right (by decide : (1:Fin 5) ≠ 4)]
    exact starSelected_eq_singleton a b hab (1:Fin 6)
  · change starSelected a b ((2:Fin 5),false) = if (2:Fin 5)=4 then 0 else {(2:Fin 6)}
    rw [ite_eq_right (by decide : (2:Fin 5) ≠ 4)]
    exact starSelected_eq_singleton a b hab (2:Fin 6)
  · change starSelected a b ((3:Fin 5),false) = if (3:Fin 5)=4 then 0 else {(3:Fin 6)}
    rw [ite_eq_right (by decide : (3:Fin 5) ≠ 4)]
    exact starSelected_eq_singleton a b hab (3:Fin 6)
  · change starSelected a b ((4:Fin 5),false) = if (4:Fin 5)=4 then 0 else {(4:Fin 6)}
    rw [ite_eq_left (rfl : (4:Fin 5) = 4)]
    apply starSelected_eq_zero
    rintro ⟨i,hi⟩
    fin_cases i <;> simp [starSource] at hi

theorem starSelected_newMark (a b k : Fin 5) (hab : a ≠ b) :
    starSelected a b (k,true) = if k=a then {4} else if k=b then {5} else 0 := by
  by_cases ha : k=a
  · subst k
    simp only [ite_true]
    exact starSelected_eq_singleton a b hab (4:Fin 6)
  · by_cases hb : k=b
    · subst k
      simp only [ite_eq_right ha,ite_true]
      exact starSelected_eq_singleton a b hab (5:Fin 6)
    · simp only [ite_eq_right ha,ite_eq_right hb]
      apply starSelected_eq_zero
      rintro ⟨i,hi⟩
      fin_cases i <;> simp [starSource,Ne.symm ha,Ne.symm hb] at hi

theorem indexedForest_realize_decorate {X Y : Type} {k : ℕ}
    (g : X → Multiset Y) (T : Fin k → CompactShape X) (q : ∀ j, clocks (T j)) :
    (realizeForest (indexedForestShape T) (indexedForestClocks T q)).decorate g =
      indexedForest (fun j => (realize (T j) (q j)).decorate g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [indexedForestShape,indexedForestClocks,realizeForest,CompactForest.decorate,indexedForest,ih]

theorem finiteStarTree_eq_indexed (p : Level) (U : Fin 5 → Option Level) (a b : Fin 5) :
    finiteStarTree p U a b = indexedFork p (fun k => matchedArm a b k (U k)) := by
  change realize (decorateShape (starSelected a b) (starShape U))
    (decorateClocks (starSelected a b) (starShape U) (starClocks p U)) = _
  rw [realize_decorate]
  change CompactTree.fork p ((realizeForest (indexedForestShape (fun k : Fin 5 => pairedArmShape k (U k)))
    (indexedForestClocks (fun k : Fin 5 => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k)))).decorate
      (starSelected a b)) = _
  rw [indexedForest_realize_decorate]
  rfl

theorem matchedArm_original (a b : Fin 5) (hab : a ≠ b) (k : Fin 4)
    (U : Fin 5 → Option Level) (hU : ∀ j, j ≠ a → j ≠ b → U j = none) :
    matchedArm a b k.castSucc (U k.castSucc) =
      if k.castSucc=a then armAttachment (Fin.castLE (by decide : 4 ≤ 6) k) 4 (U k.castSucc)
      else if k.castSucc=b then armAttachment (Fin.castLE (by decide : 4 ≤ 6) k) 5 (U k.castSucc)
      else originalArm k := by
  have hne : k.castSucc ≠ (4:Fin 5) := fun h => (show k.val < 4 from k.isLt).ne (congrArg Fin.val h)
  have hOld := starSelected_oldMark a b k.castSucc hab
  have hNew := starSelected_newMark a b k.castSucc hab
  rw [ite_eq_right hne] at hOld
  by_cases ha : k.castSucc=a
  · rw [ite_eq_left ha] at hNew ⊢
    cases U k.castSucc with
    | none =>
      rw [matchedArm_none,hOld,hNew,Multiset.singleton_add]
      exact congrArg CompactTree.leaf (Multiset.cons_swap _ _ _)
    | some u => rw [matchedArm_some,hOld,hNew]; rfl
  · by_cases hb : k.castSucc=b
    · rw [ite_eq_right ha,ite_eq_left hb] at hNew ⊢
      cases U k.castSucc with
      | none =>
        rw [matchedArm_none,hOld,hNew,Multiset.singleton_add]
        exact congrArg CompactTree.leaf (Multiset.cons_swap _ _ _)
      | some u => rw [matchedArm_some,hOld,hNew]; rfl
    · rw [ite_eq_right ha,ite_eq_right hb] at hNew ⊢
      rw [hU _ ha hb,matchedArm_none,hOld,hNew,add_zero]
      rfl

theorem matchedArm_unoccupied (a b : Fin 5) (hab : a ≠ b) (ha : a ≠ 4) (hb : b ≠ 4) :
    matchedArm a b 4 none = .leaf 0 := by
  rw [matchedArm_none,starSelected_oldMark _ _ _ hab,starSelected_newMark _ _ _ hab,
    ite_eq_left (rfl : (4:Fin 5) = 4),ite_eq_right (Ne.symm ha),ite_eq_right (Ne.symm hb),zero_add]

theorem matchedArm_extra_second (a : Fin 5) (ha : a ≠ 4) :
    matchedArm a 4 4 none = .twig 5 := by
  rw [matchedArm_none,starSelected_oldMark _ _ _ ha,starSelected_newMark _ _ _ ha,
    ite_eq_left (rfl : (4:Fin 5) = 4),ite_eq_right (Ne.symm ha),zero_add]
  rfl

theorem indexedForest_five_snoc {X : Type} (T : Fin 5 → CompactTree X) :
    indexedForest T =
      (indexedForest (fun i : Fin 4 => T i.castSucc)).append (.cons (T 4) .nil) := rfl

def twoRootAttachments (p : Level) (i j : Fin 4) (U V : Option Level) : CompactTree (Fin 6) :=
  indexedFork p (Function.update (Function.update originalArm i
    (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U)) j
      (armAttachment (Fin.castLE (by decide : 4 ≤ 6) j) 5 V))

def twoRootOptions (a b : Fin 5) (U V : Option Level) (k : Fin 5) : Option Level :=
  if k=a then U else if k=b then V else none

theorem finiteStarTree_oldOld (p : Level) (i j : Fin 4) (hij : i ≠ j) (U V : Option Level) :
    finiteStarTree p (twoRootOptions i.castSucc j.castSucc U V) i.castSucc j.castSucc =
      .fork p ((indexedForest (Function.update (Function.update originalArm i
        (armAttachment (Fin.castLE (by decide : 4 ≤ 6) i) 4 U)) j
          (armAttachment (Fin.castLE (by decide : 4 ≤ 6) j) 5 V))).append (.cons (.leaf 0) .nil)) := by
  let a := i.castSucc
  let b := j.castSucc
  let W := twoRootOptions a b U V
  have hab : a ≠ b := (Fin.castSucc_injective 4).ne hij
  have hU (k : Fin 5) (ha : k ≠ a) (hb : k ≠ b) : W k = none := by simp [W,twoRootOptions,ha,hb]
  have h4a : a ≠ 4 := fun e => i.isLt.ne (congrArg Fin.val e)
  have h4b : b ≠ 4 := fun e => j.isLt.ne (congrArg Fin.val e)
  rw [finiteStarTree_eq_indexed,indexedFork,indexedForest_five_snoc]
  change CompactTree.fork p ((indexedForest fun k : Fin 4 => matchedArm a b k.castSucc (W k.castSucc)).append
    (.cons (matchedArm a b 4 (W 4)) .nil)) = _
  rw [hU 4 (Ne.symm h4a) (Ne.symm h4b),matchedArm_unoccupied a b hab h4a h4b]
  congr 2
  apply congrArg indexedForest
  funext k
  rw [matchedArm_original a b hab k W hU]
  by_cases hk : k=j
  · subst k
    simp only [Function.update_self]
    rw [ite_eq_right (Ne.symm hab),ite_eq_left (show j.castSucc=b from rfl)]
    simp [W,twoRootOptions,Ne.symm hab,b]
  · rw [Function.update_of_ne hk,ite_eq_right ((Fin.castSucc_injective 4).ne hk)]
    by_cases hk' : k=i
    · subst k
      simp [W,twoRootOptions,a]
    · rw [Function.update_of_ne hk',ite_eq_right ((Fin.castSucc_injective 4).ne hk')]

end
end SKSharp.Thermal
