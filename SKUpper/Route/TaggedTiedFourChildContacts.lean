module
public import SKUpper.Route.TaggedTiedFourChildRankLaw
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon

namespace SKUpper.Route

open TaggedEarlierV3
open private addressMeet_fork from SKUpper.Assemblies.III.TaggedEarlierV3
open private freshExit_old_pairMeet from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem levelOne_no_ancestry {v k : ℕ} (T : MarkedSkeleton v k)
    {x y : Fin (v+1)} (hx : T.level x = 1) (hxy : x ≠ y) :
    ¬onAncestry T x y := by
  intro h
  have hs := ancestry_level_lt T h hxy
  rw [hx] at hs
  exact hs.not_ge (T.level y).property.2

private theorem addressMeet_leaf_fromStem {v k : ℕ} (T : MarkedSkeleton v k)
    {x split : Fin (v+1)} (hx : T.level x = 1) (hPar : T.parent x = split)
    (hSplit : T.level split < 1) (z : Level) : addressMeet T (x,1) (split,z) = z := by
  have hxNe : x ≠ split := by
    intro h
    rw [h] at hx
    exact hSplit.ne hx
  have hAnc : onAncestry T split x := hPar ▸ Subdivision.ancestry_parent T x
  simp only [addressMeet,hxNe,levelOne_no_ancestry T hx hxNe,hAnc,ite_false,ite_true]

private theorem addressMeet_leaf_same {v k : ℕ} (T : MarkedSkeleton v k) (x : Fin (v+1))
    (z : Level) : addressMeet T (x,1) (x,z) = z := by
  simpa [addressMeet] using (show z ≤ (1 : Level) from z.property.2)

private theorem addressMeet_leaf_other {v k : ℕ} (T : MarkedSkeleton v k)
    {x y split : Fin (v+1)} (hx : T.level x = 1) (hy : T.level y = 1) (hxy : x ≠ y)
    (hpx : T.parent x = split) (hpy : T.parent y = split) (hSplit : T.level split < 1)
    (z : Level) : addressMeet T (x,1) (y,z) = T.level split := by
  have h0 : x ≠ 0 := by
    intro e
    rw [e,T.rootLevel] at hx
    exact zero_ne_one hx
  have meet := addressMeet_fork T h0 hxy hpx hpy hx hy hSplit
  have E : addressMeet T (x,1) (y,z) = addressMeet T (x,1) (y,1) := by
    simp only [addressMeet,hxy,levelOne_no_ancestry T hx hxy,
      levelOne_no_ancestry T hy hxy.symm,ite_false]
  exact E.trans meet

theorem TiedFourTwoLeafChild.meets_of_freshEndpoint {k : ℕ} {H : HistoryTree k}
    {root split : Fin (H.vertices+1)} {l r : Fin k}
    (child : TiedFourTwoLeafChild H.skeleton root split l r)
    (V : AddressedAppend H) (a : TreeAddress H.vertices) (legal : legalAddress H.skeleton a)
    (z : Fin (V.after.vertices+1)) (f : Fin V.arity) (hLoc : Located V a z) (hNew : FreshExit V z f) :
    let G := V.after.original
    let T := H.skeleton
    let t := T.level split
    pairMeet G (V.keep.spin l,V.keep.spin r) = t ∧
    (a.1 = split →
      pairMeet G (V.keep.spin l,f) = a.2 ∧ pairMeet G (V.keep.spin r,f) = a.2) ∧
    (a.1 = T.terminal l →
      pairMeet G (V.keep.spin l,f) = a.2 ∧ pairMeet G (V.keep.spin r,f) = t) ∧
    (a.1 = T.terminal r →
      pairMeet G (V.keep.spin l,f) = t ∧ pairMeet G (V.keep.spin r,f) = a.2) := by
  intro G T t
  have fresh (i : Fin k) :
      pairMeet G (V.keep.spin i,f) = addressMeet T (T.terminal i,1) a :=
    freshExit_old_pairMeet sameOriginalTerminal_of_contraction V a legal z hLoc f hNew i
  have hL : T.level (T.terminal l) = 1 := T.ends l
  have hR : T.level (T.terminal r) = 1 := T.ends r
  have lr : T.terminal l ≠ T.terminal r := child.distinct
  have lp : T.parent (T.terminal l) = split := child.left_parent
  have rp : T.parent (T.terminal r) = split := child.right_parent
  have below : T.level split < 1 := child.split_below_terminal
  have old : pairMeet G (V.keep.spin l,V.keep.spin r) = t :=
    (keptPairMeet V l r).trans ((terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ l r).trans
      (addressMeet_leaf_other T hL hR lr lp rp below 1))
  rcases a with ⟨i,w⟩
  refine ⟨old,?_,?_,?_⟩
  · intro hs
    change i = split at hs
    rw [fresh l,fresh r,hs]
    exact ⟨addressMeet_leaf_fromStem T hL lp below _,addressMeet_leaf_fromStem T hR rp below _⟩
  · intro hs
    change i = T.terminal l at hs
    rw [fresh l,fresh r,hs]
    exact ⟨addressMeet_leaf_same T _ _,addressMeet_leaf_other T hR hL lr.symm rp lp below _⟩
  · intro hs
    change i = T.terminal r at hs
    rw [fresh l,fresh r,hs]
    exact ⟨addressMeet_leaf_other T hL hR lr lp rp below _,addressMeet_leaf_same T _ _⟩

end SKUpper.Route
