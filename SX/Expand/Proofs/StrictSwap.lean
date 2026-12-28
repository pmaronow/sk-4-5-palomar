module
public import SX.Expand.Statements.StrictBase
public import KSitesImageClock
public import SitesCenter
public import KSitesProjection
public import PlacementComb
public import PlacementOrder
public import ShortThermalTreeNames
public import ShortThermalActiveSymmetry

namespace SKSharp.Expand.Proofs

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

private theorem comb_rename_aux {X Y : Type} (f : X → Y) (x y : X) (p : SKSharp.Heat.ClockLevel)
    (B : SKSharp.Heat.Placement.Observations X) :
    (SKSharp.Heat.Placement.combTree x y p B).rename f =
      SKSharp.Heat.Placement.combTree (f x) (f y) p (B.map fun z => (z.1, f z.2.1, f z.2.2)) := by
  induction B with
  | nil =>
    simp only [List.map_nil, SKSharp.Heat.Placement.comb_empty, scalarPairTree, CompactTree.rename,
      CompactForest.rename, CompactTree.rename_twig]
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [List.map_cons, SKSharp.Heat.Placement.comb_cons, CompactTree.rename, CompactForest.rename,
      CompactTree.rename_twig, ih]

private theorem comb_retime_aux {X : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (x y : X) (p : SKSharp.Heat.ClockLevel) (B : SKSharp.Heat.Placement.Observations X) :
    (SKSharp.Heat.Placement.combTree x y p B).retimeClocks g =
      SKSharp.Heat.Placement.combTree x y (g p) (B.map fun z => (g z.1, z.2.1, z.2.2)) := by
  induction B with
  | nil =>
    simp only [List.map_nil, SKSharp.Heat.Placement.comb_empty, scalarPairTree, CompactTree.retimeClocks,
      CompactForest.retimeClocks, CompactTree.twig]
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [List.map_cons, SKSharp.Heat.Placement.comb_cons, CompactTree.retimeClocks,
      CompactForest.retimeClocks, CompactTree.twig, ih]

private theorem jointPast_map_clock {j : ℕ} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (u : Fin j → Level) :
    (SKSharp.jointPast u).map (fun z => (g z.1, z.2.1, z.2.2)) = SKSharp.jointPast (fun k => g (u k)) := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private theorem jointPast_map_fix {j : ℕ} (f : Name (JointName j) → Name (JointName j))
    (hf : ∀ (k : Fin j) (b : Bool), f (Sum.inl (some k, b)) = Sum.inl (some k, b)) (u : Fin j → Level) :
    (SKSharp.jointPast u).map (fun z => (z.1, f z.2.1, f z.2.2)) = SKSharp.jointPast u := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  congr 1
  funext k
  simp [hf]

private def swapPerm (j i : ℕ) : Equiv.Perm (Name (JointName j)) :=
  Equiv.swap (Sum.inl ((none, false) : JointName j)) (mark i false) *
    Equiv.swap (Sum.inl ((none, true) : JointName j)) (mark i true)

private theorem swapPerm_A {j i : ℕ} :
    swapPerm j i (Sum.inl ((none, false) : JointName j)) = mark i false := by
  have h1 : (Sum.inl ((none, false) : JointName j) : Name (JointName j)) ≠
      Sum.inl ((none, true) : JointName j) := by
    simp
  have h2 : (Sum.inl ((none, false) : JointName j) : Name (JointName j)) ≠ mark i true :=
    Sum.inl_ne_inr
  unfold swapPerm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]

private theorem swapPerm_B {j i : ℕ} :
    swapPerm j i (Sum.inl ((none, true) : JointName j)) = mark i true := by
  have h1 : (mark i true : Name (JointName j)) ≠ Sum.inl ((none, false) : JointName j) :=
    Sum.inr_ne_inl
  have h2 : (mark i true : Name (JointName j)) ≠ mark i false := (mark_distinct i).symm
  unfold swapPerm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem swapPerm_fix {j i : ℕ} (o : JointName j) (ho1 : o ≠ (none, false))
    (ho2 : o ≠ (none, true)) :
    swapPerm j i (Sum.inl o) = Sum.inl o := by
  have h1 : (Sum.inl o : Name (JointName j)) ≠ Sum.inl ((none, false) : JointName j) :=
    fun h => ho1 (Sum.inl_injective h)
  have h2 : (Sum.inl o : Name (JointName j)) ≠ Sum.inl ((none, true) : JointName j) :=
    fun h => ho2 (Sum.inl_injective h)
  have h3 : (Sum.inl o : Name (JointName j)) ≠ mark i false := Sum.inl_ne_inr
  have h4 : (Sum.inl o : Name (JointName j)) ≠ mark i true := Sum.inl_ne_inr
  unfold swapPerm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h4, Equiv.swap_apply_of_ne_of_ne h1 h3]

private theorem swapPerm_some {j i : ℕ} (k : Fin j) (b : Bool) :
    swapPerm j i (Sum.inl (some k, b)) = Sum.inl (some k, b) :=
  swapPerm_fix (some k, b) (by simp) (by simp)

private theorem swapPerm_symm_X {j i : ℕ} :
    (swapPerm j i).symm (mark i false) = Sum.inl ((none, false) : JointName j) := by
  rw [Equiv.symm_apply_eq, swapPerm_A]

private theorem swapPerm_symm_Y {j i : ℕ} :
    (swapPerm j i).symm (mark i true) = Sum.inl ((none, true) : JointName j) := by
  rw [Equiv.symm_apply_eq, swapPerm_B]

private theorem swapPerm_symm_fix {j i : ℕ} (o : JointName j) (ho1 : o ≠ (none, false))
    (ho2 : o ≠ (none, true)) :
    (swapPerm j i).symm (Sum.inl o) = Sum.inl o :=
  (Equiv.symm_apply_eq (swapPerm j i)).mpr (swapPerm_fix o ho1 ho2).symm

private theorem swap_pointwise {j : ℕ} (D : Trial) (c : ℝ) (i : ℕ)
    (G : (JointName j → Configuration D.N) → ℝ)
    (hG : IgnoresMovingPair (D := D) G (none, false) (none, true))
    (w : Name (JointName j) → Configuration D.N) :
    (SKSharp.Heat.Sites.atPair i (fun y => w ((swapPerm j i).symm y)) - c) *
        G (SKSharp.Heat.Sites.old (fun y => w ((swapPerm j i).symm y))) =
      (overlap D.N (SKSharp.Heat.Sites.old w (none, false))
        (SKSharp.Heat.Sites.old w (none, true)) - c) * G (SKSharp.Heat.Sites.old w) := by
  have hGeq : G (SKSharp.Heat.Sites.old (fun y => w ((swapPerm j i).symm y))) =
      G (SKSharp.Heat.Sites.old w) :=
    hG _ _ (fun o ho1 ho2 => congrArg w (swapPerm_symm_fix o ho1 ho2))
  rw [hGeq]
  simp only [SKSharp.Heat.Sites.atPair, SKSharp.Heat.Sites.old, swapPerm_symm_X, swapPerm_symm_Y]

set_option maxHeartbeats 900000

public theorem StrictSwap : SKSharp.expStrictSwapStatement := by
  intro D hc ht j x chart G hG i
  have hTn : (SKSharp.jointTree x).labels.Nodup :=
    chart.names.symm ▸ (emptyNames (JointName j)).nodup
  have hU : (SKSharp.jointTree x).rename (swapPerm j i) =
      SKSharp.Heat.Placement.combTree (mark i false) (mark i true) x.2 (SKSharp.jointPast x.1) := by
    unfold SKSharp.jointTree
    rw [comb_rename_aux, swapPerm_A, swapPerm_B, jointPast_map_fix (swapPerm j i) swapPerm_some]
  have h0 : StrictAt 0 (SKSharp.Heat.Placement.combTree
      (Sum.inl ((none, false) : JointName j) : Name (JointName j))
      (Sum.inl ((none, true) : JointName j)) x.2 (SKSharp.jointPast x.1)) := by
    unfold StrictAt
    exact ⟨chart.before, chart.ordered⟩
  have hS : StrictAt 0 (SKSharp.Heat.Placement.combTree (mark i false) (mark i true) x.2
      (SKSharp.jointPast x.1)) :=
    (SKSharp.Heat.Placement.comb_order _ _ _ _ _).mpr
      ((SKSharp.Heat.Placement.comb_order _ _ _ _ _).mp h0)
  have hOrd : ((SKSharp.jointTree x).rename (swapPerm j i)).orderedForks := by
    rw [hU]
    exact hS.2
  have hUn : ((SKSharp.jointTree x).rename (swapPerm j i)).labels.Nodup := by
    rw [CompactTree.rename_labels]
    exact hTn.map (swapPerm j i).injective
  have hsep : ¬ ((SKSharp.jointTree x).rename (swapPerm j i)).shareLeaf (mark i false) (mark i true) := by
    have h := CompactTree.shareLeaf_rename (swapPerm j i) (swapPerm j i).injective (SKSharp.jointTree x)
      (Sum.inl ((none, false) : JointName j)) (Sum.inl ((none, true) : JointName j))
    rw [swapPerm_A, swapPerm_B] at h
    exact fun hh => chart.separate (h.mp hh)
  have hlev : ((SKSharp.jointTree x).rename (swapPerm j i)).sharedLevel (mark i false) (mark i true) =
      x.2 := by
    have h := CompactTree.sharedLevel_rename (swapPerm j i) (swapPerm j i).injective (SKSharp.jointTree x)
      (Sum.inl ((none, false) : JointName j)) (Sum.inl ((none, true) : JointName j))
    rw [swapPerm_A, swapPerm_B, chart.level] at h
    exact h
  have hscalar : (SKSharp.expStrictSpine D x).pairChart (mark i false) (mark i true) (varianceMap D x.2) =
      ((SKSharp.jointTree x).rename (swapPerm j i)).retimeClocks (varianceMap D) := by
    rw [hU, comb_retime_aux, jointPast_map_clock (varianceMap D) x.1]
    rfl
  rw [hscalar, SKSharp.Heat.Sites.scalarClockResponse_on_physical D hc ht G i _ hOrd hUn]
  simp only [hsep, ↓reduceIte]
  unfold SKSharp.Heat.Sites.response
  rw [hlev, CompactTree.namedEval_renameTree (trialCompleted D ht) D.profile.val D.s
    (SKSharp.jointTree x) (swapPerm j i) hTn]
  unfold SKSharp.jointExpect
  simp only [CompactTree.namedEval]
  apply integral_congr_ae
  filter_upwards [] with σ
  exact swap_pointwise D _ i G hG
    (SKSharp.Heat.CompactShape.readName
      (SKSharp.Heat.CompactShape.shapeOf (SKSharp.jointTree x)).1 σ)

end SKSharp.Expand.Proofs
