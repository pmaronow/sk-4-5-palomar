module
public import SX.Short.Statements.TwigCore

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Thermal SKSharp.Heat.MarkedNames
open scoped Classical InnerProductSpace

set_option maxHeartbeats 1000000

noncomputable section

variable {X ι : Type} {l : ℕ}

private theorem fold_plug (τ : ι → Level) (xs : List ι) (c : ι → Bool → CompactTree X)
    (T : CompactTree X) :
    (xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).plug T =
    xs.foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
      T := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldr_cons, Spine.plug, ih, CompactForest.append]

private theorem labels_fold (τ : ι → Level) (xs : List ι) (c : ι → Bool → CompactTree X) :
    (xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).labels =
    xs.foldr (fun i acc => (c i false).labels + (c i true).labels + acc) 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldr_cons, Spine.labels, CompactTree.forestLabels, ih, add_zero]

private theorem fold_add {M : ι → Bool → Multiset X} (xs : List ι) (T : Multiset X) :
    xs.foldr (fun i acc => M i false + M i true + acc) 0 + T =
      xs.foldr (fun i acc => M i false + M i true + acc) T := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    abel

private theorem mem_fold {M : ι → Bool → Multiset X} {T0 : Multiset X} (xs : List ι) (z : X) :
    z ∈ xs.foldr (fun i acc => M i false + M i true + acc) T0 ↔
      (∃ i ∈ xs, z ∈ M i false ∨ z ∈ M i true) ∨ z ∈ T0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldr_cons, Multiset.mem_add, Multiset.mem_add, ih]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with (hA | hB) | (⟨j, hj, hz⟩ | hT)
      · exact Or.inl ⟨i, List.mem_cons_self, Or.inl hA⟩
      · exact Or.inl ⟨i, List.mem_cons_self, Or.inr hB⟩
      · exact Or.inl ⟨j, List.mem_cons_of_mem i hj, hz⟩
      · exact Or.inr hT
    · rcases h with ⟨j, hj, hz⟩ | hT
      · rcases List.mem_cons.mp hj with rfl | hj'
        · rcases hz with hA | hB
          · exact Or.inl (Or.inl hA)
          · exact Or.inl (Or.inr hB)
        · exact Or.inr (Or.inl ⟨j, hj', hz⟩)
      · exact Or.inr (Or.inr hT)

private theorem nodup_fold {M : ι → Bool → Multiset X} {T0 : Multiset X} {xs : List ι}
    (hxs : xs.Nodup) (hT0 : T0.Nodup)
    (h1 : ∀ i ∈ xs, ∀ b, (M i b).Nodup)
    (h2 : ∀ i ∈ xs, ∀ j ∈ xs, ∀ b b' : Bool, ∀ z : X, (i, b) ≠ (j, b') → z ∈ M i b → z ∈ M j b' → False)
    (h3 : ∀ i ∈ xs, ∀ b : Bool, ∀ z : X, z ∈ M i b → z ∉ T0) :
    (xs.foldr (fun i acc => M i false + M i true + acc) T0).Nodup := by
  induction xs with
  | nil => exact hT0
  | cons i xs ih =>
    have hi : i ∉ xs := (List.nodup_cons.mp hxs).1
    have hxs' : xs.Nodup := (List.nodup_cons.mp hxs).2
    have ih' := ih hxs' (fun j hj b => h1 j (List.mem_cons_of_mem i hj) b)
      (fun j hj k hk b b' z hne hz hz' => h2 j (List.mem_cons_of_mem i hj) k
        (List.mem_cons_of_mem i hk) b b' z hne hz hz')
      (fun j hj b z hz => h3 j (List.mem_cons_of_mem i hj) b z hz)
    have hd1 : Disjoint (M i false) (M i true) := Multiset.disjoint_left.mpr fun hz hz' =>
      h2 i List.mem_cons_self i List.mem_cons_self false true _ (by simp) hz hz'
    have hcross : Disjoint (M i false + M i true)
        (xs.foldr (fun i acc => M i false + M i true + acc) T0) := by
      refine Multiset.disjoint_left.mpr fun {z} hz hz' => ?_
      rcases (mem_fold xs z).mp hz' with ⟨j, hj, hzj⟩ | hzT
      · have hne : ∀ b b' : Bool, (i, b) ≠ (j, b') := fun b b' h => by
          have hij : i = j := (Prod.mk.inj h).1
          exact hi (by rw [hij]; exact hj)
        rcases Multiset.mem_add.mp hz with hz | hz <;> rcases hzj with hzj | hzj
        · exact h2 i List.mem_cons_self j (List.mem_cons_of_mem i hj) false false z (hne _ _) hz hzj
        · exact h2 i List.mem_cons_self j (List.mem_cons_of_mem i hj) false true z (hne _ _) hz hzj
        · exact h2 i List.mem_cons_self j (List.mem_cons_of_mem i hj) true false z (hne _ _) hz hzj
        · exact h2 i List.mem_cons_self j (List.mem_cons_of_mem i hj) true true z (hne _ _) hz hzj
      · rcases Multiset.mem_add.mp hz with hz | hz
        · exact h3 i List.mem_cons_self false z hz hzT
        · exact h3 i List.mem_cons_self true z hz hzT
    exact Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨h1 i List.mem_cons_self false,
      h1 i List.mem_cons_self true, hd1⟩, ih', hcross⟩

private theorem mark_inj {O : Type} {i j : ℕ} {b b' : Bool}
    (h : (mark (O := O) i b) = mark j b') : i = j ∧ b = b' := by
  simpa only [mark, Sum.inr.injEq, Prod.mk.injEq] using h

private theorem arm_facts (e : SKSharp.Twig.Arm l) :
    e.x ≠ e.y ∧ e.old ≠ e.x ∧ e.old ≠ e.y ∧
    e.left ≠ e.x ∧ e.left ≠ e.y ∧ e.right ≠ e.x ∧ e.right ≠ e.y ∧ e.left ≠ e.right := by
  rcases e with ⟨slot, i, j, dist, side, swap, ex, ey⟩
  cases swap <;> cases ex <;> cases ey <;>
    simp [SKSharp.Twig.Arm.old, SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y,
      SKSharp.Twig.Arm.left, SKSharp.Twig.Arm.right, mark, dist, dist.symm]

private theorem arm_facts2 (e : SKSharp.Twig.Arm l) :
    e.left ≠ e.old ∧ e.right ≠ e.old ∧ (∃ q, e.left = Sum.inr q) ∧ (∃ q, e.right = Sum.inr q) := by
  rcases e with ⟨slot, i, j, dist, side, swap, ex, ey⟩
  cases swap <;> cases ex <;> cases ey <;>
    simp [SKSharp.Twig.Arm.old, SKSharp.Twig.Arm.left, SKSharp.Twig.Arm.right, mark]

private theorem frame_plug_eq (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (p : Level) (L R : CompactTree (SKSharp.Twig.Label l)) :
    (SKSharp.Twig.frame e τ U).plug
        (CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil))) =
      SKSharp.shortTwigTree τ e.slot e.side U p L R := by
  unfold SKSharp.Twig.frame SKSharp.shortTwigTree
  exact fold_plug τ (List.finRange l)
    (fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side then U
      else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) _

private theorem labels_tree_fold (τ : ι → Level) (xs : List ι) (c : ι → Bool → CompactTree X)
    (T0 : CompactTree X) :
    (xs.foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
      T0).labels =
    xs.foldr (fun i acc => (c i false).labels + (c i true).labels + acc) T0.labels := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldr_cons, CompactTree.labels, CompactTree.forestLabels, ih, add_zero, add_assoc]

private theorem sharedLevel_chain (τ : ι → Level) (c : ι → Bool → CompactTree X) (T0 : CompactTree X)
    (slot : ι) (a b : X) (xs : List ι) (hxs : xs.Nodup) (hs : slot ∈ xs)
    (hA_tw : ∀ i, i ≠ slot → ∀ d, a ∉ (c i d).labels)
    (hA_T0 : a ∉ T0.labels) (hB_T0 : b ∈ T0.labels)
    (hA_U : ∃ d, a ∈ (c slot d).labels)
    (hB_U : ∀ d, b ∉ (c slot d).labels) :
    (xs.foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
      T0).sharedLevel a b = τ slot := by
  induction xs with
  | nil => simp at hs
  | cons i xs ih =>
    have hi : i ∉ xs := (List.nodup_cons.mp hxs).1
    have hxs' : xs.Nodup := (List.nodup_cons.mp hxs).2
    have hB_N : ∀ ys : List ι, b ∈ (ys.foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
          T0).labels := by
      intro ys
      rw [labels_tree_fold]
      exact (mem_fold (M := fun i d => (c i d).labels) (T0 := T0.labels) ys b).mpr (Or.inr hB_T0)
    have hnotN : ∀ ys : List ι, (∀ j ∈ ys, j ≠ slot) → a ∉ (ys.foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
          T0).labels := by
      intro ys hys hmem
      rw [labels_tree_fold] at hmem
      rcases (mem_fold (M := fun i d => (c i d).labels) (T0 := T0.labels) ys a).mp hmem with
        ⟨j, hj, hz | hz⟩ | hz
      · exact hA_tw j (hys j hj) false hz
      · exact hA_tw j (hys j hj) true hz
      · exact hA_T0 hz
    have hmemN : slot ∈ xs → a ∈ (xs.foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
          T0).labels := by
      intro hsx
      obtain ⟨d, hd⟩ := hA_U
      rw [labels_tree_fold]
      refine (mem_fold (M := fun i d => (c i d).labels) (T0 := T0.labels) xs a).mpr
        (Or.inl ⟨slot, hsx, ?_⟩)
      cases d
      · exact Or.inl hd
      · exact Or.inr hd
    by_cases his : i = slot
    · subst his
      have hn := hnotN xs (fun j hj hj' => hi (hj' ▸ hj))
      have h1 : ¬(a ∈ (c i false).labels ∧ b ∈ (c i false).labels) := fun h => hB_U false h.2
      have h2 : ¬(a ∈ (c i true).labels ∧ b ∈ (c i true).labels) := fun h => hB_U true h.2
      have h3 : ¬(a ∈ (xs.foldr (fun i T' => CompactTree.fork (τ i)
          (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
            T0).labels ∧ b ∈ (xs.foldr (fun i T' => CompactTree.fork (τ i)
          (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
            T0).labels) := fun h => hn h.1
      simp [List.foldr_cons, CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, h3]
    · have hs' : slot ∈ xs := (List.mem_cons.mp hs).resolve_left (Ne.symm his)
      have ih' := ih hxs' hs'
      have h1 : ¬(a ∈ (c i false).labels ∧ b ∈ (c i false).labels) :=
        fun h => hA_tw i his false h.1
      have h2 : ¬(a ∈ (c i true).labels ∧ b ∈ (c i true).labels) :=
        fun h => hA_tw i his true h.1
      have h3 : (a ∈ (xs.foldr (fun i T' => CompactTree.fork (τ i)
          (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
            T0).labels ∧ b ∈ (xs.foldr (fun i T' => CompactTree.fork (τ i)
          (CompactForest.cons (c i false) (CompactForest.cons (c i true) (CompactForest.cons T' CompactForest.nil))))
            T0).labels) := ⟨hmemN hs', hB_N xs⟩
      simpa [List.foldr_cons, CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, h3] using ih'

mutual
private theorem tree_clockOrdered (a : Level) :
    ∀ (T : CompactTree X), T.orderedForks → (∀ q cs, T = CompactTree.fork q cs → a < q) →
      CompactShape.clockOrdered a (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
  | CompactTree.leaf _, _, _ => trivial
  | CompactTree.fork q cs, ho, hb =>
    ⟨(hb q cs rfl).le, forest_clockOrdered q cs ho⟩

private theorem forest_clockOrdered (q : Level) :
    ∀ (cs : CompactForest X), CompactTree.orderedForest q cs →
      CompactShape.forestClockOrdered q (CompactShape.forestShapeOf cs).1 (CompactShape.forestShapeOf cs).2
  | CompactForest.nil, _ => trivial
  | CompactForest.cons t ts, h =>
    ⟨tree_clockOrdered q t h.2.1 (fun q' cs' hq => h.1 q' cs' hq),
      forest_clockOrdered q ts h.2.2⟩
end

private theorem clock_piece (q : Level) (T U : CompactTree X) (hU : U.orderedForks)
    (hT : (T = U ∧ ∀ qq cs, U = CompactTree.fork qq cs → q < qq) ∨
      ∃ x, T = CompactTree.twig x) :
    CompactShape.clockOrdered q (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2 := by
  rcases hT with ⟨rfl, hb⟩ | ⟨x, rfl⟩
  · exact tree_clockOrdered q _ hU hb
  · trivial

private theorem level_zero_le (q : Level) : (0 : Level) ≤ q := by
  show (0 : ℝ) ≤ (q : ℝ)
  exact q.2.1

private theorem ordered_fold (τ : ι → Level) (c : ι → Bool → CompactTree X) (a : Level)
    (xs : List ι) (hpair : xs.Pairwise (fun i j => τ i ≤ τ j)) (ha : ∀ i ∈ xs, a ≤ τ i) :
    (xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).ordered a := by
  induction xs generalizing a with
  | nil => trivial
  | cons i xs ih =>
    have hp := List.pairwise_cons.mp hpair
    simp only [List.foldr_cons, SKSharp.Heat.Spine.ordered]
    exact ⟨ha i List.mem_cons_self, ih (τ i) hp.2 (fun j hj => hp.1 j hj)⟩

private theorem sideOrdered_fold (τ : ι → Level) (c : ι → Bool → CompactTree X) (xs : List ι)
    (hside : ∀ i ∈ xs, ∀ d, CompactShape.clockOrdered (τ i)
      (CompactShape.shapeOf (c i d)).1 (CompactShape.shapeOf (c i d)).2) :
    (xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).sideOrdered := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    simp only [List.foldr_cons, SKSharp.Heat.Spine.sideOrdered]
    exact ⟨⟨hside i List.mem_cons_self false, hside i List.mem_cons_self true, trivial⟩, trivial,
      ih (fun j hj d => hside j (List.mem_cons_of_mem i hj) d)⟩

private theorem cut_fold (τ : ι → Level) (c : ι → Bool → CompactTree X) (p : Level)
    (xs : List ι) (hτ : ∀ i ∈ xs, τ i ≤ p) (a : Level) (ha : a ≤ p) :
    ((xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).cut a) ≤ p := by
  induction xs generalizing a with
  | nil => exact ha
  | cons i xs ih =>
    simp only [List.foldr_cons, SKSharp.Heat.Spine.cut]
    exact ih (fun j hj => hτ j (List.mem_cons_of_mem i hj)) (τ i) (hτ i List.mem_cons_self)

private theorem frame_clockOrdered (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (hτ : Monotone τ) (p : Level) (hp : ∀ i, τ i ≤ p)
    (hUo : U.orderedForks) (hUb : SKSharp.Heat.Sites.Before (τ e.slot) U)
    (A B : Multiset (SKSharp.Twig.Label l)) :
    CompactShape.clockOrdered 0 (CompactShape.shapeOf ((SKSharp.Twig.frame e τ U).plug
      (CompactTree.fork p (CompactForest.cons (CompactTree.leaf A)
        (CompactForest.cons (CompactTree.leaf B) CompactForest.nil))))).1
      (CompactShape.shapeOf ((SKSharp.Twig.frame e τ U).plug
      (CompactTree.fork p (CompactForest.cons (CompactTree.leaf A)
        (CompactForest.cons (CompactTree.leaf B) CompactForest.nil))))).2 := by
  have hsort : (List.finRange l).Pairwise (fun i j => τ i ≤ τ j) :=
    (List.pairwise_lt_finRange l).imp (fun h => hτ h.le)
  have hside : ∀ i ∈ List.finRange l, ∀ d : Bool, CompactShape.clockOrdered (τ i)
      (CompactShape.shapeOf (if i = e.slot ∧ d = e.side then U
        else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l))).1
      (CompactShape.shapeOf (if i = e.slot ∧ d = e.side then U
        else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l))).2 := by
    intro i _ d
    by_cases h : i = e.slot ∧ d = e.side
    · exact clock_piece (τ i) (if i = e.slot ∧ d = e.side then U
          else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) U hUo
        (Or.inl ⟨by simp [h], fun qq cs hq => by rw [h.1]; exact hUb qq cs hq⟩)
    · exact clock_piece (τ i) (if i = e.slot ∧ d = e.side then U
          else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) U hUo
        (Or.inr ⟨(Sum.inl (some i, d) : SKSharp.Twig.Label l), by simp [h]⟩)
  rw [SKSharp.Heat.Spine.clockOrdered_plug]
  refine ⟨?_, ?_, ?_⟩
  · exact ordered_fold τ (fun i d => if i = e.slot ∧ d = e.side then U
      else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) 0 (List.finRange l) hsort
      (fun i _ => level_zero_le _)
  · exact sideOrdered_fold τ (fun i d => if i = e.slot ∧ d = e.side then U
      else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) (List.finRange l) hside
  · exact ⟨cut_fold τ (fun i d => if i = e.slot ∧ d = e.side then U
      else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) p (List.finRange l)
      (fun i _ => hp i) 0 (level_zero_le _), trivial, trivial, trivial⟩

private theorem arm_inl (e : SKSharp.Twig.Arm l) :
    (∀ q, e.x ≠ Sum.inl q) ∧ (∀ q, e.y ≠ Sum.inl q) ∧
    (∀ q, e.left ≠ Sum.inl q) ∧ (∀ q, e.right ≠ Sum.inl q) := by
  rcases e with ⟨slot, i, j, dist, side, swap, ex, ey⟩
  cases swap <;> cases ex <;> cases ey <;>
    simp [SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y, SKSharp.Twig.Arm.left,
      SKSharp.Twig.Arm.right, mark]

private abbrev twoLeaves (e : SKSharp.Twig.Arm l) (p : Level) : CompactTree (SKSharp.Twig.Label l) :=
  CompactTree.fork p (CompactForest.cons (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
    (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0)) CompactForest.nil))

private theorem frame_plug_fold (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (p : Level) :
    (SKSharp.Twig.frame e τ U).plug (twoLeaves e p) =
      (List.finRange l).foldr (fun i T' => CompactTree.fork (τ i)
        (CompactForest.cons ((fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side then U
            else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) i false)
          (CompactForest.cons ((fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side then U
            else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) i true)
            (CompactForest.cons T' CompactForest.nil))))
        (twoLeaves e p) := by
  unfold SKSharp.Twig.frame
  exact fold_plug τ (List.finRange l) (fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side then U
    else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) (twoLeaves e p)

private theorem sharedLevel_frame (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (p : Level)
    (a b : SKSharp.Twig.Label l) (ha : a = e.x ∨ a = e.y) (hb : b = e.left ∨ b = e.right) :
    ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).sharedLevel a b = τ e.slot := by
  obtain ⟨hxy, hox, hoy, hlx, hly, hrx, hry, hlr⟩ := arm_facts e
  obtain ⟨hlo, hro, ⟨ql, hql⟩, ⟨qr, hqr⟩⟩ := arm_facts2 e
  obtain ⟨hxI, hyI, hlI, hrI⟩ := arm_inl e
  rw [frame_plug_fold]
  refine sharedLevel_chain τ (fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side then U
    else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) (twoLeaves e p) e.slot a b
    (List.finRange l) (List.nodup_finRange l) (List.mem_finRange _) ?_ ?_ ?_ ?_ ?_
  · intro i hi d
    rcases ha with rfl | rfl <;>
      simp [hi, CompactTree.twig, CompactTree.labels, hxI, hyI]
  · rcases ha with rfl | rfl <;>
      simp [CompactTree.labels, CompactTree.forestLabels, hxI, hyI,
        Ne.symm hlx, Ne.symm hly, Ne.symm hrx, Ne.symm hry]
  · rcases hb with rfl | rfl <;>
      simp [CompactTree.labels, CompactTree.forestLabels]
  · refine ⟨e.side, ?_⟩
    rcases ha with rfl | rfl <;> simp [hU]
  · intro d
    rcases hb with rfl | rfl <;> by_cases hd : d = e.side <;>
      simp [hd, hU, CompactTree.twig, CompactTree.labels, hlI, hrI, hlx, hly, hrx, hry]

private theorem omits_fold (τ : ι → Level) (xs : List ι) (c : ι → Bool → CompactTree X) (z : X)
    (hz : ∀ i ∈ xs, ∀ d, z ∉ (c i d).labels) :
    (xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).omitsOutside z := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    have h0 := hz i List.mem_cons_self false
    have h1 := hz i List.mem_cons_self true
    simp only [List.foldr_cons, SKSharp.Heat.Spine.omitsOutside]
    refine ⟨?_, ih (fun j hj d => hz j (List.mem_cons_of_mem i hj) d), ?_⟩
    · simp [CompactTree.forestLabels, h0, h1]
    · simp [CompactTree.forestLabels]

private theorem frame_nodup_gen (τ : ι → Level) (c : ι → Bool → CompactTree X) (xs : List ι)
    (hxs : xs.Nodup) (T0 : CompactTree X) (hT0 : T0.labels.Nodup)
    (h1 : ∀ i ∈ xs, ∀ d, (c i d).labels.Nodup)
    (h2 : ∀ i ∈ xs, ∀ j ∈ xs, ∀ b b' : Bool, ∀ z : X, (i, b) ≠ (j, b') →
      z ∈ (c i b).labels → z ∈ (c j b').labels → False)
    (h3 : ∀ i ∈ xs, ∀ b : Bool, ∀ z : X, z ∈ (c i b).labels → z ∉ T0.labels) :
    ((xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).plug T0).labels.Nodup := by
  rw [Spine.plug_labels, labels_fold, fold_add (M := fun i d => (c i d).labels)]
  exact nodup_fold (M := fun i d => (c i d).labels) hxs hT0 h1 h2 h3

private theorem frame_nodup (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (U : SKSharp.Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (p : Level) :
    ((SKSharp.Twig.frame e τ U).plug (CompactTree.fork p
      (CompactForest.cons (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
        (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
          CompactForest.nil)))).labels.Nodup := by
  obtain ⟨hxy, hox, hoy, hlx, hly, hrx, hry, hlr⟩ := arm_facts e
  obtain ⟨hlo, hro, ⟨ql, hql⟩, ⟨qr, hqr⟩⟩ := arm_facts2 e
  have hT0 : (CompactTree.fork p (CompactForest.cons
      (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
      (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
        CompactForest.nil))).labels.Nodup := by
    simp only [CompactTree.labels, CompactTree.forestLabels, add_zero]
    rw [Multiset.nodup_add]
    refine ⟨?_, ?_, Multiset.disjoint_left.mpr ?_⟩
    · simp [hql, Multiset.nodup_cons]
    · simp [hqr, Multiset.nodup_cons]
    · intro z hz hz'
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with h' | h' <;>
        simp_all [SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y, SKSharp.Twig.Arm.old, mark]
  refine frame_nodup_gen τ (fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side then U
    else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) (List.finRange l)
    (List.nodup_finRange l) _ hT0 ?_ ?_ ?_
  · intro i _ d
    try dsimp only
    split_ifs
    · rw [hU]
      simp [hox, hoy, hxy, Multiset.nodup_cons]
    · simp [CompactTree.twig, CompactTree.labels]
  · intro i _ j _ b b' z hne hz hz'
    try dsimp only at hz hz'
    split_ifs at hz hz' with h1 h2 h2
    · exact hne (by rw [h1.1, h1.2, h2.1, h2.2])
    · simp_all [CompactTree.twig, CompactTree.labels, SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y,
        SKSharp.Twig.Arm.old, mark]
    · simp_all [CompactTree.twig, CompactTree.labels, SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y,
        SKSharp.Twig.Arm.old, mark]
    · simp_all [CompactTree.twig, CompactTree.labels, SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y,
        SKSharp.Twig.Arm.old, mark]
  · intro i _ b z hz hzT
    try dsimp only at hz
    split_ifs at hz with hc
    · rw [hU] at hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add, Multiset.mem_cons,
        Multiset.notMem_zero, add_zero, or_false] at hzT
      rcases hz with h1 | h1 | h1 <;> rcases hzT with h2 | h2 | h2 | h2 <;>
        simp_all [CompactTree.labels, CompactTree.forestLabels, SKSharp.Twig.Arm.x,
          SKSharp.Twig.Arm.y, SKSharp.Twig.Arm.old, mark, ne_comm]
    · simp_all [CompactTree.twig, CompactTree.labels, CompactTree.forestLabels,
        SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y, SKSharp.Twig.Arm.old, mark]

private theorem shareLeaf_frame_false (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (p : Level)
    (a b : SKSharp.Twig.Label l) (ha : a = e.x ∨ a = e.y) (hb : b = e.left ∨ b = e.right) :
    ¬ ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).shareLeaf a b := by
  obtain ⟨hxy, hox, hoy, hlx, hly, hrx, hry, hlr⟩ := arm_facts e
  obtain ⟨hlo, hro, ⟨ql, hql⟩, ⟨qr, hqr⟩⟩ := arm_facts2 e
  obtain ⟨hxI, hyI, hlI, hrI⟩ := arm_inl e
  have hom : (SKSharp.Twig.frame e τ U).omitsOutside b := by
    unfold SKSharp.Twig.frame
    refine omits_fold τ (List.finRange l) (fun (i : Fin l) (d : Bool) => if i = e.slot ∧ d = e.side
      then U else CompactTree.twig (Sum.inl (some i, d) : SKSharp.Twig.Label l)) b ?_
    intro i _ d
    by_cases hd : i = e.slot ∧ d = e.side
    · simp only [hd, and_self, ite_true]
      rw [hU]
      rcases hb with rfl | rfl <;> simp [hlo, hro, hlx, hly, hrx, hry]
    · rcases hb with rfl | rfl <;> simp [hd, CompactTree.twig, CompactTree.labels, hlI, hrI]
  intro h
  rw [SKSharp.Heat.Spine.shareLeaf_plug _ _ _ _ hom] at h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [CompactTree.shareLeaf, CompactTree.shareLeafForest, hxI, hyI,
      Ne.symm hlx, Ne.symm hly, Ne.symm hrx, Ne.symm hry] at h

private abbrev partI (e : SKSharp.Twig.Arm l) : SKSharp.Twig.Label l :=
  if e.swap then e.right else e.left

private abbrev partJ (e : SKSharp.Twig.Arm l) : SKSharp.Twig.Label l :=
  if e.swap then e.left else e.right

private theorem partI_cases (e : SKSharp.Twig.Arm l) :
    partI e = e.left ∨ partI e = e.right := by
  by_cases h : e.swap = true
  · exact Or.inr (by simp [partI, h])
  · exact Or.inl (by simp [partI, h])

private theorem partJ_cases (e : SKSharp.Twig.Arm l) :
    partJ e = e.left ∨ partJ e = e.right := by
  by_cases h : e.swap = true
  · exact Or.inl (by simp [partJ, h])
  · exact Or.inr (by simp [partJ, h])

private theorem pair_i (e : SKSharp.Twig.Arm l) :
    (mark e.i false = e.x ∧ mark e.i true = partI e) ∨
      (mark e.i false = partI e ∧ mark e.i true = e.x) := by
  rcases e with ⟨slot, i, j, dist, side, swap, ex, ey⟩
  cases swap <;> cases ex <;>
    simp [partI, SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.left, SKSharp.Twig.Arm.right, mark]

private theorem pair_j (e : SKSharp.Twig.Arm l) :
    (mark e.j false = e.y ∧ mark e.j true = partJ e) ∨
      (mark e.j false = partJ e ∧ mark e.j true = e.y) := by
  rcases e with ⟨slot, i, j, dist, side, swap, ex, ey⟩
  cases swap <;> cases ey <;>
    simp [partJ, SKSharp.Twig.Arm.y, SKSharp.Twig.Arm.left, SKSharp.Twig.Arm.right, mark]

private theorem overlap_symm (D : Trial) (σ τ : Configuration D.N) :
    overlap D.N σ τ = overlap D.N τ σ := by
  rw [← Path.spin_overlap D, ← Path.spin_overlap D, real_inner_comm]

private theorem fluct_pair (D : Trial) (e : SKSharp.Twig.Arm l)
    (τ : Fin l → Level) (U : SKSharp.Twig.Tree l) (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0)
    (p : Level) (k : ℕ) (a P : SKSharp.Twig.Label l) (ha : a = e.x ∨ a = e.y)
    (hP : P = e.left ∨ P = e.right) (w : SKSharp.Twig.Label l → Configuration D.N)
    (hx : (mark k false = a ∧ mark k true = P) ∨ (mark k false = P ∧ mark k true = a)) :
    SKSharp.Heat.Sites.markedFluctuation D k ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)) w =
      SKSharp.Heat.Sites.atPair k w - expectedSelfOverlap D (τ e.slot) := by
  unfold SKSharp.Heat.Sites.markedFluctuation
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hns : ¬ ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).shareLeaf (mark k false)
        (mark k true) := by
      rw [h1, h2]
      exact shareLeaf_frame_false e τ U hU p _ _ ha hP
    have hsl : ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).sharedLevel (mark k false)
        (mark k true) = τ e.slot := by
      rw [h1, h2]
      exact sharedLevel_frame e τ U hU p _ _ ha hP
    simp only [hns, hsl, ite_false]
  · have hns : ¬ ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).shareLeaf (mark k false)
        (mark k true) := by
      rw [h1, h2]
      intro h
      exact shareLeaf_frame_false e τ U hU p _ _ ha hP ((CompactTree.shareLeaf_comm _ _ _).mp h)
    have hsl : ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).sharedLevel (mark k false)
        (mark k true) = τ e.slot := by
      rw [h1, h2, CompactTree.sharedLevel_comm]
      exact sharedLevel_frame e τ U hU p _ _ ha hP
    simp only [hns, hsl, ite_false]

private theorem prod_two_draws {C : Type} [Fintype C] [MeasurableSpace C]
    [MeasurableSingletonClass C] (μ : Measure C) [IsProbabilityMeasure μ] (f g : C → ℝ) :
    (∫ r, f r.1 * g r.2.1 ∂(μ.prod (μ.prod (Measure.dirac ())))) =
      (∫ σ, f σ ∂μ) * (∫ σ, g σ ∂μ) := by
  rw [integral_prod _ Integrable.of_finite]
  have h1 : ∀ x : C, (∫ s, f x * g s.1 ∂(μ.prod (Measure.dirac ()))) = f x * ∫ σ, g σ ∂μ := by
    intro x
    rw [integral_const_mul, integral_prod _ Integrable.of_finite]
    simp
  simp_rw [h1]
  rw [integral_mul_const]

private theorem two_leaf_integral (D : Trial) (p : Level) (A B : Multiset X) (ω : Sample D)
    (f g : Configuration D.N → ℝ) :
    (∫ r, f r.1 * g r.2.1 ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω)) =
      (∫ σ, f σ ∂Path.draw D p ω) * (∫ σ, g σ ∂Path.draw D p ω) := by
  have hfor : trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω =
      (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) p
          (vectorTrialObservation D p ω.1)).prod
        ((cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) p
          (vectorTrialObservation D p ω.1)).prod (Measure.dirac ())) := by
    have hm1 := trialForestKernel_markov D p
      (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil) ((), ())
    have hm2 := trialTreeKernel_markov D p (CompactShape.leaf A) ()
    have hm0 := trialForestKernel_markov (X := X) D p CompactForestShape.nil ()
    have hm3 := trialTreeKernel_markov D p (CompactShape.leaf B) ()
    unfold trialPathForest
    rw [Kernel.comap_apply, trialForestKernel, Kernel.prod_apply, trialForestKernel,
      Kernel.prod_apply]
    simp only [trialTreeKernel]
    rfl
  have hdr : Path.draw D p ω = cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
      (oldTimeBound D) p (vectorTrialObservation D p ω.1) := rfl
  rw [hfor, hdr]
  exact prod_two_draws _ f g

private theorem draw_overlap_mean (D : Trial) (hρ : 0 < D.ρ) (p : Level)
    (σx : Configuration D.N) (c : ℝ) :
    ∀ᵐ ω ∂Path.law D, (∫ σ, (overlap D.N σx σ - c) ∂Path.draw D p ω) =
      ⟪Path.unitSpin D σx, Path.x D p ω⟫_ℝ - c := by
  filter_upwards [SKSharp.Energy.drawUnitSpin_eq_x D hρ p] with ω hω
  have hω' : (∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) = Path.x D p ω := hω
  have hsp : ∀ σ, overlap D.N σx σ = ⟪Path.unitSpin D σx, Path.unitSpin D σ⟫_ℝ :=
    fun σ => (Path.spin_overlap D σx σ).symm
  simp only [hsp]
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
    integral_inner Integrable.of_finite, hω', probReal_univ, one_smul]

private theorem readName_two_left (D : Trial) (A B : Multiset X) (x : X) (hx : x ∈ A)
    (hc : (A + B).count x ≤ 1)
    (r : ForestOutcome (Configuration D.N)
      (CompactForestShape.cons (CompactShape.leaf A)
        (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))) :
    readName (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf A)
      (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))) r x = r.1 := by
  have hc' : (shapeLabels (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf A)
      (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil)))).count x ≤ 1 := by
    simpa [shapeLabels, forestShapeLabels] using hc
  exact readName_of_occurs _ r x hc' (.inl ⟨hx, rfl⟩)

private theorem readName_two_right (D : Trial) (A B : Multiset X) (x : X) (hx : x ∈ B)
    (hc : (A + B).count x ≤ 1)
    (r : ForestOutcome (Configuration D.N)
      (CompactForestShape.cons (CompactShape.leaf A)
        (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))) :
    readName (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf A)
      (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))) r x = r.2.1 := by
  have hc' : (shapeLabels (CompactShape.fork (CompactForestShape.cons (CompactShape.leaf A)
      (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil)))).count x ≤ 1 := by
    simpa [shapeLabels, forestShapeLabels] using hc
  exact readName_of_occurs _ r x hc' (.inr (.inl ⟨hx, rfl⟩))

private theorem mem_frame_labels (τ : ι → Level) (c : ι → Bool → CompactTree X) (xs : List ι)
    (z : X) :
    z ∈ (xs.foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (c i false) (CompactForest.cons (c i true) CompactForest.nil)) S
          CompactForest.nil)
      Spine.hole).labels ↔
      ∃ i ∈ xs, z ∈ (c i false).labels ∨ z ∈ (c i true).labels := by
  rw [labels_fold, ← add_zero (0 : Multiset X)]
  constructor
  · intro h
    rcases (mem_fold (M := fun i d => (c i d).labels) (T0 := 0) xs z).mp h with h' | h'
    · exact h'
    · exact absurd h' (Multiset.notMem_zero z)
  · rintro ⟨i, hi, h⟩
    exact (mem_fold (M := fun i d => (c i d).labels) (T0 := 0) xs z).mpr (Or.inl ⟨i, hi, h⟩)

private abbrev frameC (e : SKSharp.Twig.Arm l) (U : SKSharp.Twig.Tree l) (i : Fin l) (d : Bool) :
    CompactTree (SKSharp.Twig.Label l) :=
  if i = e.slot ∧ d = e.side then U else CompactTree.twig (Sum.inl (some i, d))

private abbrev sideSet (e : SKSharp.Twig.Arm l) : Finset (SKSharp.Twig.Label l) :=
  (Finset.univ : Finset (Fin l × Bool)).image
    (fun z => (Sum.inl (some z.1, z.2) : SKSharp.Twig.Label l)) ∪ {e.x, e.y}

private abbrev activeSet (e : SKSharp.Twig.Arm l) : Finset (SKSharp.Twig.Label l) :=
  {(Sum.inl (none, false) : SKSharp.Twig.Label l), Sum.inl (none, true), e.left, e.right}

private theorem sideSet_mem (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (x : SKSharp.Twig.Label l)
    (hx : x ∈ sideSet e) :
    x ∈ SKSharp.Heat.Spine.labels (SKSharp.Twig.frame e τ U) := by
  have hFr : SKSharp.Heat.Spine.labels (SKSharp.Twig.frame e τ U) =
      SKSharp.Heat.Spine.labels ((List.finRange l).foldr (fun i S => Spine.fork (τ i)
        (CompactForest.cons (frameC e U i false) (CompactForest.cons (frameC e U i true)
          CompactForest.nil)) S CompactForest.nil) Spine.hole) := rfl
  rw [hFr]
  rw [mem_frame_labels τ (frameC e U) (List.finRange l) x]
  rw [Finset.mem_union] at hx
  rcases hx with hx | hx
  · obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hx
    obtain ⟨i, b⟩ := z
    simp only at hz
    subst hz
    refine ⟨i, List.mem_finRange i, ?_⟩
    have key : Sum.inl (some i, b) ∈ (frameC e U i b).labels := by
      by_cases h : i = e.slot ∧ b = e.side
      · obtain ⟨rfl, rfl⟩ := h
        simp [frameC, hU, SKSharp.Twig.Arm.old]
      · simp [frameC, h, CompactTree.twig, CompactTree.labels]
    cases b
    · exact Or.inl key
    · exact Or.inr key
  · have key : ∀ d, d = e.side → x ∈ (frameC e U e.slot d).labels := by
      intro d hd
      subst hd
      have hx' : x ∈ U.labels := by
        rw [hU]
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [SKSharp.Twig.Arm.old]
      simpa [frameC] using hx'
    refine ⟨e.slot, List.mem_finRange _, ?_⟩
    rcases Bool.eq_false_or_eq_true e.side with h | h
    · exact Or.inr (key true h.symm)
    · exact Or.inl (key false h.symm)

private theorem activeSet_mem (e : SKSharp.Twig.Arm l) (x : SKSharp.Twig.Label l)
    (hx : x ∈ activeSet e) :
    x ∈ forestShapeLabels (forestShapeOf (CompactForest.cons
      (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
      (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
        CompactForest.nil))).1 := by
  simp only [activeSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [forestShapeLabels, forestShapeOf, shapeOf,
    shapeLabels]

private theorem leaves_nodup (e : SKSharp.Twig.Arm l) :
    ((e.left ::ₘ Sum.inl (none, false) ::ₘ 0) + (e.right ::ₘ Sum.inl (none, true) ::ₘ 0)).Nodup := by
  obtain ⟨hxy, hox, hoy, hlx, hly, hrx, hry, hlr⟩ := arm_facts e
  obtain ⟨hlo, hro, ⟨ql, hql⟩, ⟨qr, hqr⟩⟩ := arm_facts2 e
  rw [Multiset.nodup_add]
  refine ⟨?_, ?_, Multiset.disjoint_left.mpr ?_⟩
  · simp [hql, Multiset.nodup_cons]
  · simp [hqr, Multiset.nodup_cons]
  · intro z hz hz'
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h' | h' <;>
      simp_all [SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y, SKSharp.Twig.Arm.old, mark]

private theorem atPair_eq (D : Trial) (k : ℕ) (x P : SKSharp.Twig.Label l)
    (w : SKSharp.Twig.Label l → Configuration D.N)
    (h : (mark k false = x ∧ mark k true = P) ∨ (mark k false = P ∧ mark k true = x)) :
    SKSharp.Heat.Sites.atPair k w = overlap D.N (w x) (w P) := by
  unfold SKSharp.Heat.Sites.atPair
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, overlap_symm]

private def psi2 (D : Trial) (G : JointTest l D.N) (e : SKSharp.Twig.Arm l)
    (τ : Fin l → Level) (w : SKSharp.Twig.Label l → Configuration D.N) : ℝ :=
  G (fun o => w (Sum.inl o)) *
    ((overlap D.N (w e.x) (w (partI e)) - expectedSelfOverlap D (τ e.slot)) *
      (overlap D.N (w e.y) (w (partJ e)) - expectedSelfOverlap D (τ e.slot)))

private def extAss (D : Trial) (e : SKSharp.Twig.Arm l)
    (v : Assignment (Configuration D.N) (sideSet e))
    (a : Assignment (Configuration D.N) (activeSet e)) (z : SKSharp.Twig.Label l) :
    Configuration D.N :=
  if h : z ∈ sideSet e then v ⟨z, h⟩
  else if h' : z ∈ activeSet e then a ⟨z, h'⟩ else default

private theorem extAss_restr (D : Trial) (e : SKSharp.Twig.Arm l)
    (w : SKSharp.Twig.Label l → Configuration D.N) (z : SKSharp.Twig.Label l)
    (hz : z ∈ sideSet e ∨ z ∈ activeSet e) :
    extAss D e (fun x : sideSet e => w x) (fun x : activeSet e => w x) z = w z := by
  unfold extAss
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact (hz.elim h1 h2).elim

private theorem inl_mem (e : SKSharp.Twig.Arm l) (o : Option (Fin l) × Bool) :
    (Sum.inl o : SKSharp.Twig.Label l) ∈ sideSet e ∨ (Sum.inl o : SKSharp.Twig.Label l) ∈ activeSet e := by
  obtain ⟨i, b⟩ := o
  cases i with
  | none =>
    cases b
    · exact Or.inr (by simp [activeSet])
    · exact Or.inr (by simp [activeSet])
  | some i =>
    exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩))

private theorem productMoment_eq_psi2 (D : Trial) (hρ : 0 < D.ρ) (G : JointTest l D.N)
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (U : SKSharp.Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (p : Level) :
    SKSharp.Heat.Sites.productMoment D hρ G {e.i, e.j}
      ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)) =
    ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).namedEval (trialCompleted D hρ)
      D.profile.val D.s (psi2 D G e τ) := by
  unfold SKSharp.Heat.Sites.productMoment
  congr 1
  funext w
  rw [Finset.prod_pair e.distinct, fluct_pair D e τ U hU p e.i e.x (partI e) (Or.inl rfl)
    (partI_cases e) w (pair_i e), fluct_pair D e τ U hU p e.j e.y (partJ e) (Or.inr rfl)
    (partJ_cases e) w (pair_j e)]
  rw [atPair_eq D e.i e.x (partI e) w (pair_i e), atPair_eq D e.j e.y (partJ e) w (pair_j e)]
  rfl

private theorem psi2_restr (D : Trial) (G : JointTest l D.N) (e : SKSharp.Twig.Arm l)
    (τ : Fin l → Level) (w : SKSharp.Twig.Label l → Configuration D.N) :
    psi2 D G e τ w = psi2 D G e τ (extAss D e (fun x : sideSet e => w x)
      (fun x : activeSet e => w x)) := by
  have hx : e.x ∈ sideSet e := Finset.mem_union_right _ (by simp)
  have hy : e.y ∈ sideSet e := Finset.mem_union_right _ (by simp)
  have hpi : partI e ∈ activeSet e := by
    rcases partI_cases e with h | h <;> rw [h] <;> simp [activeSet]
  have hpj : partJ e ∈ activeSet e := by
    rcases partJ_cases e with h | h <;> rw [h] <;> simp [activeSet]
  have hG : G (fun o => w (Sum.inl o)) = G (fun o => extAss D e (fun x : sideSet e => w x)
      (fun x : activeSet e => w x) (Sum.inl o)) :=
    congrArg G (funext fun o => (extAss_restr D e w _ (inl_mem e o)).symm)
  unfold psi2
  rw [hG, extAss_restr D e w _ (Or.inl hx), extAss_restr D e w _ (Or.inl hy),
    extAss_restr D e w _ (Or.inr hpi), extAss_restr D e w _ (Or.inr hpj)]

private theorem named_sep (D : Trial) (hρ : 0 < D.ρ) (G : JointTest l D.N)
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (hτ : Monotone τ) (U : SKSharp.Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (hUo : U.orderedForks)
    (hUb : SKSharp.Heat.Sites.Before (τ e.slot) U) (p : Level) (hp : ∀ i, τ i ≤ p) :
    ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).namedEval (trialCompleted D hρ)
      D.profile.val D.s (psi2 D G e τ) =
    ∫ ω, ∫ s, ∫ r, psi2 D G e τ (extAss D e
        (readNames (sideSet e) (CompactShape.fork (SKSharp.Twig.frame e τ U).sideShape) s)
        (readNames (activeSet e) (CompactShape.fork (forestShapeOf (CompactForest.cons
          (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
          (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
            CompactForest.nil))).1) r))
      ∂trialPathForest D p (forestShapeOf (CompactForest.cons
          (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
          (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
            CompactForest.nil))).1
        (forestShapeOf (CompactForest.cons
          (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
          (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
            CompactForest.nil))).2 ω
      ∂(SKSharp.Twig.frame e τ U).trialSideKernel D ω ∂physicalLaw D := by
  have hE : ∀ x ∈ sideSet e, x ∈ forestShapeLabels (SKSharp.Twig.frame e τ U).sideShape := by
    intro x hx
    rw [SKSharp.Heat.Spine.sideShape_labels]
    exact sideSet_mem e τ U hU x hx
  have hN := (SKSharp.Twig.frame e τ U).trialFork_namedEval_separate D hρ p
    (CompactForest.cons (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
      (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
        CompactForest.nil))
    (sideSet e) (activeSet e)
    (fun v a => psi2 D G e τ (extAss D e v a))
    (frame_clockOrdered e τ U hτ p hp hUo hUb _ _)
    (frame_nodup e τ U hU p) hE (activeSet_mem e)
  have hfun : psi2 D G e τ = fun w => (fun v a => psi2 D G e τ (extAss D e v a))
      (fun x : sideSet e => w x) (fun x : activeSet e => w x) := by
    funext w
    exact psi2_restr D G e τ w
  exact (congrArg (fun f => ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)).namedEval
    (trialCompleted D hρ) D.profile.val D.s f) hfun).trans hN

private abbrev readRec (D : Trial) (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (s : SKSharp.Heat.Spine.SideOutcome D.N (SKSharp.Twig.frame e τ U)) :
    SKSharp.Twig.Record D l :=
  ((fun i => (SKSharp.Twig.frame e τ U).readSide s (Sum.inl (some i.1, i.2))),
    fun d => (SKSharp.Twig.frame e τ U).readSide s (if d then e.y else e.x))

private theorem extAss_side (D : Trial) (e : SKSharp.Twig.Arm l)
    (v : Assignment (Configuration D.N) (sideSet e))
    (a : Assignment (Configuration D.N) (activeSet e)) (z : SKSharp.Twig.Label l)
    (hz : z ∈ sideSet e) : extAss D e v a z = v ⟨z, hz⟩ := by
  unfold extAss
  split_ifs
  rfl

private theorem extAss_active (D : Trial) (e : SKSharp.Twig.Arm l)
    (v : Assignment (Configuration D.N) (sideSet e))
    (a : Assignment (Configuration D.N) (activeSet e)) (z : SKSharp.Twig.Label l)
    (hz : z ∈ activeSet e) (hns : z ∉ sideSet e) : extAss D e v a z = a ⟨z, hz⟩ := by
  unfold extAss
  split_ifs
  rfl

private theorem partI_mem (e : SKSharp.Twig.Arm l) : partI e ∈ activeSet e := by
  rcases partI_cases e with h | h <;> rw [h] <;> simp [activeSet]

private theorem partJ_mem (e : SKSharp.Twig.Arm l) : partJ e ∈ activeSet e := by
  rcases partJ_cases e with h | h <;> rw [h] <;> simp [activeSet]

private theorem notside (e : SKSharp.Twig.Arm l) (P : SKSharp.Twig.Label l)
    (hI : ∀ q, P ≠ Sum.inl q) (hx : P ≠ e.x) (hy : P ≠ e.y) : P ∉ sideSet e := by
  intro hmem
  simp only [sideSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with ⟨z, hz⟩ | hmem | hmem
  · exact hI _ hz.symm
  · exact hx hmem
  · exact hy hmem

private theorem partI_not_side (e : SKSharp.Twig.Arm l) : partI e ∉ sideSet e := by
  obtain ⟨hxy, hox, hoy, hlx, hly, hrx, hry, hlr⟩ := arm_facts e
  obtain ⟨hxI, hyI, hlI, hrI⟩ := arm_inl e
  rcases partI_cases e with h | h <;> rw [h]
  · exact notside e _ hlI hlx hly
  · exact notside e _ hrI hrx hry

private theorem partJ_not_side (e : SKSharp.Twig.Arm l) : partJ e ∉ sideSet e := by
  obtain ⟨hxy, hox, hoy, hlx, hly, hrx, hry, hlr⟩ := arm_facts e
  obtain ⟨hxI, hyI, hlI, hrI⟩ := arm_inl e
  rcases partJ_cases e with h | h <;> rw [h]
  · exact notside e _ hlI hlx hly
  · exact notside e _ hrI hrx hry

private theorem psi2_expand (D : Trial) (G : JointTest l D.N)
    (hG : SKSharp.Heat.Sites.IgnoresMovingPair (D := D) G (none, false) (none, true))
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (U : SKSharp.Twig.Tree l)
    (s : SKSharp.Heat.Spine.SideOutcome D.N (SKSharp.Twig.frame e τ U))
    (aa : Assignment (Configuration D.N) (activeSet e)) :
    psi2 D G e τ (extAss D e (readNames (sideSet e) (CompactShape.fork
        (SKSharp.Twig.frame e τ U).sideShape) s) aa) =
      G (SKSharp.Twig.lifted (readRec D e τ U s)) *
        ((overlap D.N ((SKSharp.Twig.frame e τ U).readSide s e.x) (aa ⟨partI e, partI_mem e⟩) -
            expectedSelfOverlap D (τ e.slot)) *
          (overlap D.N ((SKSharp.Twig.frame e τ U).readSide s e.y) (aa ⟨partJ e, partJ_mem e⟩) -
            expectedSelfOverlap D (τ e.slot))) := by
  have hx : e.x ∈ sideSet e := Finset.mem_union_right _ (by simp)
  have hy : e.y ∈ sideSet e := Finset.mem_union_right _ (by simp)
  have hGe : G (fun o => extAss D e (readNames (sideSet e) (CompactShape.fork
        (SKSharp.Twig.frame e τ U).sideShape) s) aa (Sum.inl o)) =
      G (SKSharp.Twig.lifted (readRec D e τ U s)) := by
    apply hG
    intro o h1 h2
    obtain ⟨i, b⟩ := o
    cases i with
    | none =>
      cases b
      · exact absurd rfl h1
      · exact absurd rfl h2
    | some i =>
      have hm : (Sum.inl (some i, b) : SKSharp.Twig.Label l) ∈ sideSet e :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩)
      rw [extAss_side D e _ _ _ hm]
      rfl
  unfold psi2
  rw [hGe, extAss_side D e _ _ _ hx, extAss_side D e _ _ _ hy,
    extAss_active D e _ _ _ (partI_mem e) (partI_not_side e),
    extAss_active D e _ _ _ (partJ_mem e) (partJ_not_side e)]
  rfl

private theorem two_leaf_overlap_pair (D : Trial) (hρ : 0 < D.ρ) (p : Level) (A B : Multiset X)
    (σx σy : Configuration D.N) (c : ℝ) :
    ∀ᵐ ω ∂Path.law D,
      (∫ r, (overlap D.N σx r.1 - c) * (overlap D.N σy r.2.1 - c) ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω)) =
        (⟪Path.unitSpin D σx, Path.x D p ω⟫_ℝ - c) * (⟪Path.unitSpin D σy, Path.x D p ω⟫_ℝ - c) := by
  filter_upwards [draw_overlap_mean D hρ p σx c, draw_overlap_mean D hρ p σy c] with ω hx hy
  have h : (∫ r, (overlap D.N σx r.1 - c) * (overlap D.N σy r.2.1 - c) ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω)) = (∫ σ, (overlap D.N σx σ - c) ∂Path.draw D p ω) *
        (∫ σ, (overlap D.N σy σ - c) ∂Path.draw D p ω) :=
    two_leaf_integral D p A B ω (fun σ => overlap D.N σx σ - c) (fun σ => overlap D.N σy σ - c)
  rw [h, hx, hy]

private theorem two_leaf_overlap_pair_swap (D : Trial) (hρ : 0 < D.ρ) (p : Level)
    (A B : Multiset X) (σx σy : Configuration D.N) (c : ℝ) :
    ∀ᵐ ω ∂Path.law D,
      (∫ r, (overlap D.N σx r.2.1 - c) * (overlap D.N σy r.1 - c) ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω)) =
        (⟪Path.unitSpin D σx, Path.x D p ω⟫_ℝ - c) * (⟪Path.unitSpin D σy, Path.x D p ω⟫_ℝ - c) := by
  filter_upwards [draw_overlap_mean D hρ p σx c, draw_overlap_mean D hρ p σy c] with ω hx hy
  have h : (∫ r, (overlap D.N σy r.1 - c) * (overlap D.N σx r.2.1 - c) ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω)) = (∫ σ, (overlap D.N σy σ - c) ∂Path.draw D p ω) *
        (∫ σ, (overlap D.N σx σ - c) ∂Path.draw D p ω) :=
    two_leaf_integral D p A B ω (fun σ => overlap D.N σy σ - c) (fun σ => overlap D.N σx σ - c)
  have h2 : (∫ r, (overlap D.N σx r.2.1 - c) * (overlap D.N σy r.1 - c) ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω)) = ∫ r, (overlap D.N σy r.1 - c) * (overlap D.N σx r.2.1 - c)
          ∂(trialPathForest D p
        (CompactForestShape.cons (CompactShape.leaf A)
          (CompactForestShape.cons (CompactShape.leaf B) CompactForestShape.nil))
        ((), (), ()) ω) :=
    integral_congr_ae (.of_forall fun r => mul_comm _ _)
  rw [h2, h, hx, hy, mul_comm]

private theorem leaf_readouts (D : Trial) (e : SKSharp.Twig.Arm l) (r : ForestOutcome
      (Configuration D.N) (forestShapeOf (CompactForest.cons
        (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
        (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
          CompactForest.nil))).1) :
    readName (CompactShape.fork (forestShapeOf (CompactForest.cons
        (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
        (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
          CompactForest.nil))).1) r e.left = r.1 ∧
    readName (CompactShape.fork (forestShapeOf (CompactForest.cons
        (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
        (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
          CompactForest.nil))).1) r e.right = r.2.1 := by
  have hc := Multiset.nodup_iff_count_le_one.mp (leaves_nodup e)
  exact ⟨readName_two_left D _ _ e.left (by simp) (by convert hc e.left) r,
    readName_two_right D _ _ e.right (by simp) (by convert hc e.right) r⟩

private theorem inner_eval (D : Trial) (hρ : 0 < D.ρ) (G : JointTest l D.N)
    (hG : SKSharp.Heat.Sites.IgnoresMovingPair (D := D) G (none, false) (none, true))
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (U : SKSharp.Twig.Tree l)
    (p : Level) (s : SKSharp.Heat.Spine.SideOutcome D.N (SKSharp.Twig.frame e τ U)) :
    ∀ᵐ ω ∂Path.law D,
      (∫ r, psi2 D G e τ (extAss D e (readNames (sideSet e) (CompactShape.fork
          (SKSharp.Twig.frame e τ U).sideShape) s)
          (readNames (activeSet e) (CompactShape.fork (forestShapeOf (CompactForest.cons
            (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
            (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
              CompactForest.nil))).1) r))
        ∂trialPathForest D p (forestShapeOf (CompactForest.cons
          (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
          (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
            CompactForest.nil))).1
          (forestShapeOf (CompactForest.cons
          (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
          (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
            CompactForest.nil))).2 ω) =
      G (SKSharp.Twig.lifted (readRec D e τ U s)) *
        ((⟪Path.unitSpin D ((SKSharp.Twig.frame e τ U).readSide s e.x), Path.x D p ω⟫_ℝ -
            expectedSelfOverlap D (τ e.slot)) *
          (⟪Path.unitSpin D ((SKSharp.Twig.frame e τ U).readSide s e.y), Path.x D p ω⟫_ℝ -
            expectedSelfOverlap D (τ e.slot))) := by
  have hLr := fun r => (leaf_readouts D e r).1
  have hRr := fun r => (leaf_readouts D e r).2
  have hint : ∀ r : ForestOutcome (Configuration D.N) (forestShapeOf (CompactForest.cons
      (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
      (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
        CompactForest.nil))).1,
      psi2 D G e τ (extAss D e (readNames (sideSet e) (CompactShape.fork
          (SKSharp.Twig.frame e τ U).sideShape) s)
          (readNames (activeSet e) (CompactShape.fork (forestShapeOf (CompactForest.cons
            (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
            (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
              CompactForest.nil))).1) r)) =
        G (SKSharp.Twig.lifted (readRec D e τ U s)) *
          ((overlap D.N ((SKSharp.Twig.frame e τ U).readSide s e.x)
              (readName (CompactShape.fork (forestShapeOf (CompactForest.cons
                (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
                (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
                  CompactForest.nil))).1) r (partI e)) - expectedSelfOverlap D (τ e.slot)) *
            (overlap D.N ((SKSharp.Twig.frame e τ U).readSide s e.y)
              (readName (CompactShape.fork (forestShapeOf (CompactForest.cons
                (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
                (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
                  CompactForest.nil))).1) r (partJ e)) - expectedSelfOverlap D (τ e.slot))) :=
    fun r => psi2_expand D G hG e τ U s _
  by_cases hs : e.swap = true
  · have hpI : partI e = e.right := by simp [partI, hs]
    have hpJ : partJ e = e.left := by simp [partJ, hs]
    filter_upwards [two_leaf_overlap_pair_swap D hρ p
      (e.left ::ₘ Sum.inl (none, false) ::ₘ 0) (e.right ::ₘ Sum.inl (none, true) ::ₘ 0)
      ((SKSharp.Twig.frame e τ U).readSide s e.x) ((SKSharp.Twig.frame e τ U).readSide s e.y)
      (expectedSelfOverlap D (τ e.slot))] with ω hω
    simp only [hint, hpI, hpJ, hRr, hLr]
    rw [integral_const_mul]
    exact congrArg (fun t => G (SKSharp.Twig.lifted (readRec D e τ U s)) * t) hω
  · have hpI : partI e = e.left := by simp [partI, hs]
    have hpJ : partJ e = e.right := by simp [partJ, hs]
    filter_upwards [two_leaf_overlap_pair D hρ p
      (e.left ::ₘ Sum.inl (none, false) ::ₘ 0) (e.right ::ₘ Sum.inl (none, true) ::ₘ 0)
      ((SKSharp.Twig.frame e τ U).readSide s e.x) ((SKSharp.Twig.frame e τ U).readSide s e.y)
      (expectedSelfOverlap D (τ e.slot))] with ω hω
    simp only [hint, hpI, hpJ, hRr, hLr]
    rw [integral_const_mul]
    exact congrArg (fun t => G (SKSharp.Twig.lifted (readRec D e τ U s)) * t) hω

private abbrev PF (e : SKSharp.Twig.Arm l) : CompactForest (SKSharp.Twig.Label l) :=
  CompactForest.cons (CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0))
    (CompactForest.cons (CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0))
      CompactForest.nil)

private def phi (D : Trial) (G : JointTest l D.N) (e : SKSharp.Twig.Arm l) (τ : Fin l → Level)
    (U : SKSharp.Twig.Tree l) (p : Level) : Sample D → ℝ := fun ω =>
  ∫ s, ∫ r, psi2 D G e τ (extAss D e
      (readNames (sideSet e) (CompactShape.fork (SKSharp.Twig.frame e τ U).sideShape) s)
      (readNames (activeSet e) (CompactShape.fork (forestShapeOf (PF e)).1) r))
    ∂(trialPathForest D p (forestShapeOf (PF e)).1 (forestShapeOf (PF e)).2 ω)
    ∂((SKSharp.Twig.frame e τ U).trialSideKernel D ω)

private theorem phi_measurable (D : Trial) (G : JointTest l D.N)
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (U : SKSharp.Twig.Tree l) (p : Level) :
    Measurable (phi D G e τ U p) := by
  let _ := (SKSharp.Twig.frame e τ U).trialSideKernel_markov D
  let _ := trialPathForest_markov D p (forestShapeOf (PF e)).1 (forestShapeOf (PF e)).2
  let _ := forestOutcomeSingleton (S := Configuration D.N) (SKSharp.Twig.frame e τ U).sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf (PF e)).1
  have heq : phi D G e τ U p = fun ω : Sample D =>
      ∫ z, psi2 D G e τ (extAss D e
        (readNames (sideSet e) (CompactShape.fork (SKSharp.Twig.frame e τ U).sideShape) z.1)
        (readNames (activeSet e) (CompactShape.fork (forestShapeOf (PF e)).1) z.2))
        ∂(((SKSharp.Twig.frame e τ U).trialSideKernel D ×ₖ
          trialPathForest D p (forestShapeOf (PF e)).1 (forestShapeOf (PF e)).2) ω) := by
    funext ω
    rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
    rfl
  rw [heq]
  exact (measurable_of_finite _).stronglyMeasurable.integral_kernel.measurable

private theorem core_identity (D : Trial) (hρ : 0 < D.ρ) (G : JointTest l D.N)
    (hG : SKSharp.Heat.Sites.IgnoresMovingPair (D := D) G (none, false) (none, true))
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (hτ : Monotone τ) (U : SKSharp.Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (hUo : U.orderedForks)
    (hUb : SKSharp.Heat.Sites.Before (τ e.slot) U)
    (K : Kernel (Path.Point D) (SKSharp.Twig.Record D l))
    (hK : ∀ᵐ ω ∂Path.law D, K ω = ((SKSharp.Twig.frame e τ U).trialSideKernel D ω).map
      (fun y => ((fun i => (SKSharp.Twig.frame e τ U).readSide y (Sum.inl (some i.1, i.2))),
        fun d => (SKSharp.Twig.frame e τ U).readSide y (if d then e.y else e.x))))
    (p : Level) (hp : ∀ i, τ i ≤ p) :
    SKSharp.Heat.Sites.productMoment D hρ G {e.i, e.j}
        ((SKSharp.Twig.frame e τ U).plug (twoLeaves e p)) =
      SKSharp.Twig.integrated K (fun ω y => G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p false ω y * SKSharp.Twig.proj D (τ e.slot) p true ω y) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (SKSharp.Twig.frame e τ U).sideShape
  rw [productMoment_eq_psi2 D hρ G e τ U hU p, named_sep D hρ G e τ hτ U hU hUo hUb p hp]
  show ∫ ω, phi D G e τ U p ω ∂(physicalLaw D) = _
  refine (Thermal.integralCompletion (physicalLaw D) (phi_measurable D G e τ U p)).symm.trans ?_
  unfold SKSharp.Twig.integrated
  apply integral_congr_ae
  filter_upwards [hK, ae_all_iff.mpr (fun s => inner_eval D hρ G hG e τ U p s)] with ω hKω hin
  rw [hKω, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  unfold phi
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact (hin s).trans (mul_assoc _ _ _).symm

public theorem TwigNamed : SKSharp.Twig.NamedStatement := by
  unfold SKSharp.Twig.NamedStatement
  intro f b l e τ hτ U hvalid K hR hP
  unfold SKSharp.Twig.Stencil
  refine ⟨hP, fun G hG p hp => ?_⟩
  obtain ⟨hB, hL, hO, -, -⟩ := hvalid
  have key := core_identity b.D b.ht.1 G hG e τ hτ U hL hO hB K hR p hp
  unfold SKSharp.Twig.raw
  rw [← frame_plug_eq e τ U p _ _]
  exact key

end
end SKSharp.Short.Proofs
