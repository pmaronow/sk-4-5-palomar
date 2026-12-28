module
public import SX.Short.Statements.Panel
public import HeatFarSelection
public import ShortThermalNamedLaw
public import SpineLevel
public import HeatFarGeometry
public import HeatTrimSelected
public import PlacementNames
public import PlacementMultiplicity
public import PlacementOrder
public import PlacementCombFrame
public import HeatCombPanel
public import UNearMaskReceipts

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.Placement
open scoped Classical

section Contract

variable {X : Type}

mutual
  private noncomputable def cpiece (q : ClockLevel) : CompactTree X → CompactForest X
    | .leaf A => .cons (.leaf A) .nil
    | .fork p cs => if p = q then cforest q cs else .cons (.fork p (cforest p cs)) .nil
  private noncomputable def cforest (q : ClockLevel) : CompactForest X → CompactForest X
    | .nil => .nil
    | .cons t ts => (cpiece q t).append (cforest q ts)
end

private noncomputable def ctree : CompactTree X → CompactTree X
  | .leaf A => .leaf A
  | .fork q cs => .fork q (cforest q cs)

mutual
  private theorem cpiece_re (q : ClockLevel) (t : CompactTree X) (l r : CompactForest X) :
      Rearranged (.fork q (l.append (.cons t r))) (.fork q (l.append ((cpiece q t).append r))) := by
    cases t with
    | leaf A => exact .refl _
    | fork p cs =>
      by_cases h : p = q
      · subst h
        have e : cpiece p (.fork p cs) = cforest p cs := by simp [cpiece]
        rw [e]
        exact (Rearranged.flat p l cs r).trans (cforest_re p cs l r)
      · have e : cpiece q (.fork p cs) = .cons (.fork p (cforest p cs)) .nil := by simp [cpiece, h]
        rw [e]
        have h1 := cforest_re p cs .nil .nil
        simp only [CompactForest.append, CompactForest.append_nil] at h1
        exact Rearranged.inside q l r h1
  termination_by structural t
  private theorem cforest_re (q : ClockLevel) (cs l r : CompactForest X) :
      Rearranged (.fork q (l.append (cs.append r))) (.fork q (l.append ((cforest q cs).append r))) := by
    cases cs with
    | nil => exact .refl _
    | cons t ts =>
      have h1 := cpiece_re q t l (ts.append r)
      have h2 := cforest_re q ts (l.append (cpiece q t)) r
      simp only [CompactForest.append_assoc] at h2
      rw [cforest, CompactForest.append_assoc]
      exact h1.trans h2
  termination_by structural cs
end

private theorem ctree_re (T : CompactTree X) : Rearranged T (ctree T) := by
  cases T with
  | leaf A => exact .refl _
  | fork q cs =>
    have h1 := cforest_re q cs .nil .nil
    simp only [CompactForest.append, CompactForest.append_nil] at h1
    exact h1

mutual
  private def WeakT (lo : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork q cs => lo ≤ q ∧ WeakF q cs
  private def WeakF (lo : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => WeakT lo t ∧ WeakF lo ts
end

private theorem ord_append (q : ClockLevel) (A B : CompactForest X)
    (hA : CompactTree.orderedForest q A) (hB : CompactTree.orderedForest q B) :
    CompactTree.orderedForest q (A.append B) := by
  induction A using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact hB
  | cons t ts _ ih =>
    simp only [CompactTree.orderedForest] at hA
    simp only [CompactForest.append, CompactTree.orderedForest]
    exact ⟨hA.1, hA.2.1, ih hA.2.2⟩

mutual
  private theorem cpiece_ord (q : ClockLevel) (t : CompactTree X) (h : WeakT q t) :
      CompactTree.orderedForest q (cpiece q t) := by
    cases t with
    | leaf A => simp [cpiece, CompactTree.orderedForest]
    | fork p cs =>
      simp only [WeakT] at h
      by_cases hp : p = q
      · subst hp
        have e : cpiece p (.fork p cs) = cforest p cs := by simp [cpiece]
        rw [e]
        exact cforest_ord p cs h.2
      · have e : cpiece q (.fork p cs) = .cons (.fork p (cforest p cs)) .nil := by simp [cpiece, hp]
        rw [e]
        simp only [CompactTree.orderedForest, CompactTree.orderedForks]
        refine ⟨?_, cforest_ord p cs h.2, trivial⟩
        intro q' cs' he
        injection he with h1 h2
        subst h1
        exact lt_of_le_of_ne h.1 (Ne.symm hp)
  termination_by structural t
  private theorem cforest_ord (q : ClockLevel) (cs : CompactForest X) (h : WeakF q cs) :
      CompactTree.orderedForest q (cforest q cs) := by
    cases cs with
    | nil => simp [cforest, CompactTree.orderedForest]
    | cons t ts =>
      simp only [WeakF] at h
      rw [cforest]
      exact ord_append q _ _ (cpiece_ord q t h.1) (cforest_ord q ts h.2)
  termination_by structural cs
end

private theorem ctree_ord (lo : ClockLevel) (T : CompactTree X) (h : WeakT lo T) :
    (ctree T).orderedForks := by
  cases T with
  | leaf A => simp [ctree, CompactTree.orderedForks]
  | fork q cs =>
    simp only [WeakT] at h
    simp only [ctree, CompactTree.orderedForks]
    exact cforest_ord q cs h.2

mutual
  private theorem step_weak (σ : Times) (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T) (h : s.draw.Allows σ)
      (hw : WeakT (σ a) (T.retimeClocks σ)) : WeakT (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp [CompactTree.retimeClocks, WeakT]
      · simp only [Draw.Allows, Draw.domain, Set.mem_Ioc] at h
        simp [CompactTree.branchAt, CompactTree.twig, CompactTree.retimeClocks,
          CompactForest.retimeClocks, WeakT, WeakF, h.1.le]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      simp only [CompactTree.retimeClocks, WeakT] at hw
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · simp only [Step.map, CompactTree.retimeClocks, WeakT]
        exact ⟨hw.1, forest_weak σ x u p cs hd h hw.2⟩
      · simp [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.twig, WeakT, WeakF,
          hw.1, hw.2]
      · simp only [Draw.Allows, Draw.domain, Set.mem_Ioo] at h
        simp [CompactTree.branchAt, CompactTree.twig, CompactTree.retimeClocks,
          CompactForest.retimeClocks, WeakT, WeakF, h.1.le, h.2.le, hw.2]
  termination_by structural T
  private theorem forest_weak (σ : Times) (x : X) (u a : ClockLevel) (cs : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs) (h : s.draw.Allows σ)
      (hw : WeakF (σ a) (cs.retimeClocks σ)) : WeakF (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      simp only [CompactForest.retimeClocks, WeakF] at hw
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [Step.map, CompactForest.retimeClocks, WeakF]
        exact ⟨step_weak σ x u a T hd h hw.1, hw.2⟩
      · simp only [Step.map, CompactForest.retimeClocks, WeakF]
        exact ⟨hw.1, forest_weak σ x u a cs hd h hw.2⟩
  termination_by structural cs
end

private theorem route_weak (σ : Times) {a : ClockLevel} {l : List (X × ClockLevel)}
    {T : CompactTree X} (hw : WeakT (σ a) (T.retimeClocks σ)) :
    ∀ R ∈ routes a l T, (∀ d ∈ R.draws, d.Allows σ) →
    WeakT (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T with
  | nil =>
    intro R hr _
    simp only [routes, List.mem_singleton] at hr
    subst R
    exact hw
  | cons z l ih =>
    intro R hr h
    obtain ⟨x, u⟩ := z
    rw [routes] at hr
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    have h' : ∀ d ∈ r.draws, d.Allows σ := fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ih (step_weak σ x u a T hs (h s.draw List.mem_cons_self) hw) r hr' h'

mutual
  private theorem step_share (x y z : X) (hy : x ≠ y) (hz : x ≠ z) (u a : ClockLevel)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u a T) :
      (s.result.shareLeaf y z ↔ T.shareLeaf y z) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp [CompactTree.shareLeaf, Ne.symm hy, Ne.symm hz]
      · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.shareLeaf,
          CompactTree.shareLeafForest, Ne.symm hy]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · simp only [Step.map, CompactTree.shareLeaf]
        exact forest_share x y z hy hz u p cs hd
      · simp [CompactTree.shareLeaf, CompactTree.shareLeafForest, CompactTree.twig, Ne.symm hy]
      · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.shareLeaf,
          CompactTree.shareLeafForest, Ne.symm hy]
  termination_by structural T
  private theorem forest_share (x y z : X) (hy : x ≠ y) (hz : x ≠ z) (u a : ClockLevel)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs) :
      (CompactTree.shareLeafForest y z s.result ↔ CompactTree.shareLeafForest y z cs) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [Step.map, CompactTree.shareLeafForest]
        rw [step_share x y z hy hz u a T hd]
      · simp only [Step.map, CompactTree.shareLeafForest]
        rw [forest_share x y z hy hz u a cs hd]
  termination_by structural cs
end

mutual
  private theorem step_level (x y z : X) (hy : x ≠ y) (hz : x ≠ z) (u a : ClockLevel)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hyT : y ∈ T.labels) (hzT : z ∈ T.labels) :
      s.result.sharedLevel y z = T.sharedLevel y z := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · simp only [CompactTree.labels] at hyT hzT
        simp [CompactTree.branchAt, CompactTree.sharedLevel, CompactTree.sharedLevelForest,
          CompactTree.labels, hyT, hzT]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · simp only [Step.map, CompactTree.sharedLevel]
        exact forest_level x y z hy hz u p cs hd p
      · simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.twig,
          CompactTree.labels, Ne.symm hy]
      · have hm : y ∈ (CompactTree.fork p cs).labels ∧ z ∈ (CompactTree.fork p cs).labels :=
          ⟨hyT, hzT⟩
        simp only [CompactTree.branchAt, CompactTree.sharedLevel, CompactTree.sharedLevelForest]
        rw [ite_eq_left hm]
  termination_by structural T
  private theorem forest_level (x y z : X) (hy : x ≠ y) (hz : x ≠ z) (u a : ClockLevel)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (fb : ClockLevel) :
      CompactTree.sharedLevelForest y z fb s.result = CompactTree.sharedLevelForest y z fb cs := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [Step.map, CompactTree.sharedLevelForest]
        have hl := step_names x u a T hd
        by_cases hm : y ∈ T.labels ∧ z ∈ T.labels
        · have hm' : y ∈ d.result.labels ∧ z ∈ d.result.labels := by
            rw [hl]
            exact ⟨Multiset.mem_cons_of_mem hm.1, Multiset.mem_cons_of_mem hm.2⟩
          rw [ite_eq_left hm, ite_eq_left hm']
          exact step_level x y z hy hz u a T hd hm.1 hm.2
        · have hm' : ¬(y ∈ d.result.labels ∧ z ∈ d.result.labels) := by
            rw [hl]
            simpa [Ne.symm hy, Ne.symm hz] using hm
          rw [ite_eq_right hm, ite_eq_right hm']
      · simp only [Step.map, CompactTree.sharedLevelForest]
        split_ifs
        · rfl
        · exact forest_level x y z hy hz u a cs hd fb
  termination_by structural cs
end

private theorem route_keep {a : ClockLevel} {l : List (X × ClockLevel)} {T : CompactTree X}
    {R : Route X} (hr : R ∈ routes a l T) (y z : X) (hl : ∀ w ∈ l, w.1 ≠ y ∧ w.1 ≠ z) :
    (R.tree.shareLeaf y z ↔ T.shareLeaf y z) ∧
      (y ∈ T.labels → z ∈ T.labels → R.tree.sharedLevel y z = T.sharedLevel y z) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst R
    exact ⟨Iff.rfl, fun _ _ => rfl⟩
  | cons w l ih =>
    obtain ⟨x, u⟩ := w
    rw [routes] at hr
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    have hx := hl (x, u) List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih hr' (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    refine ⟨h1.trans (step_share x y z hx.1 hx.2 u a T hs), fun hy hz => ?_⟩
    have hn := step_names x u a T hs
    have hy' : y ∈ s.result.labels := by rw [hn]; exact Multiset.mem_cons_of_mem hy
    have hz' : z ∈ s.result.labels := by rw [hn]; exact Multiset.mem_cons_of_mem hz
    exact (h2 hy' hz').trans (step_level x y z hx.1 hx.2 u a T hs hy hz)

mutual
  private theorem rt_labels (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact rtf_labels g cs
  termination_by structural T
  private theorem rtf_labels (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      show (t.retimeClocks g).labels + CompactTree.forestLabels (ts.retimeClocks g) =
        t.labels + CompactTree.forestLabels ts
      rw [rt_labels g t, rtf_labels g ts]
  termination_by structural cs
end

mutual
  private theorem rt_share (g : ClockLevel → ClockLevel) (x y : X) (T : CompactTree X) :
      CompactTree.shareLeaf x y (T.retimeClocks g) ↔ CompactTree.shareLeaf x y T := by
    cases T with
    | leaf A => exact Iff.rfl
    | fork q cs => exact rtf_share g x y cs
  termination_by structural T
  private theorem rtf_share (g : ClockLevel → ClockLevel) (x y : X) (cs : CompactForest X) :
      CompactTree.shareLeafForest x y (cs.retimeClocks g) ↔ CompactTree.shareLeafForest x y cs := by
    cases cs with
    | nil => exact Iff.rfl
    | cons t ts =>
      show (CompactTree.shareLeaf x y (t.retimeClocks g) ∨
          CompactTree.shareLeafForest x y (ts.retimeClocks g)) ↔
        (CompactTree.shareLeaf x y t ∨ CompactTree.shareLeafForest x y ts)
      rw [rt_share g x y t, rtf_share g x y ts]
  termination_by structural cs
end

mutual
  private theorem rt_shared (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : X)
      (T : CompactTree X) (h : ¬ CompactTree.shareLeaf x y T) :
      CompactTree.sharedLevel x y (T.retimeClocks g) = g (CompactTree.sharedLevel x y T) := by
    cases T with
    | leaf A =>
      show CompactTree.sharedLevel x y (CompactTree.leaf A) =
        g (CompactTree.sharedLevel x y (CompactTree.leaf A))
      simp only [CompactTree.sharedLevel, hg]
    | fork q cs =>
      show CompactTree.sharedLevelForest x y (g q) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y q cs)
      exact rtf_shared g hg x y q cs h
  termination_by structural T
  private theorem rtf_shared (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : X)
      (fb : ClockLevel) (cs : CompactForest X) (h : ¬ CompactTree.shareLeafForest x y cs) :
      CompactTree.sharedLevelForest x y (g fb) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y fb cs) := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht : ¬ CompactTree.shareLeaf x y t := fun e => h (Or.inl e)
      have hts : ¬ CompactTree.shareLeafForest x y ts := fun e => h (Or.inr e)
      simp only [CompactForest.retimeClocks, CompactTree.sharedLevelForest, rt_labels]
      split_ifs with hc
      · exact rt_shared g hg x y t ht
      · exact rtf_shared g hg x y fb ts hts
  termination_by structural cs
end

mutual
  private theorem rt_fork (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      ∀ s ∈ (T.retimeClocks g).forkNodes, ∃ s' ∈ T.forkNodes, g s' = s := by
    cases T with
    | leaf A => simp [CompactTree.retimeClocks, CompactTree.forkNodes]
    | fork q cs =>
      intro s hs
      simp only [CompactTree.retimeClocks, CompactTree.forkNodes, Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact ⟨q, by simp [CompactTree.forkNodes], rfl⟩
      · obtain ⟨s', h1, h2⟩ := rtf_fork g cs s hs
        exact ⟨s', by simp [CompactTree.forkNodes, h1], h2⟩
  termination_by structural T
  private theorem rtf_fork (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      ∀ s ∈ CompactTree.forestForkNodes (cs.retimeClocks g),
        ∃ s' ∈ CompactTree.forestForkNodes cs, g s' = s := by
    cases cs with
    | nil => simp [CompactForest.retimeClocks, CompactTree.forestForkNodes]
    | cons t ts =>
      intro s hs
      simp only [CompactForest.retimeClocks, CompactTree.forestForkNodes, Finset.mem_union] at hs
      rcases hs with hs | hs
      · obtain ⟨s', h1, h2⟩ := rt_fork g t s hs
        exact ⟨s', by simp [CompactTree.forestForkNodes, h1], h2⟩
      · obtain ⟨s', h1, h2⟩ := rtf_fork g ts s hs
        exact ⟨s', by simp [CompactTree.forestForkNodes, h1], h2⟩
  termination_by structural cs
end

private theorem comb_weak (g : Times) (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (lo : ClockLevel),
    (∀ z ∈ b.map (fun w => g w.1) ++ [g p], lo ≤ z) →
    (b.map (fun w => g w.1) ++ [g p]).Pairwise (· ≤ ·) →
    WeakT lo ((Placement.combTree x y p b).retimeClocks g) := by
  intro b
  induction b with
  | nil =>
    intro lo hlo _
    rw [Placement.comb_empty]
    simp only [SKSharp.Scalar.scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
      CompactTree.twig, WeakT, WeakF]
    exact ⟨hlo (g p) (by simp), trivial, trivial, trivial⟩
  | cons w b ih =>
    intro lo hlo hp
    obtain ⟨q, c, d⟩ := w
    rw [Placement.comb_cons]
    simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hp
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.twig, WeakT, WeakF]
    exact ⟨hlo _ (by simp), trivial, trivial, ih (g q) hp.1 hp.2, trivial⟩

private def names (x y : X) (b : List (ClockLevel × X × X)) : List X :=
  (b.flatMap fun w => [w.2.1, w.2.2]) ++ [x, y]

private theorem names_cons (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X)) :
    names x y ((q, c, d) :: b) = c :: d :: names x y b := by
  simp [names]

private theorem labels_eq (x y : X) (p : ClockLevel) (b : List (ClockLevel × X × X)) :
    (Placement.combTree x y p b).labels = (names x y b : Multiset X) := by
  have h2 : (x ::ₘ y ::ₘ 0 : Multiset X) = (([x, y] : List X) : Multiset X) := rfl
  rw [Placement.comb_labels, h2]
  simp only [names, Multiset.coe_add]

private theorem mem_labels (x y : X) (p : ClockLevel) (b : List (ClockLevel × X × X)) (z : X) :
    z ∈ (Placement.combTree x y p b).labels ↔ z ∈ names x y b := by
  rw [labels_eq, Multiset.mem_coe]

private theorem nodup_head (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X)) (h : (names x y ((q, c, d) :: b)).Nodup) :
    c ≠ d ∧ c ∉ names x y b ∧ d ∉ names x y b ∧ (names x y b).Nodup := by
  rw [names_cons] at h
  obtain ⟨hcd, h2⟩ := List.nodup_cons.mp h
  obtain ⟨hd, h3⟩ := List.nodup_cons.mp h2
  exact ⟨fun e => hcd (e ▸ List.mem_cons_self), fun hc => hcd (List.mem_cons_of_mem _ hc), hd, h3⟩

private theorem mem_names_of_mem (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X)) (h : (q, c, d) ∈ b) :
    c ∈ names x y b ∧ d ∈ names x y b := by
  have hc : c ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  have hd : d ∈ b.flatMap fun w => [w.2.1, w.2.2] :=
    List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩
  exact ⟨List.mem_append_left _ hc, List.mem_append_left _ hd⟩

private theorem comb_level_base (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)), (names x y b).Nodup →
      (Placement.combTree x y p b).sharedLevel x y = p := by
  intro b
  induction b with
  | nil =>
    intro hnd
    have hxy : x ≠ y := by
      intro e
      subst e
      simp [names] at hnd
    simp [Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.sharedLevel, CompactTree.sharedLevelForest,
      CompactTree.twig, CompactTree.labels, hxy, Ne.symm hxy]
  | cons z b ih =>
    intro hnd
    obtain ⟨q, c, d⟩ := z
    obtain ⟨hcd, hc, hd, hN⟩ := nodup_head x y q c d b hnd
    have hx : x ∈ names x y b := by simp [names]
    have hy : y ∈ names x y b := by simp [names]
    have hxc : x ≠ c := fun e => hc (e ▸ hx)
    have hyc : y ≠ c := fun e => hc (e ▸ hy)
    have hxd : x ≠ d := fun e => hd (e ▸ hx)
    have hyd : y ≠ d := fun e => hd (e ▸ hy)
    have hI := ih hN
    rw [Placement.comb_cons]
    simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest,
      CompactTree.twig, CompactTree.labels, mem_labels, hI, hx, hy,
      hxc, hyc, hxd, hyd]

private theorem comb_level_mem (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (q : ClockLevel) (c d : X),
      (q, c, d) ∈ b → (names x y b).Nodup →
      (Placement.combTree x y p b).sharedLevel c d = q := by
  intro b
  induction b with
  | nil => intro q c d h; simp at h
  | cons z b ih =>
    intro q c d hm hnd
    obtain ⟨q', c', d'⟩ := z
    obtain ⟨hcd', hc', hd', hN⟩ := nodup_head x y q' c' d' b hnd
    rw [Placement.comb_cons]
    rcases List.mem_cons.mp hm with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.twig, CompactTree.labels, mem_labels, hc', hd',
        hcd', Ne.symm hcd']
    · obtain ⟨hcN, hdN⟩ := mem_names_of_mem x y q c d b h
      have hcc : c ≠ c' := fun e => hc' (e ▸ hcN)
      have hcd2 : c ≠ d' := fun e => hd' (e ▸ hcN)
      have hdc : d ≠ c' := fun e => hc' (e ▸ hdN)
      have hdd : d ≠ d' := fun e => hd' (e ▸ hdN)
      have hI := ih q c d h hN
      simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.twig, CompactTree.labels, mem_labels, hI, hcN, hdN,
        hcc, hcd2, hdc, hdd]

private theorem comb_not_share (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (a c : X), a ≠ c →
      ¬ (Placement.combTree x y p b).shareLeaf a c := by
  intro b
  induction b with
  | nil =>
    intro a c hac h
    simp only [Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.shareLeaf, CompactTree.shareLeafForest,
      CompactTree.twig, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
  | cons z b ih =>
    intro a c hac h
    obtain ⟨q, c', d'⟩ := z
    rw [Placement.comb_cons] at h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest,
      CompactTree.twig, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
    · exact hac (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
    · exact ih a c hac h3

end Contract

section Panel

private theorem fold_other {h : ℕ} (v s : Fin h → ClockLevel) (l : List (Fin h)) (σ : Times)
    (y : ClockLevel) (hy : ∀ i ∈ l, v i ≠ y) :
    (l.foldl (fun τ i => Function.update τ (v i) (s i)) σ) y = σ y := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun k hk => hy k (List.mem_cons_of_mem _ hk))]
    exact Function.update_of_ne (Ne.symm (hy i List.mem_cons_self)) _ _

private theorem fold_hit {h : ℕ} (v s : Fin h → ClockLevel) (hv : Function.Injective v)
    (l : List (Fin h)) (hl : l.Nodup) (σ : Times) (k : Fin h) (hk : k ∈ l) :
    (l.foldl (fun τ i => Function.update τ (v i) (s i)) σ) (v k) = s k := by
  induction l generalizing σ with
  | nil => simp at hk
  | cons i l ih =>
    simp only [List.foldl_cons]
    obtain ⟨hil, hl'⟩ := List.nodup_cons.mp hl
    by_cases hkl : k ∈ l
    · exact ih hl' _ hkl
    · have hki : k = i := by simpa [hkl] using hk
      subst hki
      rw [fold_other v s l _ (v k) (fun j hj e => hil (hv e ▸ hj))]
      exact Function.update_self _ _ _

private theorem panel_v {h a : ℕ} (c : SKSharp.ShortPanel h a) :
    Function.Injective c.v ∧ (∀ i, c.v i ≠ c.p) ∧ (∀ i, c.v i ≠ 0 ∧ c.v i ≠ 1) ∧
      c.p ≠ 0 ∧ c.p ≠ 1 := by
  have hord := c.ordered
  rw [List.pairwise_append] at hord
  obtain ⟨h1, -, h3⟩ := hord
  rw [List.pairwise_ofFn] at h1
  have hI := c.interior
  have hp := hI c.p (by simp)
  refine ⟨?_, ?_, ?_, hp.1.ne', hp.2.ne⟩
  · intro i k hik
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (h1 hlt).ne hik
    · exact (h1 hlt).ne hik.symm
  · intro i
    exact (h3 (c.v i) (by simp) c.p (by simp)).ne
  · intro i
    have := hI (c.v i) (List.mem_append_left _ (by simp))
    exact ⟨this.1.ne', this.2.ne⟩

private theorem clock_v {h a : ℕ} (c : SKSharp.ShortPanel h a) (t : SKSharp.JointTimes h)
    (σ : Times) (i : Fin h) : c.clock t σ (c.v i) = t.1 i := by
  obtain ⟨hinj, hvp, hv01, -, -⟩ := panel_v c
  unfold SKSharp.ShortPanel.clock
  rw [Function.update_of_ne (hv01 i).2, Function.update_of_ne (hv01 i).1,
    Function.update_of_ne (hvp i)]
  exact fold_hit c.v t.1 hinj _ (List.nodup_finRange h) σ i (List.mem_finRange i)

private theorem clock_p {h a : ℕ} (c : SKSharp.ShortPanel h a) (t : SKSharp.JointTimes h)
    (σ : Times) : c.clock t σ c.p = t.2 := by
  obtain ⟨-, -, -, hp0, hp1⟩ := panel_v c
  unfold SKSharp.ShortPanel.clock
  rw [Function.update_of_ne hp1, Function.update_of_ne hp0, Function.update_self]

private theorem clock_one {h a : ℕ} (c : SKSharp.ShortPanel h a) (t : SKSharp.JointTimes h)
    (σ : Times) : c.clock t σ 1 = 1 := by
  unfold SKSharp.ShortPanel.clock
  rw [Function.update_self]

private theorem clock_zero {h a : ℕ} (c : SKSharp.ShortPanel h a) (t : SKSharp.JointTimes h)
    (σ : Times) : c.clock t σ 0 = 0 := by
  obtain ⟨-, -, -, hp0, hp1⟩ := panel_v c
  have hI := c.interior c.p (by simp)
  have h01 : (0 : ClockLevel) ≠ 1 := (hI.1.trans hI.2).ne
  unfold SKSharp.ShortPanel.clock
  rw [Function.update_of_ne h01, Function.update_self]

private theorem clock_other {h a : ℕ} (c : SKSharp.ShortPanel h a) (t : SKSharp.JointTimes h)
    (σ : Times) (y : ClockLevel) (hv : ∀ i, c.v i ≠ y) (hp : y ≠ c.p) (h0 : y ≠ 0) (h1 : y ≠ 1) :
    c.clock t σ y = σ y := by
  unfold SKSharp.ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hp]
  exact fold_other c.v t.1 _ σ y (fun i _ => hv i)

private theorem finish {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    (f : SKSharp.ShortFrame x) {Y : Type}
    (T : CompactTree Y) (lo : ClockLevel) (hW : WeakT lo T) (hnd : T.labels.Nodup)
    {a c x' y' : Y} (h4 : Spine.FourDistinct a c x' y') (ha : a ∈ T.labels) (hc : c ∈ T.labels)
    (hx : x' ∈ T.labels) (hy : y' ∈ T.labels) (hs1 : ¬ T.shareLeaf a c)
    (hs2 : ¬ T.shareLeaf x' y')
    (tl : SKUpper.Level) (htl : T.sharedLevel a c = tl) (hne : tl ≠ T.sharedLevel x' y')
    (w : ℝ) (e : ℕ) :
    ∃ u : Option SKUpper.Level, (∀ z ∈ u, z ∈ T.forkNodes) ∧
      Spine.weightedPair x.D f.ht.1 w e 2 a c x' y' tl T =
        Spine.optionalMoment x.D f.ht.1 w e 2 tl (T.sharedLevel x' y') u := by
  have hν : ∀ z, SKUpper.freeMeasure x.D {z} = 0 := fun z =>
    SKSharp.actualFree_atomless x.geometry.2.1 x.geometry.2.2.1 z
  have hRe := ctree_re T
  have hU := ctree_ord lo T hW
  have hL := hRe.labels
  have hPN : Spine.PairNames (ctree T) a c x' y' :=
    ⟨h4, hL ▸ hnd, hL ▸ ha, hL ▸ hc, hL ▸ hx, hL ▸ hy,
      fun hh => hs1 ((hRe.share a c).mpr hh), fun hh => hs2 ((hRe.share x' y').mpr hh)⟩
  have hlev1 : (ctree T).sharedLevel a c = tl := (hRe.level a c hnd).symm.trans htl
  have hlev2 : (ctree T).sharedLevel x' y' = T.sharedLevel x' y' := (hRe.level x' y' hnd).symm
  obtain ⟨u, hu, heq⟩ := Spine.weightedPair_far x.D f.hm f.size f.ht f.hc hν hPN hU w e 2
    hlev1 hlev2 hne
  refine ⟨u, fun z hz => ?_, ?_⟩
  · rw [Rearranged.forkNodes_eq hRe]
    exact hu z hz
  · rw [← heq]
    unfold Spine.weightedPair
    rw [hlev2]
    exact Rearranged.namedEval_eq _ _ _ hRe hnd _

private theorem pick {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    (f : SKSharp.ShortFrame x) (L F : List SKUpper.Level) (σ : Times) (p0 : SKUpper.Level)
    (hp0 : p0 ∈ L) (w : ℝ) (e : ℕ) (tl qq : SKUpper.Level) (u : Option SKUpper.Level)
    (hu : ∀ z ∈ u, z ∈ L ∨ ∃ r ∈ F, σ r = z) :
    ∃ p r, (p ∈ L ∧ r ∈ (0 : SKUpper.Level) :: F) ∧
      Spine.optionalMoment x.D f.ht.1 w e 2 tl qq u ≤
        Spine.farEnvelope x.D f.ht.1 w e 2 tl p qq (σ r) := by
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  cases u with
  | none =>
    exact ⟨p0, 0, ⟨hp0, List.mem_cons_self⟩,
      Spine.optionalMoment_le_farEnvelope x.D hN2 f.ht.1 w e 2 tl p0 qq (σ 0) none
        (fun v hv => by simp at hv)⟩
  | some z =>
    rcases hu z (Option.mem_some_self z) with hz | ⟨r, hr, hrz⟩
    · refine ⟨z, 0, ⟨hz, List.mem_cons_self⟩,
        Spine.optionalMoment_le_farEnvelope x.D hN2 f.ht.1 w e 2 tl z qq (σ 0) (some z) ?_⟩
      intro v hv
      exact Or.inr (Or.inl (Option.some.inj hv).symm)
    · refine ⟨p0, r, ⟨hp0, List.mem_cons_of_mem _ hr⟩,
        Spine.optionalMoment_le_farEnvelope x.D hN2 f.ht.1 w e 2 tl p0 qq (σ r) (some z) ?_⟩
      intro v hv
      exact Or.inr (Or.inr (Or.inr ((Option.some.inj hv).symm.trans hrz.symm)))

private theorem free_facts {X : Type} {a : ClockLevel} {T : CompactTree X}
    {l : List (X × ClockLevel)} {R : Route X} (h : Unused a T l) (hR : R ∈ routes a l T)
    {q : ClockLevel} (hq : q ∈ R.freeSlots) : q ≠ a ∧ q ∉ T.forkNodes := by
  obtain ⟨z, hz, he⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
  subst he
  exact h.2 z hz

private abbrev base {h a : ℕ} (c : SKSharp.ShortPanel h a) :=
  Sites.historyTree ((none, false) : SKSharp.JointName h) ((none, true) : SKSharp.JointName h)
    c.p (SKSharp.jointPast c.v)

end Panel

public theorem ShortPrune : SKSharp.ShortPruneStatement := by
  intro s n x f h a c R hR hlive j hj e he t ht σ hσ0
  dsimp only
  intro hfree
  have H := c.valid
  have hR' : R ∈ routes 0 c.tags (base c) := hR
  have hLab := H.route_labels hR'
  have hnd : R.tree.labels.Nodup := by rw [hLab]; exact Finset.nodup _
  have hBnd : (base c).labels.Nodup := by rw [H.names]; exact Finset.nodup _
  have hnames : (names ((Sum.inl ((none, false) : SKSharp.JointName h)) : MarkedNames.Name _)
      (Sum.inl (none, true)) (SKSharp.jointPast c.v)).Nodup := by
    have h1 := hBnd
    rw [labels_eq, Multiset.coe_nodup] at h1
    exact h1
  have hdisj : ∀ w ∈ c.tags, w.1 ∉ (base c).labels := by
    intro w hw hmem
    have hnd2 : ((↑(c.tags.map Prod.fst) : Multiset _) + (base c).labels).Nodup := by
      rw [H.label_sum]; exact Finset.nodup _
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd2).2.2
      (Multiset.mem_coe.mpr (List.mem_map_of_mem hw)) hmem
  have hBl : ∀ (k : Option (Fin h)) (b : Bool),
      (Sum.inl (k, b) : MarkedNames.Name (SKSharp.JointName h)) ∈ (base c).labels := by
    intro k b
    rw [H.names]
    exact MarkedNames.active_original _ _
  have hoff : ∀ (k : Option (Fin h)) (b b' : Bool), ∀ w ∈ c.tags,
      w.1 ≠ Sum.inl (k, b) ∧ w.1 ≠ Sum.inl (k, b') := by
    intro k b b' w hw
    exact ⟨fun e => hdisj w hw (e ▸ hBl k b), fun e => hdisj w hw (e ▸ hBl k b')⟩
  have hfreeτ : ∀ y ∈ R.freeSlots, c.clock t σ y = σ y := by
    intro y hy
    obtain ⟨hy0, hyB⟩ := free_facts H.fresh hR' hy
    have hy1 : y ≠ 1 := fun e => H.route_top hR' (e ▸ hy)
    apply clock_other c t σ y
    · intro i e
      apply hyB
      rw [← e]
      exact (Placement.comb_forks _).mpr (Or.inl (by simp [SKSharp.jointPast]))
    · intro e
      apply hyB
      rw [e]
      exact Sites.history_pivot
    · exact hy0
    · exact hy1
  have hold : ∀ s' ∈ (base c).forkNodes, c.clock t σ s' ∈ List.ofFn t.1 ++ [t.2] := by
    intro s' hs'
    rcases (Placement.comb_forks _).mp hs' with h1 | h1
    · obtain ⟨i, hi⟩ : ∃ i, c.v i = s' := by simpa [SKSharp.jointPast] using h1
      subst hi
      rw [clock_v]
      simp
    · subst h1
      rw [clock_p]
      simp
  have hTdef : c.tree R t σ = R.tree.retimeClocks (c.clock t σ) := rfl
  have hTfork : ∀ z ∈ (c.tree R t σ).forkNodes,
      z ∈ List.ofFn t.1 ++ [t.2] ∨ ∃ r ∈ R.freeSlots, σ r = z := by
    intro z hz
    rw [hTdef] at hz
    obtain ⟨s', hs', rfl⟩ := rt_fork _ R.tree z hz
    rcases (route_has_slot hR' s').mp hs' with h1 | h1
    · exact Or.inr ⟨s', h1, (hfreeτ s' h1).symm⟩
    · exact Or.inl (hold s' h1)
  have hndT : (c.tree R t σ).labels.Nodup := by rw [hTdef, rt_labels]; exact hnd
  have hmemT : ∀ z, z ∈ R.tree.labels → z ∈ (c.tree R t σ).labels := by
    intro z hz; rw [hTdef, rt_labels]; exact hz
  have hmark : ∀ k ∈ Finset.range a, ∀ b : Bool,
      MarkedNames.mark k b ∈ (c.tree R t σ).labels := by
    intro k hk b
    apply hmemT
    rw [hLab]
    exact (MarkedNames.active_mark _ _ _).mpr hk
  have hold' : ∀ k b, (Sum.inl (k, b) : MarkedNames.Name (SKSharp.JointName h)) ∈
      (c.tree R t σ).labels := by
    intro k b
    apply hmemT
    rw [hLab]
    exact MarkedNames.active_original _ _
  have hshareT : ∀ y z, ¬ R.tree.shareLeaf y z → ¬ (c.tree R t σ).shareLeaf y z := by
    intro y z hyz hh
    rw [hTdef, rt_share] at hh
    exact hyz hh
  have hlevT : ∀ y z, ¬ R.tree.shareLeaf y z →
      (c.tree R t σ).sharedLevel y z = c.clock t σ (R.tree.sharedLevel y z) := by
    intro y z hyz
    rw [hTdef]
    exact rt_shared _ (clock_one c t σ) y z R.tree hyz
  have hqT : (c.tree R t σ).sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) =
      σ (R.tree.sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true)) := by
    rw [hlevT _ _ (hlive j hj.1), hfreeτ _ hj.2]
  have hqnot := hfree _ hj.2
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  by_cases hleg : c.legal R t σ
  swap
  · refine ⟨fun i => ⟨t.2, 0, ⟨by simp, List.mem_cons_self⟩, ?_⟩,
      fun i _ _ => ⟨t.2, 0, ⟨by simp, List.mem_cons_self⟩, ?_⟩⟩
    · have h0 : c.cross f R t σ i j e = 0 := by
        unfold SKSharp.ShortPanel.cross
        simp [hleg]
      rw [h0]
      exact Spine.farEnvelope_nonneg _ hN2 _ _ _ _ _ _ _ _
    · have h0 : c.taggedCross f R t σ i j e = 0 := by
        unfold SKSharp.ShortPanel.taggedCross
        simp [hleg]
      rw [h0]
      exact Spine.farEnvelope_nonneg _ hN2 _ _ _ _ _ _ _ _
  have hpw : (List.ofFn t.1 ++ [t.2]).Pairwise (· ≤ ·) := ht.1
  have hlist : (SKSharp.jointPast c.v).map (fun w => c.clock t σ w.1) ++ [c.clock t σ c.p] =
      List.ofFn t.1 ++ [t.2] := by
    rw [clock_p, SKSharp.jointPast, List.map_ofFn]
    congr 2
    funext i
    exact clock_v c t σ i
  have hW0 : WeakT (c.clock t σ 0) ((base c).retimeClocks (c.clock t σ)) := by
    rw [clock_zero]
    apply comb_weak
    · intro z _
      exact z.2.1
    · rw [hlist]
      exact hpw
  have hW : WeakT 0 (c.tree R t σ) := by
    have h1 := route_weak (c.clock t σ) hW0 R hR' hleg
    rw [clock_zero] at h1
    exact h1
  refine ⟨fun i => ?_, fun i hi hni => ?_⟩
  ·
    have hns : ¬ R.tree.shareLeaf (Sum.inl (i, false)) (Sum.inl (i, true)) := by
      rw [(route_keep hR' _ _ (hoff i false true)).1]
      exact comb_not_share _ _ _ _ _ _ (by simp)
    have hlev : (c.tree R t σ).sharedLevel (Sum.inl (i, false)) (Sum.inl (i, true)) =
        SKSharp.ShortPanel.localMark t i := by
      rw [hlevT _ _ hns, (route_keep hR' _ _ (hoff i false true)).2 (hBl i false) (hBl i true)]
      cases i with
      | none =>
        rw [comb_level_base _ _ _ _ hnames, clock_p]
        rfl
      | some k =>
        rw [comb_level_mem _ _ _ _ (c.v k) _ _ (by simp [SKSharp.jointPast]) hnames, clock_v]
        rfl
    have hval : c.cross f R t σ i j e = Spine.weightedPair x.D f.ht.1 x.W e 2
        (Sum.inl (i, false)) (Sum.inl (i, true)) (MarkedNames.mark j false)
        (MarkedNames.mark j true) (SKSharp.ShortPanel.localMark t i) (c.tree R t σ) := by
      have hs2 := hshareT _ _ (hlive j hj.1)
      unfold SKSharp.ShortPanel.cross Spine.weightedPair
      simp only [hleg, ↓reduceIte]
      congr 1
      funext w
      simp only [Sites.markedFluctuation, hs2, ↓reduceIte, Spine.localPower, Sites.atPair,
        div_one, sq_abs]
    have h4 : Spine.FourDistinct (Sum.inl (i, false) : MarkedNames.Name (SKSharp.JointName h))
        (Sum.inl (i, true)) (MarkedNames.mark j false) (MarkedNames.mark j true) :=
      ⟨by simp, by simp [MarkedNames.mark], by simp [MarkedNames.mark],
        by simp [MarkedNames.mark], by simp [MarkedNames.mark], MarkedNames.mark_distinct j⟩
    have hne : SKSharp.ShortPanel.localMark t i ≠
        (c.tree R t σ).sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) := by
      rw [hqT]
      intro e
      apply hqnot
      rw [← e]
      cases i with
      | none => simp [SKSharp.ShortPanel.localMark]
      | some k => simp [SKSharp.ShortPanel.localMark]
    obtain ⟨u, hu, heq⟩ := finish f (c.tree R t σ) 0 hW hndT h4 (hold' i false) (hold' i true)
      (hmark j hj.1 false) (hmark j hj.1 true) (hshareT _ _ hns) (hshareT _ _ (hlive j hj.1))
      _ hlev hne x.W e
    obtain ⟨p, r, hpr, hle⟩ := pick f _ R.freeSlots σ t.2 (by simp) x.W e
      (SKSharp.ShortPanel.localMark t i)
      ((c.tree R t σ).sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true)) u
      (fun z hz => hTfork z (hu z hz))
    refine ⟨p, r, hpr, ?_⟩
    rw [hval, heq]
    rw [hqT] at hle ⊢
    exact hle
  ·
    have hij : i ≠ j := fun e => hni (e ▸ hj.2)
    have hns : ¬ R.tree.shareLeaf (MarkedNames.mark i false) (MarkedNames.mark i true) :=
      hlive i hi
    have hslot : R.tree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∈
        R.tree.forkNodes :=
      CompactTree.sharedLevel_mem hnd (by rw [hLab]; exact (MarkedNames.active_mark _ _ _).mpr hi)
        (by rw [hLab]; exact (MarkedNames.active_mark _ _ _).mpr hi) hns
    have hin : (c.tree R t σ).sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∈
        List.ofFn t.1 ++ [t.2] := by
      rw [hlevT _ _ hns]
      rcases (route_has_slot hR' _).mp hslot with h1 | h1
      · exact absurd h1 hni
      · exact hold _ h1
    have hval : c.taggedCross f R t σ i j e = Spine.weightedPair x.D f.ht.1 x.W e 2
        (MarkedNames.mark i false) (MarkedNames.mark i true) (MarkedNames.mark j false)
        (MarkedNames.mark j true)
        ((c.tree R t σ).sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true))
        (c.tree R t σ) := by
      have hs1 := hshareT _ _ hns
      have hs2 := hshareT _ _ (hlive j hj.1)
      unfold SKSharp.ShortPanel.taggedCross Spine.weightedPair
      simp only [hleg, ↓reduceIte]
      congr 1
      funext w
      simp only [Sites.markedFluctuation, hs1, hs2, ↓reduceIte, Spine.localPower, Sites.atPair,
        div_one, sq_abs]
    have h4 : Spine.FourDistinct (MarkedNames.mark i false : MarkedNames.Name (SKSharp.JointName h))
        (MarkedNames.mark i true) (MarkedNames.mark j false) (MarkedNames.mark j true) :=
      ⟨MarkedNames.mark_distinct i, by simp [MarkedNames.mark, hij], by simp [MarkedNames.mark],
        by simp [MarkedNames.mark], by simp [MarkedNames.mark, hij], MarkedNames.mark_distinct j⟩
    have hne : (c.tree R t σ).sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ≠
        (c.tree R t σ).sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) := by
      rw [hqT]
      intro e
      apply hqnot
      rw [← e]
      exact hin
    obtain ⟨u, hu, heq⟩ := finish f (c.tree R t σ) 0 hW hndT h4 (hmark i hi false)
      (hmark i hi true) (hmark j hj.1 false) (hmark j hj.1 true) (hshareT _ _ hns)
      (hshareT _ _ (hlive j hj.1)) _ rfl hne x.W e
    obtain ⟨p, r, hpr, hle⟩ := pick f _ R.freeSlots σ t.2 (by simp) x.W e
      ((c.tree R t σ).sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true))
      ((c.tree R t σ).sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true)) u
      (fun z hz => hTfork z (hu z hz))
    refine ⟨p, r, hpr, ?_⟩
    rw [hval, heq]
    rw [hqT] at hle ⊢
    exact hle

end SKSharp.Short.Proofs
