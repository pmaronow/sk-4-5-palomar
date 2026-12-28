module
public import SX.Lower.Statements.Secant
public import KSpineOutsideBound
public import KSitesSpineProjection
public import KSpineOutsideSupport
public import KSpineChoiceFrames
public import SitesSupport
public import SpineOneAux
public import SpineContract
public import SpineSupport

namespace SKSharp.Lower.Proofs

open MeasureTheory Set
open scoped Classical
open SKSharp.Heat

variable {X : Type}

private def TRel (a : ClockLevel) (x : X) (T T' : CompactTree X) (K : Set ClockLevel) : Prop :=
  T'.orderedForks ∧ Sites.Before a T' ∧ T'.labels = Multiset.cons x T.labels ∧
    T'.size ≤ T.size + 2 ∧ (∀ keep : X → Prop, ¬ keep x → T'.trimKeep keep = T.trimKeep keep) ∧
    (∀ z ∈ T'.forkNodes, z ∈ T.forkNodes ∨ z ∈ K)

private def FRel (a : ClockLevel) (x : X) (ts V : CompactForest X) (K : Set ClockLevel) : Prop :=
  CompactTree.orderedForest a V ∧
    CompactTree.forestLabels V = Multiset.cons x (CompactTree.forestLabels ts) ∧
    V.size ≤ ts.size + 2 ∧ (∀ keep : X → Prop, ¬ keep x → V.trimKeep keep = ts.trimKeep keep) ∧
    (∀ z ∈ CompactTree.forestForkNodes V, z ∈ CompactTree.forestForkNodes ts ∨ z ∈ K)

private def SRel (a : ClockLevel) (x : X) (S U : Spine X) (K : Set ClockLevel) : Prop :=
  TRel a x (S.plug (CompactTree.leaf 0)) (U.plug (CompactTree.leaf 0)) K ∧ U.cut a = S.cut a

private def FrameCls {Y : Type} (w : CompactWeights) (C : ChoiceFrame Y) (c : ℝ)
    (R : Y → Set ClockLevel → Prop) : Prop :=
  (C.law = Measure.dirac 0 ∧ ∃ Z : Y, (∀ q, C.result q = Z) ∧ |C.coeff| ≤ c ∧ R Z ∅) ∨
  (C.coeff = -1 ∧ ∃ A : Set ClockLevel, MeasurableSet A ∧ C.law = w.free.restrict A ∧
    ∀ q ∈ A, R (C.result q) {q})

private theorem frameCls_map {Y Z : Type} {w : CompactWeights} {C : ChoiceFrame Y} {c : ℝ}
    {R : Y → Set ClockLevel → Prop} {R' : Z → Set ClockLevel → Prop} (G : Y → Z)
    (h : FrameCls w C c R) (hG : ∀ U K, R U K → R' (G U) K) :
    FrameCls w (ChoiceFrame.map G C) c R' := by
  unfold FrameCls at h ⊢
  rcases h with ⟨hl, Z0, hr, hc, hR⟩ | ⟨hc, A, hA, hl, hR⟩
  · exact Or.inl ⟨hl, G Z0, fun q => by simp [ChoiceFrame.map, hr q], hc, hG _ _ hR⟩
  · exact Or.inr ⟨hc, A, hA, hl, fun q hq => hG _ _ (hR q hq)⟩

private theorem forest_size_append (L R : CompactForest X) :
    (L.append R).size = L.size + R.size := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, CompactForest.size]
  | cons T ts _ ih =>
    simp only [CompactForest.append, CompactForest.size, ih]
    omega

private theorem plug_size (S : Spine X) (t : CompactTree X) :
    (S.plug t).size = S.size + t.size := by
  induction S with
  | hole => simp [Spine.plug, Spine.size]
  | fork q l s r ih =>
    simp only [Spine.plug, CompactTree.size, forest_size_append, CompactForest.size, ih, Spine.size]
    omega

private theorem mem_forest_forks_append (L R : CompactForest X) (z : ClockLevel) :
    z ∈ CompactTree.forestForkNodes (L.append R) ↔
      z ∈ CompactTree.forestForkNodes L ∨ z ∈ CompactTree.forestForkNodes R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, CompactTree.forestForkNodes]
  | cons T ts _ ih => simp [CompactForest.append, CompactTree.forestForkNodes, ih, or_assoc]

private theorem ordered_split (p : ClockLevel) (L R : CompactForest X) (Sp : CompactTree X)
    (h : CompactTree.orderedForest p (L.append (CompactForest.cons Sp R))) :
    CompactTree.orderedForest p L ∧ CompactTree.orderedForest p (CompactForest.cons Sp R) := by
  rw [orderedForest_append_iff] at h
  exact h

private theorem coeff_bound (w : CompactWeights) (hw : w.Bounded 1 1) (p : ClockLevel)
    (n N : ℕ) (hn : n ≤ N) :
    |w.left p - (n:ℝ) * w.right p| ≤ 1 + (N:ℝ) := by
  have h1 : |w.left p| ≤ 1 := by simpa [Real.norm_eq_abs] using hw.left p
  have h2 : |w.right p| ≤ 1 := by simpa [Real.norm_eq_abs] using hw.right p
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have h3 : |(n:ℝ) * w.right p| ≤ N := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n:ℝ) * |w.right p| ≤ (n:ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
      _ ≤ N := by linarith
  calc |w.left p - (n:ℝ) * w.right p| ≤ |w.left p| + |(n:ℝ) * w.right p| := abs_sub _ _
    _ ≤ 1 + N := by linarith

private theorem TRel_leaf_atom (a : ClockLevel) (x : X) (A : Multiset X) :
    TRel a x (CompactTree.leaf A) (CompactTree.leaf (Multiset.cons x A)) ∅ := by
  unfold TRel
  refine ⟨by simp [CompactTree.orderedForks], ?_, rfl, by simp [CompactTree.size], ?_, ?_⟩
  · intro p cs h
    cases h
  · intro keep hk
    simp [CompactTree.trimKeep, hk]
  · intro z hz
    simp [CompactTree.forkNodes] at hz

private theorem TRel_branch (a : ClockLevel) (x : X) (q : ClockLevel) (T : CompactTree X)
    (hq : a < q) (hB : Sites.Before q T) (hO : T.orderedForks) :
    TRel a x T (CompactTree.branchAt q x T) {q} := by
  unfold TRel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show CompactTree.orderedForest q
      (CompactForest.cons T (CompactForest.cons (CompactTree.twig x) CompactForest.nil))
    exact ⟨hB, hO, by simp [CompactTree.orderedForest, CompactTree.orderedForks, CompactTree.twig]⟩
  · intro p cs h
    have h' := h
    unfold CompactTree.branchAt at h'
    have hp : q = p := (CompactTree.fork.inj h').1
    rw [← hp]
    exact hq
  · simp [CompactTree.branchAt, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    rw [add_comm]
    exact Multiset.singleton_add _ _
  · simp [CompactTree.branchAt, CompactTree.size, CompactForest.size, CompactTree.twig]
    omega
  · intro keep hk
    exact Sites.no_branch hk q T
  · intro z hz
    have hz' : z = q ∨ z ∈ CompactTree.forkNodes T := by
      simpa [CompactTree.branchAt, CompactTree.forkNodes, CompactTree.forestForkNodes,
        CompactTree.twig] using hz
    rcases hz' with rfl | h
    · right
      exact Set.mem_singleton _
    · left
      exact h

private theorem TRel_fork (a : ClockLevel) (x : X) (p : ClockLevel) (cs V : CompactForest X)
    (K : Set ClockLevel) (hap : a < p) (h : FRel p x cs V K) :
    TRel a x (CompactTree.fork p cs) (CompactTree.fork p V) K := by
  unfold FRel at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold TRel
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p' cs' hp
    have hpp : p = p' := (CompactTree.fork.inj hp).1
    subst hpp
    exact hap
  · show CompactTree.forestLabels V = Multiset.cons x (CompactTree.forestLabels cs)
    exact h2
  · show 1 + V.size ≤ (1 + cs.size) + 2
    omega
  · intro keep hk
    simp only [CompactTree.trimKeep, h4 keep hk]
  · intro z hz
    have hz' : z = p ∨ z ∈ CompactTree.forestForkNodes V := by
      simpa [CompactTree.forkNodes] using hz
    rcases hz' with rfl | hz'
    · left
      simp [CompactTree.forkNodes]
    · rcases h5 z hz' with h6 | h6
      · left
        simp [CompactTree.forkNodes, h6]
      · right
        exact h6

private theorem FRel_cons_twig (a : ClockLevel) (x : X) (cs : CompactForest X)
    (hcs : CompactTree.orderedForest a cs) :
    FRel a x cs (CompactForest.cons (CompactTree.twig x) cs) ∅ := by
  unfold FRel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [CompactTree.orderedForest]
    refine ⟨fun q' cs' h => ?_, by simp [CompactTree.orderedForks, CompactTree.twig], hcs⟩
    simp [CompactTree.twig] at h
  · simp [CompactTree.forestLabels, CompactTree.labels, CompactTree.twig]
  · show (CompactForest.cons (CompactTree.twig x) cs).size ≤ cs.size + 2
    simp only [CompactForest.size, CompactTree.twig, CompactTree.size]
    omega
  · intro keep hk
    simp [CompactForest.trimKeep, Sites.no_twig hk]
  · intro z hz
    have hz' : z ∈ CompactTree.forestForkNodes cs := by
      simpa [CompactTree.forestForkNodes, CompactTree.forkNodes, CompactTree.twig] using hz
    exact Or.inl hz'

private theorem FRel_cons_head (a : ClockLevel) (x : X) (T T' : CompactTree X)
    (ts : CompactForest X) (K : Set ClockLevel) (hT : TRel a x T T' K)
    (hts : CompactTree.orderedForest a ts) :
    FRel a x (CompactForest.cons T ts) (CompactForest.cons T' ts) K := by
  unfold TRel at hT
  obtain ⟨o1, b1, l1, s1, t1, f1⟩ := hT
  unfold FRel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [CompactTree.orderedForest]
    exact ⟨b1, o1, hts⟩
  · simp only [CompactTree.forestLabels, l1, Multiset.cons_add]
  · simp only [CompactForest.size]
    omega
  · intro keep hk
    simp only [CompactForest.trimKeep, t1 keep hk]
  · intro z hz
    simp only [CompactTree.forestForkNodes, Finset.mem_union] at hz ⊢
    rcases hz with h | h
    · rcases f1 z h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · exact Or.inl (Or.inr h)

private theorem FRel_cons_tail (a : ClockLevel) (x : X) (T : CompactTree X)
    (ts ts' : CompactForest X) (K : Set ClockLevel) (hB : Sites.Before a T)
    (hO : T.orderedForks) (h : FRel a x ts ts' K) :
    FRel a x (CompactForest.cons T ts) (CompactForest.cons T ts') K := by
  unfold FRel at h
  obtain ⟨o, l, s, t, f⟩ := h
  unfold FRel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [CompactTree.orderedForest]
    exact ⟨hB, hO, o⟩
  · simp only [CompactTree.forestLabels, l, Multiset.add_cons]
  · simp only [CompactForest.size]
    omega
  · intro keep hk
    simp only [CompactForest.trimKeep, t keep hk]
  · intro z hz
    simp only [CompactTree.forestForkNodes, Finset.mem_union] at hz ⊢
    rcases hz with h | h
    · exact Or.inl (Or.inl h)
    · rcases f z h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

private theorem FRel_suffix (a : ClockLevel) (x : X) (L W W' : CompactForest X)
    (K : Set ClockLevel) (h : FRel a x W W' K) (hL : CompactTree.orderedForest a L) :
    FRel a x (L.append W) (L.append W') K := by
  unfold FRel at h
  obtain ⟨o, l, s, t, f⟩ := h
  unfold FRel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [orderedForest_append_iff]
    exact ⟨hL, o⟩
  · rw [Spine.append_labels, Spine.append_labels, l, Multiset.add_cons]
  · rw [forest_size_append, forest_size_append]
    omega
  · intro keep hk
    rw [Spine.trim_append, Spine.trim_append, t keep hk]
  · intro z hz
    rw [mem_forest_forks_append] at hz ⊢
    rcases hz with h | h
    · exact Or.inl (Or.inl h)
    · rcases f z h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

private theorem FRel_prefix (a : ClockLevel) (x : X) (L L' W : CompactForest X)
    (K : Set ClockLevel) (h : FRel a x L L' K) (hW : CompactTree.orderedForest a W) :
    FRel a x (L.append W) (L'.append W) K := by
  unfold FRel at h
  obtain ⟨o, l, s, t, f⟩ := h
  unfold FRel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [orderedForest_append_iff]
    exact ⟨o, hW⟩
  · rw [Spine.append_labels, Spine.append_labels, l, Multiset.cons_add]
  · rw [forest_size_append, forest_size_append]
    omega
  · intro keep hk
    rw [Spine.trim_append, Spine.trim_append, t keep hk]
  · intro z hz
    rw [mem_forest_forks_append] at hz ⊢
    rcases hz with h | h
    · rcases f z h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · exact Or.inl (Or.inr h)

private theorem SRel_inner (a : ClockLevel) (x : X) (p : ClockLevel) (L R : CompactForest X)
    (S U : Spine X) (K : Set ClockLevel) (hA : a < p) (hL : CompactTree.orderedForest p L)
    (hR : CompactTree.orderedForest p R) (h : SRel p x S U K) :
    SRel a x (Spine.fork p L S R) (Spine.fork p L U R) K := by
  unfold SRel at h ⊢
  obtain ⟨ht, hc⟩ := h
  refine ⟨?_, ?_⟩
  · show TRel a x (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)))
      (CompactTree.fork p (L.append (CompactForest.cons (U.plug (CompactTree.leaf 0)) R))) K
    exact TRel_fork a x p _ _ K hA
      (FRel_suffix p x L _ _ K (FRel_cons_head p x _ _ R K ht hR) hL)
  · show U.cut p = S.cut p
    exact hc

private theorem SRel_left (a : ClockLevel) (x : X) (p : ClockLevel) (L V : CompactForest X)
    (S : Spine X) (R : CompactForest X) (K : Set ClockLevel) (hA : a < p)
    (hW : CompactTree.orderedForest p (CompactForest.cons (S.plug (CompactTree.leaf 0)) R))
    (hL : FRel p x L V K) :
    SRel a x (Spine.fork p L S R) (Spine.fork p V S R) K := by
  unfold SRel
  refine ⟨?_, rfl⟩
  show TRel a x (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)))
    (CompactTree.fork p (V.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R))) K
  exact TRel_fork a x p _ _ K hA (FRel_prefix p x L V _ K hL hW)

private theorem SRel_right (a : ClockLevel) (x : X) (p : ClockLevel) (L : CompactForest X)
    (S : Spine X) (R V : CompactForest X) (K : Set ClockLevel) (hA : a < p)
    (hL : CompactTree.orderedForest p L) (hSB : Sites.Before p (S.plug (CompactTree.leaf 0)))
    (hSO : (S.plug (CompactTree.leaf 0)).orderedForks) (hR : FRel p x R V K) :
    SRel a x (Spine.fork p L S R) (Spine.fork p L S V) K := by
  unfold SRel
  refine ⟨?_, rfl⟩
  show TRel a x (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)))
    (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) V))) K
  exact TRel_fork a x p _ _ K hA
    (FRel_suffix p x L _ _ K (FRel_cons_tail p x _ R V K hSB hSO hR) hL)

private theorem SRel_atom (a : ClockLevel) (x : X) (p : ClockLevel) (L R : CompactForest X)
    (S : Spine X) (hA : a < p) (hL : CompactTree.orderedForest p L)
    (hW : CompactTree.orderedForest p (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)) :
    SRel a x (Spine.fork p L S R) (Spine.fork p (CompactForest.cons (CompactTree.twig x) L) S R) ∅ := by
  unfold SRel
  refine ⟨?_, rfl⟩
  show TRel a x (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)))
    (CompactTree.fork p ((CompactForest.cons (CompactTree.twig x) L).append
      (CompactForest.cons (S.plug (CompactTree.leaf 0)) R))) ∅
  exact TRel_fork a x p _ _ ∅ hA (FRel_prefix p x L _ _ ∅ (FRel_cons_twig p x L hL) hW)

private theorem SRel_birth (a : ClockLevel) (x : X) (p q : ClockLevel) (L R : CompactForest X)
    (S : Spine X) (hq1 : a < q) (hq2 : q < p)
    (hO : (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R))).orderedForks) :
    SRel a x (Spine.fork p L S R) ((Spine.fork p L S R).lb x q) {q} := by
  unfold SRel
  refine ⟨?_, rfl⟩
  show TRel a x (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)))
    (CompactTree.branchAt q x (CompactTree.fork p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)))) {q}
  refine TRel_branch a x q _ hq1 ?_ hO
  intro p' cs' h
  have hpp : p = p' := (CompactTree.fork.inj h).1
  rw [← hpp]
  exact hq2

mutual
  private theorem tree_cls (w : CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
      (x : X) (a : ClockLevel) (N : ℕ) (T : CompactTree X) (hB : Sites.Before a T)
      (hO : T.orderedForks) (hN : T.size ≤ N) (C : ChoiceFrame (CompactTree X))
      (hC : C ∈ T.choiceFrames w x a) : FrameCls w C (1 + N) (TRel a x T) := by
    cases T with
    | leaf A =>
      rw [CompactTree.choiceFrames] at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · unfold FrameCls
        refine Or.inl ⟨rfl, CompactTree.leaf (Multiset.cons x A), fun _ => rfl, ?_,
          TRel_leaf_atom a x A⟩
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        show |(1:ℝ)| ≤ 1 + N
        rw [abs_one]
        linarith
      · unfold FrameCls
        refine Or.inr ⟨rfl, Ioc a 1, measurableSet_Ioc, rfl, fun q hq => ?_⟩
        exact TRel_branch a x q (CompactTree.leaf A) hq.1 (fun p cs h => by cases h)
          (by simp [CompactTree.orderedForks])
    | fork p cs =>
      rw [CompactTree.choiceFrames, List.mem_append] at hC
      have hap : a < p := hB p cs rfl
      have hO' : CompactTree.orderedForest p cs := hO
      have hN' : cs.size ≤ N := by
        have h0 : 1 + cs.size ≤ N := hN
        omega
      rcases hC with hC | hC
      · obtain ⟨C0, hC0, rfl⟩ := List.mem_map.1 hC
        have hf := forest_cls w hw x p N cs hO' hN' C0 hC0
        exact frameCls_map (CompactTree.fork p) hf (fun U K hU => TRel_fork a x p cs U K hap hU)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl
        · unfold FrameCls
          refine Or.inl ⟨rfl, CompactTree.fork p (CompactForest.cons (CompactTree.twig x) cs),
            fun _ => rfl, ?_, TRel_fork a x p cs _ ∅ hap (FRel_cons_twig p x cs hO')⟩
          have hl : cs.length ≤ N := by
            have := cs.length_le_size
            omega
          exact coeff_bound w hw p cs.length N hl
        · unfold FrameCls
          refine Or.inr ⟨rfl, Ioo a p, measurableSet_Ioo, rfl, fun q hq => ?_⟩
          refine TRel_branch a x q (CompactTree.fork p cs) hq.1 ?_ hO
          intro p' cs' h
          have hpp : p = p' := (CompactTree.fork.inj h).1
          rw [← hpp]
          exact hq.2
  termination_by structural T

  private theorem forest_cls (w : CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
      (x : X) (a : ClockLevel) (N : ℕ) (ts : CompactForest X) (hO : CompactTree.orderedForest a ts)
      (hN : ts.size ≤ N) (C : ChoiceFrame (CompactForest X))
      (hC : C ∈ ts.forestChoiceFrames w x a) : FrameCls w C (1 + N) (FRel a x ts) := by
    cases ts with
    | nil => simp [CompactForest.forestChoiceFrames] at hC
    | cons T rest =>
      rw [CompactForest.forestChoiceFrames, List.mem_append] at hC
      simp only [CompactTree.orderedForest] at hO
      obtain ⟨hTB, hTO, hRO⟩ := hO
      simp only [CompactForest.size] at hN
      rcases hC with hC | hC
      · obtain ⟨C0, hC0, rfl⟩ := List.mem_map.1 hC
        have hf := tree_cls w hw x a N T hTB hTO (by omega) C0 hC0
        exact frameCls_map (fun U => CompactForest.cons U rest) hf
          (fun U K hU => FRel_cons_head a x T U rest K hU hRO)
      · obtain ⟨C0, hC0, rfl⟩ := List.mem_map.1 hC
        have hf := forest_cls w hw x a N rest hRO (by omega) C0 hC0
        exact frameCls_map (CompactForest.cons T) hf
          (fun U K hU => FRel_cons_tail a x T rest U K hTB hTO hU)
  termination_by structural ts
end

private theorem spine_cls (w : CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
    (x : X) (N : ℕ) (S : Spine X) :
    ∀ (a : ClockLevel), Sites.Before a (S.plug (CompactTree.leaf 0)) →
      (S.plug (CompactTree.leaf 0)).orderedForks → S.size ≤ N →
      ∀ C : ChoiceFrame (Spine X), C ∈ S.outsideFrames w x a → FrameCls w C (1 + N) (SRel a x S) := by
  induction S with
  | hole =>
    intro a _ _ _ C hC
    simp [Spine.outsideFrames] at hC
  | fork p L S R ih =>
    intro a hB hO hN C hC
    have hO' : CompactTree.orderedForest p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)) := hO
    have hA : a < p := hB p (L.append (CompactForest.cons (S.plug (CompactTree.leaf 0)) R)) rfl
    obtain ⟨hLO, hW⟩ := ordered_split p L R (S.plug (CompactTree.leaf 0)) hO'
    have hW' : Sites.Before p (S.plug (CompactTree.leaf 0)) ∧
        (S.plug (CompactTree.leaf 0)).orderedForks ∧ CompactTree.orderedForest p R := hW
    obtain ⟨hSB, hSO, hRO⟩ := hW'
    have hN' : 1 + L.size + S.size + R.size ≤ N := hN
    simp only [Spine.outsideFrames, List.mem_append] at hC
    rcases hC with ((hC | hC) | hC) | hC
    · obtain ⟨C0, hC0, rfl⟩ := List.mem_map.1 hC
      have hf := ih p hSB hSO (by omega) C0 hC0
      exact frameCls_map (fun U => Spine.fork p L U R) hf
        (fun U K hU => SRel_inner a x p L R S U K hA hLO hRO hU)
    · obtain ⟨C0, hC0, rfl⟩ := List.mem_map.1 hC
      have hf := forest_cls w hw x p N L hLO (by omega) C0 hC0
      exact frameCls_map (fun U => Spine.fork p U S R) hf
        (fun U K hU => SRel_left a x p L U S R K hA hW hU)
    · obtain ⟨C0, hC0, rfl⟩ := List.mem_map.1 hC
      have hf := forest_cls w hw x p N R hRO (by omega) C0 hC0
      exact frameCls_map (fun U => Spine.fork p L S U) hf
        (fun U K hU => SRel_right a x p L S R U K hA hLO hSB hSO hU)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · unfold FrameCls
        refine Or.inl ⟨rfl, Spine.fork p (CompactForest.cons (CompactTree.twig x) L) S R, fun _ => rfl,
          ?_, SRel_atom a x p L R S hA hLO hW⟩
        have hl : L.length + (1 + R.length) ≤ N := by
          have := L.length_le_size
          have := R.length_le_size
          omega
        exact coeff_bound w hw p (L.length + (1 + R.length)) N hl
      · unfold FrameCls
        refine Or.inr ⟨rfl, Ioo a p, measurableSet_Ioo, rfl, fun q hq => ?_⟩
        exact SRel_birth a x p q L R S hq.1 hq.2 hO

mutual
  private theorem tree_len (w : CompactWeights) [IsFiniteMeasure w.free] (x : X) (a : ClockLevel)
      (T : CompactTree X) : (T.choiceFrames w x a).length = 2 * T.size := by
    cases T with
    | leaf A => simp [CompactTree.choiceFrames, CompactTree.size]
    | fork p cs =>
      simp only [CompactTree.choiceFrames, List.length_append, List.length_map, List.length_cons,
        List.length_nil, CompactTree.size, forest_len w x p cs]
      omega
  termination_by structural T

  private theorem forest_len (w : CompactWeights) [IsFiniteMeasure w.free] (x : X) (a : ClockLevel)
      (ts : CompactForest X) : (ts.forestChoiceFrames w x a).length = 2 * ts.size := by
    cases ts with
    | nil => simp [CompactForest.forestChoiceFrames, CompactForest.size]
    | cons T rest =>
      simp only [CompactForest.forestChoiceFrames, List.length_append, List.length_map,
        CompactForest.size, tree_len w x a T, forest_len w x a rest]
      omega
  termination_by structural ts
end

private theorem spine_len (w : CompactWeights) [IsFiniteMeasure w.free] (x : X) (a : ClockLevel)
    (S : Spine X) : (S.outsideFrames w x a).length = 2 * S.size := by
  induction S generalizing a with
  | hole => simp [Spine.outsideFrames, Spine.size]
  | fork p L S R ih =>
    simp only [Spine.outsideFrames, List.length_append, List.length_map, List.length_cons,
      List.length_nil, Spine.size, ih, forest_len w x p L, forest_len w x p R]
    omega

private theorem sum_abs_le {Y : Type} (F : Y → ℝ) (c : ℝ) (L : List (ChoiceFrame Y))
    (h : ∀ C ∈ L, |C.eval F| ≤ c) : |ChoiceFrame.sum F L| ≤ (L.length : ℝ) * c := by
  induction L with
  | nil => simp [ChoiceFrame.sum]
  | cons C L ih =>
    have h1 := h C (by simp)
    have h2 := ih (fun D hD => h D (by simp [hD]))
    rw [ChoiceFrame.sum_cons]
    calc |C.eval F + ChoiceFrame.sum F L| ≤ |C.eval F| + |ChoiceFrame.sum F L| := abs_add_le _ _
      _ ≤ c + (L.length : ℝ) * c := add_le_add h1 h2
      _ = ((C :: L).length : ℝ) * c := by simp; ring

private theorem integral_restrict_le (μ : Measure ClockLevel) [IsFiniteMeasure μ]
    (hm : μ.real univ ≤ 1) (f : ClockLevel → ℝ) (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z)
    (A : Set ClockLevel) (U M V : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    ∫ q in A, (U * (M + f q) + V) ∂μ ≤ U * (M + ∫ z, f z ∂μ) + V := by
  have e : (fun q => U * (M + f q) + V) = fun q => (U * M + V) + U * f q := by
    funext q
    ring
  have hI1 : Integrable (fun _ : ClockLevel => U * M + V) (μ.restrict A) := integrable_const _
  have hI2 : Integrable (fun q => U * f q) (μ.restrict A) := (hf.const_mul U).integrableOn
  rw [e, integral_add hI1 hI2, setIntegral_const, integral_const_mul, smul_eq_mul]
  have h1 : ∫ q in A, f q ∂μ ≤ ∫ q, f q ∂μ :=
    setIntegral_le_integral hf (Filter.Eventually.of_forall hf0)
  have h2 : μ.real A ≤ 1 :=
    (measureReal_mono (μ := μ) (subset_univ A) (measure_ne_top _ _)).trans hm
  have h4 : 0 ≤ U * M + V := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_left h1 hU]

private theorem secantAdd_of_SRel (S U : Spine X) (i : X) (K : Set ClockLevel)
    (h : SRel 0 i S U K) : SKSharp.Low.SecantAdd S U i := by
  unfold SRel at h
  obtain ⟨⟨o, b, l, s, e, _⟩, hc⟩ := h
  have hl : U.labels = Multiset.cons i S.labels := by
    have l' := l
    rw [Spine.plug_labels, Spine.plug_labels] at l'
    simpa [CompactTree.labels] using l'
  have hs : U.size ≤ S.size + 2 := by
    have s' := s
    rw [plug_size, plug_size] at s'
    have h1 : (CompactTree.leaf (0 : Multiset X)).size = 1 := rfl
    rw [h1] at s'
    omega
  exact ⟨⟨o, b, hc, hl⟩, hs, e⟩

private theorem cap_of_SRel (S U : Spine X) (f : ClockLevel → ℝ) (M R : ℝ) (i : X)
    (K : Set ClockLevel) (h : SRel 0 i S U K) (hcap : SKSharp.Low.SecantCap S f M)
    (hMR : M ≤ R) (hK : ∀ z ∈ K, f z ≤ R) : SKSharp.Low.SecantCap U f R := by
  unfold SRel at h
  obtain ⟨ht, _⟩ := h
  unfold TRel at ht
  intro z hz
  rcases ht.2.2.2.2.2 z hz with h1 | h1
  · exact (hcap z h1).trans hMR
  · exact hK z h1

private theorem frame_eval_bound (w : CompactWeights) [IsFiniteMeasure w.free]
    (hw : w.Bounded 1 1) (N : ℕ) (f : ClockLevel → ℝ) (hf : Integrable f w.free)
    (hf0 : ∀ z, 0 ≤ f z) (M U V : ℝ) (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (S : Spine X) (i : X) (F : Spine X → ℝ)
    (hcap : SKSharp.Low.SecantCap S f M)
    (hAdd : ∀ T : Spine X, SKSharp.Low.SecantAdd S T i → ∀ R : ℝ, M ≤ R →
      SKSharp.Low.SecantCap T f R → |F T| ≤ U * R + V)
    (C : ChoiceFrame (Spine X)) (hC : FrameCls w C (1 + N) (SRel 0 i S)) :
    |C.eval F| ≤ (1 + (N:ℝ)) * (U * (M + ∫ z, f z ∂w.free) + V) := by
  have hI0 : 0 ≤ ∫ z, f z ∂w.free := integral_nonneg hf0
  have hB0 : 0 ≤ U * (M + ∫ z, f z ∂w.free) + V := by
    have := mul_nonneg hU (add_nonneg hM hI0)
    linarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hmass : w.free.real univ ≤ 1 := hw.free
  unfold FrameCls at hC
  rcases hC with ⟨hlaw, Z, hres, hc, hR⟩ | ⟨hco, A, hA, hlaw, hR⟩
  · have hcapZ : SKSharp.Low.SecantCap Z f M :=
      cap_of_SRel S Z f M M i ∅ hR hcap le_rfl (fun z hz => by simp at hz)
    have hZ : |F Z| ≤ U * M + V := hAdd Z (secantAdd_of_SRel S Z i ∅ hR) M le_rfl hcapZ
    have hev : C.eval F = C.coeff * F Z := by
      simp [ChoiceFrame.eval, hlaw, hres]
    have hUB : U * M + V ≤ U * (M + ∫ z, f z ∂w.free) + V := by
      nlinarith [mul_nonneg hU hI0]
    rw [hev, abs_mul]
    have hc0 : 0 ≤ |C.coeff| := abs_nonneg _
    nlinarith [mul_le_mul hc hZ (abs_nonneg _) (by linarith)]
  · have hmono : ∀ q ∈ A, |F (C.result q)| ≤ U * (M + f q) + V := by
      intro q hq
      have hSR := hR q hq
      have hcapq : SKSharp.Low.SecantCap (C.result q) f (M + f q) :=
        cap_of_SRel S (C.result q) f M (M + f q) i {q} hSR hcap (by linarith [hf0 q])
          (fun z hz => by
            rw [Set.mem_singleton_iff.mp hz]
            linarith [hf0 q])
      exact hAdd (C.result q) (secantAdd_of_SRel S _ i _ hSR) (M + f q) (by linarith [hf0 q]) hcapq
    have hg0 : Integrable (fun q => (U * M + V) + U * f q) w.free :=
      (integrable_const _).add (hf.const_mul U)
    have hg : Integrable (fun q => U * (M + f q) + V) w.free :=
      hg0.congr (Filter.Eventually.of_forall fun q => by ring)
    have hI : ‖∫ q, F (C.result q) ∂(w.free.restrict A)‖ ≤
        ∫ q, (U * (M + f q) + V) ∂(w.free.restrict A) := by
      apply norm_integral_le_of_norm_le hg.integrableOn
      refine (ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall fun q hq => ?_)
      rw [Real.norm_eq_abs]
      exact hmono q hq
    have hev : C.eval F = -(∫ q, F (C.result q) ∂(w.free.restrict A)) := by
      simp only [ChoiceFrame.eval, hco, hlaw]
      ring
    have hB := integral_restrict_le w.free hmass f hf hf0 A U M V hU hM hV
    rw [hev, abs_neg, ← Real.norm_eq_abs]
    have hfin : ‖∫ q, F (C.result q) ∂(w.free.restrict A)‖ ≤
        U * (M + ∫ z, f z ∂w.free) + V := hI.trans hB
    nlinarith [mul_nonneg hN0 hB0]

public theorem SecantChoice : SKSharp.Low.SecantChoiceStatement := by
  intro I w hfin hwB _ _ S i hS f M U V hf hf0 hM hU hV hcap F _ _ hAdd
  have hS' : Sites.Before 0 (S.plug (CompactTree.leaf 0)) ∧
      (S.plug (CompactTree.leaf 0)).orderedForks := hS
  have hsum := sum_abs_le F ((1 + (S.size:ℝ)) * (U * (M + ∫ z, f z ∂w.free) + V))
    (S.outsideFrames w i 0)
    (fun C hC => frame_eval_bound w hwB S.size f hf hf0 M U V hM hU hV S i F hcap hAdd C
      (spine_cls w hwB i S.size S 0 hS'.1 hS'.2 le_rfl C hC))
  rw [spine_len] at hsum
  rw [Spine.outside_eq_outsideFrames]
  have hI0 : 0 ≤ ∫ z, f z ∂w.free := integral_nonneg hf0
  have hB0 : 0 ≤ U * (M + ∫ z, f z ∂w.free) + V := by
    have := mul_nonneg hU (add_nonneg hM hI0)
    linarith
  push_cast at hsum
  have hk := mul_nonneg hB0
    (show (0:ℝ) ≤ 2 * (S.size:ℝ)^2 + 14 * (S.size:ℝ) + 16 by positivity)
  nlinarith [hk, hsum]
