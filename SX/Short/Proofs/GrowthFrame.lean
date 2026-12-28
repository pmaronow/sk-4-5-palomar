module
public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKSharp SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites
open scoped Classical

open SKUpper

set_option maxHeartbeats 400000

section Helpers

variable {X : Type}

private theorem pf_twig_mem (c a : X) :
    a ∈ CompactTree.labels (CompactTree.twig c) ↔ a = c := by
  simp [CompactTree.labels, CompactTree.twig]

private theorem pf_twig_shareLeaf {a b c : X}
    (h : CompactTree.shareLeaf a b (CompactTree.twig c)) : a = b := by
  simp [CompactTree.shareLeaf, CompactTree.twig] at h
  exact h.1.trans h.2.symm

private theorem pf_combTree_nil (x y : X) (p : ClockLevel) :
    combTree x y p [] = CompactTree.fork p (CompactForest.cons (CompactTree.twig x)
      (CompactForest.cons (CompactTree.twig y) CompactForest.nil)) := rfl

private theorem pf_combTree_cons (x y : X) (p q : ClockLevel) (c d : X)
    (b : Observations X) :
    combTree x y p ((q, c, d) :: b) = CompactTree.fork q (CompactForest.cons (CompactTree.twig c)
      (CompactForest.cons (CompactTree.twig d)
        (CompactForest.cons (combTree x y p b) CompactForest.nil))) := rfl

private theorem pf_mem_labels_iff (x y : X) (p : ClockLevel) (b : Observations X) (c : X) :
    c ∈ CompactTree.labels (combTree x y p b) ↔
      c ∈ b.flatMap (fun z => [z.2.1, z.2.2]) ∨ c = x ∨ c = y := by
  rw [comb_labels]
  simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_cons, Multiset.notMem_zero,
    or_false]

private theorem pf_forkNodes (x y : X) (p : ClockLevel) (b : Observations X) :
    ∀ q ∈ (combTree x y p b).forkNodes, q = p ∨ ∃ e ∈ b, e.1 = q := by
  induction b with
  | nil =>
    intro q hq
    rw [pf_combTree_nil] at hq
    simp [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig] at hq
    exact Or.inl hq
  | cons e b ih =>
    obtain ⟨r, c, d⟩ := e
    intro q hq
    rw [pf_combTree_cons] at hq
    simp [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig] at hq
    rcases hq with hq | hq
    · exact Or.inr ⟨(r, c, d), by simp, hq.symm⟩
    · rcases ih q hq with h | ⟨e, he, he'⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, by simp [he], he'⟩

private theorem pf_shareLeaf (x y : X) (p : ClockLevel) (b : Observations X) (a c : X)
    (h : CompactTree.shareLeaf a c (combTree x y p b)) : a = c := by
  induction b with
  | nil =>
    rw [pf_combTree_nil] at h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest, or_false] at h
    rcases h with h | h
    · exact pf_twig_shareLeaf h
    · exact pf_twig_shareLeaf h
  | cons e b ih =>
    obtain ⟨r, c', d'⟩ := e
    rw [pf_combTree_cons] at h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest, or_false] at h
    rcases h with h | h | h
    · exact pf_twig_shareLeaf h
    · exact pf_twig_shareLeaf h
    · exact ih h

private theorem pf_sharedLevel_base (x y : X) (p : ClockLevel) (hxy : x ≠ y)
    (b : Observations X) :
    CompactTree.sharedLevel x y (combTree x y p b) = p := by
  induction b with
  | nil =>
    rw [pf_combTree_nil]
    simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, pf_twig_mem, hxy, Ne.symm hxy]
  | cons e b ih =>
    obtain ⟨r, c, d⟩ := e
    rw [pf_combTree_cons]
    have h1 : ¬ (x ∈ CompactTree.labels (CompactTree.twig c) ∧
        y ∈ CompactTree.labels (CompactTree.twig c)) := by
      rintro ⟨h1, h2⟩
      rw [pf_twig_mem] at h1 h2
      exact hxy (h1.trans h2.symm)
    have h2 : ¬ (x ∈ CompactTree.labels (CompactTree.twig d) ∧
        y ∈ CompactTree.labels (CompactTree.twig d)) := by
      rintro ⟨h1, h2⟩
      rw [pf_twig_mem] at h1 h2
      exact hxy (h1.trans h2.symm)
    have h3 : x ∈ CompactTree.labels (combTree x y p b) ∧
        y ∈ CompactTree.labels (combTree x y p b) :=
      ⟨(pf_mem_labels_iff x y p b x).2 (Or.inr (Or.inl rfl)),
        (pf_mem_labels_iff x y p b y).2 (Or.inr (Or.inr rfl))⟩
    simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, h3,
      and_self, ↓reduceIte, ih]

private theorem pf_sharedLevel_mid (x y : X) (p : ClockLevel) :
    ∀ (b : Observations X), ((b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y]).Nodup →
      ∀ (q : ClockLevel) (c d : X), (q, c, d) ∈ b → c ≠ d →
        CompactTree.sharedLevel c d (combTree x y p b) = q := by
  intro b
  induction b with
  | nil =>
    intro _ q c d hm _
    simp at hm
  | cons e b ih =>
    obtain ⟨r, c', d'⟩ := e
    intro hnd q c d hm hcd
    have hnd' : (c' :: d' :: ((b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y])).Nodup := by
      simpa [List.flatMap_cons] using hnd
    have hc'notR : c' ∉ (b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y] :=
      fun h => (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ h)
    have hd'notR : d' ∉ (b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y] :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
    have hR : ((b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y]).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
    have hnot : ∀ t, t ∉ (b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y] →
        t ∉ CompactTree.labels (combTree x y p b) := by
      intro t ht h
      rw [pf_mem_labels_iff] at h
      apply ht
      rcases h with h | h | h <;> simp [h]
    rw [pf_combTree_cons]
    rcases List.mem_cons.mp hm with hm | hm
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have hcl := hnot _ hc'notR
      have hdl := hnot _ hd'notR
      have h1 : ¬ (c ∈ CompactTree.labels (CompactTree.twig c) ∧
          d ∈ CompactTree.labels (CompactTree.twig c)) := by
        rintro ⟨h1, h2⟩
        rw [pf_twig_mem] at h1 h2
        exact hcd (h1.trans h2.symm)
      have h2 : ¬ (c ∈ CompactTree.labels (CompactTree.twig d) ∧
          d ∈ CompactTree.labels (CompactTree.twig d)) := by
        rintro ⟨h1, h2⟩
        rw [pf_twig_mem] at h1 h2
        exact hcd h1
      have h3 : ¬ (c ∈ CompactTree.labels (combTree x y p b) ∧
          d ∈ CompactTree.labels (combTree x y p b)) := fun h => hcl h.1
      simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, h3, ↓reduceIte]
    · have hcin : c ∈ CompactTree.labels (combTree x y p b) :=
        (pf_mem_labels_iff x y p b c).2 (Or.inl (List.mem_flatMap.2 ⟨(q, c, d), hm, by simp⟩))
      have hdin : d ∈ CompactTree.labels (combTree x y p b) :=
        (pf_mem_labels_iff x y p b d).2 (Or.inl (List.mem_flatMap.2 ⟨(q, c, d), hm, by simp⟩))
      have h1 : ¬ (c ∈ CompactTree.labels (CompactTree.twig c') ∧
          d ∈ CompactTree.labels (CompactTree.twig c')) := by
        rintro ⟨h1, h2⟩
        rw [pf_twig_mem] at h1 h2
        exact hcd (h1.trans h2.symm)
      have h2 : ¬ (c ∈ CompactTree.labels (CompactTree.twig d') ∧
          d ∈ CompactTree.labels (CompactTree.twig d')) := by
        rintro ⟨h1, h2⟩
        rw [pf_twig_mem] at h1 h2
        exact hcd (h1.trans h2.symm)
      have h3 : c ∈ CompactTree.labels (combTree x y p b) ∧
          d ∈ CompactTree.labels (combTree x y p b) := ⟨hcin, hdin⟩
      simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, h3, ↓reduceIte]
      exact ih hR q c d hm hcd

private theorem pf_nodup_of_labels (x y : X) (p : ClockLevel) (b : Observations X)
    (h : (combTree x y p b).labels.Nodup) :
    ((b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y]).Nodup := by
  rw [comb_labels] at h
  have e : ((((b.flatMap (fun z => [z.2.1, z.2.2])) ++ [x, y] : List X)) : Multiset X) =
      ((b.flatMap (fun z => [z.2.1, z.2.2]) : List X) : Multiset X) + (x ::ₘ y ::ₘ 0) := by
    exact (Multiset.coe_add _ _).symm
  rw [← Multiset.coe_nodup, e]
  exact h

private theorem pf_fork_range {j : ℕ} (y : JointTimes j)
    (q : ClockLevel) (hq : q ∈ (jointTree y).forkNodes) :
    q ∈ Set.range (fun i : Option (Fin j) => i.elim y.2 y.1) := by
  rcases pf_forkNodes (Sum.inl (none, false)) (Sum.inl (none, true)) y.2 (jointPast y.1) q hq
    with h | ⟨e, he, he'⟩
  · exact ⟨none, h.symm⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨some i, he'⟩

end Helpers

private theorem pf_frame (j : ℕ) {p : GrowthSetup} {N : ℕ}
    (hSE : StrictExpansionStatement) (hJG : JointGrowthStatement)
    (R : GrowthRow p N) (hF : growthBase R j) (k : ℕ) : growthFrame R k := by
  intro w y hy he
  obtain ⟨⟨hsc, -⟩, -⟩ := hF
  obtain ⟨-, -, hβ, -, -, -, -, -, -, -, -, -, -, -, -, hvar, -⟩ := hsc
  obtain ⟨C, hC⟩ := hJG p.β p.hβ 3 le_rfl
  have hsize : (jointTree y).size = 3 * w.h + 3 := by
    obtain ⟨-, hs, -⟩ := hC R.D w.n w.hn w.hN hβ w.ht w.hc w.h y
    exact hs
  obtain ⟨hord, hocc, hlab, -⟩ :=
    hSE R.D w.n w.hn w.hN w.ht w.hc hvar w.h 3 ({0, 1, 2, 3} : Finset ℕ) le_rfl
      (by decide) y hy (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hy' : (List.ofFn y.1 ++ [y.2]).Pairwise (· < ·) ∧
      ∀ q ∈ (List.ofFn y.1 ++ [y.2]), q ∈ Ioo (0:Level) 1 ∩ freeSupport R.D := hy
  have hmark : ∀ i : Option (Fin w.h), (i.elim y.2 y.1) ∈ Ioo (0:Level) 1 ∩ freeSupport R.D := by
    intro i
    cases i with
    | none => exact hy'.2 _ (by simp)
    | some i => exact hy'.2 _ (by simp)
  have hlabNodup : (jointTree y).labels.Nodup := by
    rw [hlab]
    exact Finset.nodup _
  have hnd := pf_nodup_of_labels (Sum.inl (none, false)) (Sum.inl (none, true)) y.2
    (jointPast y.1) hlabNodup
  have hdiff : ∀ i : Option (Fin w.h),
      (Sum.inl (i, false) : Option (Fin w.h) × Bool ⊕ (ℕ × Bool)) ≠ Sum.inl (i, true) := by
    intro i h
    simp at h
  have hrange : ∀ q ∈ (jointTree y).forkNodes,
      q ∈ Set.range (fun i : Option (Fin w.h) => i.elim y.2 y.1) :=
    fun q hq => pf_fork_range y q hq
  have hsl : ∀ i : Option (Fin w.h),
      CompactTree.sharedLevel (Sum.inl (i, false) : Option (Fin w.h) × Bool ⊕ (ℕ × Bool))
        (Sum.inl (i, true)) (jointTree y) = i.elim y.2 y.1 := by
    intro i
    cases i with
    | none =>
      exact pf_sharedLevel_base (Sum.inl (none, false)) (Sum.inl (none, true)) y.2
        (hdiff none) (jointPast y.1)
    | some i =>
      have hmem : (y.1 i, (Sum.inl (some i, false)), (Sum.inl (some i, true))) ∈ jointPast y.1 :=
        List.mem_ofFn.mpr ⟨i, rfl⟩
      exact pf_sharedLevel_mid (Sum.inl (none, false)) (Sum.inl (none, true)) y.2
        (jointPast y.1) hnd (y.1 i) (Sum.inl (some i, false)) (Sum.inl (some i, true))
        hmem (hdiff (some i))
  have hnsh : ∀ i : Option (Fin w.h),
      ¬ CompactTree.shareLeaf (Sum.inl (i, false) : Option (Fin w.h) × Bool ⊕ (ℕ × Bool))
        (Sum.inl (i, true)) (jointTree y) := fun i h =>
    hdiff i (pf_shareLeaf (Sum.inl (none, false)) (Sum.inl (none, true)) y.2
      (jointPast y.1) _ _ h)
  refine { meas := fun _ => measurable_const
           diff := fun i => by simp
           support := Filter.Eventually.of_forall fun _ i => (hmark i).2
           moment := Filter.Eventually.of_forall fun _ i => he i
           diagram := Filter.Eventually.of_forall fun _ =>
             ⟨hlab, hord, hocc, le_of_eq hsize, hrange, fun i => ⟨hnsh i, hsl i⟩⟩ }

public theorem GrowthFrame : SKSharp.GrowthFrameStatement := by
  intro hSE hJG p j
  exact Filter.Eventually.of_forall fun k =>
    Filter.Eventually.of_forall fun N => fun R hF => pf_frame j hSE hJG R hF k

end SKSharp.Short.Proofs
