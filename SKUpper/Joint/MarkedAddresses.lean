module
public import SKUpper.Marked.GenealogyAttach
public import SKUpper.Marked.GenealogyShared

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKUpper

theorem skeletonExistence_of_deps :
    PrescribedHistoryExistenceStatement → SkeletonExistenceStatement := by
  intro history k G hk
  obtain ⟨H, hOriginal, _⟩ := history k 0 G Fin.elim0 hk (fun i => i.elim0)
  exact ⟨H.vertices, H.skeleton, ⟨hOriginal ▸ H.contraction⟩⟩

private theorem terminal_descendant {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v + 1)) : ∃ a, onAncestry T i (T.terminal a) := by
  have walk (n : ℕ) : ∀ j : Fin (v + 1), v - j.val = n →
      ∃ a, onAncestry T j (T.terminal a) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      obtain hTop | hBelow := eq_or_lt_of_le (show (T.level j : ℝ) ≤ 1 from (T.level j).2.2)
      · obtain ⟨a, ha⟩ := T.occupied j (Subtype.ext hTop)
        exact ⟨a, 0, Nat.zero_le _, ha⟩
      · obtain ⟨child, hChild, hParent⟩ := T.continues j hBelow
        have hLater : j.val < child.val := hParent ▸ (T.parentEarlier child hChild).1
        obtain ⟨a, depth, hDepth, hAscend⟩ := ih (v - child.val) (by omega) child rfl
        have hBound := T.ascend_val_le (T.terminal a) depth
        rw [hAscend] at hBound
        have hNonzero : child.val ≠ 0 := fun h => hChild (Fin.ext h)
        exact ⟨a, depth + 1, by omega, by rw [ascend, hAscend, hParent]⟩
  exact walk (v - i.val) i rfl

private theorem legalAddress_before_meet {v k : ℕ} (T : MarkedSkeleton v k)
    (b : TreeAddress v) (hLegal : legalAddress T b) (i j : Fin k)
    (hi : onAncestry T b.1 (T.terminal i)) (hj : onAncestry T b.1 (T.terminal j)) :
    b.2 ≤ addressMeet T (T.terminal i, 1) (T.terminal j, 1) := by
  have hBelow : b.2 ≤ T.level b.1 := hLegal.elim (fun h => h.le) (fun h => h.2.le)
  have hOne : b.2 ≤ 1 := b.2.2.2
  unfold addressMeet
  split
  · simpa only [min_self] using hOne
  split
  · exact hOne
  split
  · exact hOne
  let common : Set ℝ := {r | ∃ a, onAncestry T a (T.terminal i) ∧
    onAncestry T a (T.terminal j) ∧ r = (T.level a : ℝ)}
  have hMember : (T.level b.1 : ℝ) ∈ common := ⟨b.1, hi, hj, rfl⟩
  have hUpper : ∀ r ∈ common, r ≤ (1 : ℝ) := by
    rintro _ ⟨a, _, _, rfl⟩
    exact (T.level a).2.2
  have hs := le_csSup (show BddAbove common from ⟨1, hUpper⟩) hMember
  have hRange : sSup common ∈ Icc (0 : ℝ) 1 :=
    ⟨(T.level b.1).2.1.trans hs, csSup_le ⟨_, hMember⟩ hUpper⟩
  change b.2 ≤ projIcc 0 1 (by norm_num) (sSup common)
  rw [projIcc_of_mem _ hRange]
  exact le_trans (show (b.2 : ℝ) ≤ (T.level b.1 : ℝ) from hBelow) hs

theorem observedAddress_of_sameOriginalTerminal :
    SameOriginalTerminalStatement → ObservedAddressStatement := by
  intro terminalMeets m k R _ H b hLegal
  refine ⟨terminal_descendant H.skeleton b.1, ?_⟩
  intro i j hi hj
  have hBefore := legalAddress_before_meet H.skeleton b hLegal i j hi hj
  rw [← terminalMeets H.vertices k H.skeleton H.original ⟨H.contraction⟩ i j] at hBefore
  exact Filter.Eventually.of_forall fun z =>
    fieldAlong_agree_before_meet R H.original.level H.original.schedule.1 H.original.tree
      (H.original.labels i) (H.original.labels j) 0 z.2 b.2 hBefore

end SKUpper
