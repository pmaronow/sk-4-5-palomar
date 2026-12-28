module
public import SX.Short.Statements.TiesPair

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private lemma mem_dom_iff {D : Trial} {j : ℕ} (x : JointTimes j) :
    x ∈ jointDomain D j (· ≤ ·) ↔
      (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
        ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D :=
  Iff.rfl

private lemma dom_last {D : Trial} {j : ℕ} (v : Fin j → Level) (s u : Level)
    (hd : (v, s) ∈ jointDomain D j (· ≤ ·))
    (hu : u ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hs : s ≤ u) :
    (v, u) ∈ jointDomain D j (· ≤ ·) := by
  rw [mem_dom_iff] at hd ⊢
  obtain ⟨hp, hm⟩ := hd
  have hA := List.pairwise_append.mp hp
  refine ⟨List.pairwise_append.mpr ⟨hA.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, ?_⟩
  · rw [List.mem_singleton] at hb
    subst hb
    exact (hA.2.2 a ha s (List.mem_singleton_self s)).trans hs
  · intro p hp'
    rcases List.mem_append.mp hp' with h | h
    · exact hm p (List.mem_append.mpr (Or.inl h))
    · rw [List.mem_singleton] at h
      subst h
      exact hu

private lemma dom_snoc {D : Trial} {j : ℕ} (v : Fin j → Level) (t : Level)
    (hd : (v, t) ∈ jointDomain D j (· ≤ ·)) :
    (Fin.snoc (α := fun _ => Level) v t, t) ∈ jointDomain D (j+1) (· ≤ ·) := by
  rw [mem_dom_iff] at hd ⊢
  have hl : List.ofFn (Fin.snoc (α := fun _ => Level) v t : Fin (j+1) → Level) =
      List.ofFn v ++ [t] := by
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]
  obtain ⟨hp, hm⟩ := hd
  have hA := List.pairwise_append.mp hp
  rw [hl]
  refine ⟨List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, ?_⟩
  · rw [List.mem_singleton] at hb
    subst hb
    rcases List.mem_append.mp ha with h | h
    · exact hA.2.2 a h b (List.mem_singleton_self b)
    · rw [List.mem_singleton] at h
      subst h
      exact le_refl _
  · intro p hp'
    rw [List.mem_append] at hp'
    rcases hp' with h | h
    · exact hm p h
    · rw [List.mem_singleton] at h
      subst h
      exact hm _ (List.mem_append.mpr (Or.inr (List.mem_singleton_self _)))

private lemma child_ignores {D : Trial} {j : ℕ} (G : JointTest j D.N) (p : Level) (W : ℝ)
    (hG : shortTieIgnores D G) : shortTieIgnores D (shortTieChild D G p W) := by
  unfold shortTieIgnores Heat.Sites.IgnoresMovingPair at *
  intro z z' h
  have hearly : ∀ o : JointName j, o ≠ (none,false) → shortTieEarlier o ≠ (none,false) := by
    intro o ho he
    apply ho
    rcases o with ⟨a, b⟩
    cases a <;> simp_all [shortTieEarlier]
  have hearly' : ∀ o : JointName j, o ≠ (none,true) → shortTieEarlier o ≠ (none,true) := by
    intro o ho he
    apply ho
    rcases o with ⟨a, b⟩
    cases a <;> simp_all [shortTieEarlier]
  have h1 := h (some (Fin.last j), false) (by simp) (by simp)
  have h2 := h (some (Fin.last j), true) (by simp) (by simp)
  have h3 := hG (z ∘ shortTieEarlier) (z' ∘ shortTieEarlier)
    (fun o ho1 ho2 => h _ (hearly o ho1) (hearly' o ho2))
  simp only [shortTieChild]
  rw [h1, h2, h3]

private lemma center_ignores {D : Trial} (ht : 0 < D.ρ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) (hG : shortTieIgnores D G) :
    shortTieIgnores D (shortTieCenter D ht x G) := by
  unfold shortTieIgnores Heat.Sites.IgnoresMovingPair at *
  intro z z' h
  simp only [shortTieCenter]
  rw [hG z z' h]

public theorem ShortTieNest : SKSharp.ShortTieNestStatement := by
  unfold SKSharp.ShortTieNestStatement
  intro d η r A H W z hz n v G s hstart p δ P
  obtain ⟨hd, hlast, hign, hsz⟩ := hstart
  have hpt : ∀ c, (v, p 0 c) ∈ jointDomain d.D (n+1) (· ≤ ·) := fun c =>
    dom_last v s (p 0 c) hd (hz.marks 0 (by norm_num) c) (hsz.trans (hz.first c).le)
  refine ⟨⟨hd, hlast, hign, hpt, hz.gap 0 (by norm_num)⟩, ?_⟩
  intro b t
  have hT : (v, p 0 b) ∈ jointDomain d.D (n+1) (· ≤ ·) := hpt b
  have hbot := dom_snoc v (p 0 b) hT
  refine ⟨hbot, ?_, child_ignores P (p 0 b) W (center_ignores d.ht.1 (v,s) G hign), ?_,
    hz.gap 1 (by norm_num)⟩
  · simp [shortTieAppend]
  · intro c
    exact dom_last (shortTieAppend (v, p 0 b)) (p 0 b) (p 1 c) hbot
      (hz.marks 1 (by norm_num) c) (hz.next b c).le

end
end SKSharp.Short.Proofs
