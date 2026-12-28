module
public import SX.Short.Statements.TiesPair

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

private theorem seed_dom_one {D : SKUpper.Trial} {q u : SKUpper.Level}
    (hq : q ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
    (hu : u ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) (h : q ≤ u) :
    (![q], u) ∈ SKSharp.jointDomain D 1 (· ≤ ·) := by
  unfold SKSharp.jointDomain
  simp only [Set.mem_ofPred_eq]
  have hl : List.ofFn (![q]) = [q] := by simp
  rw [hl]
  refine ⟨?_, ?_⟩
  · simpa using h
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hq
    · exact hu

private theorem seed_dom_two {D : SKUpper.Trial} {q u : SKUpper.Level}
    (hq : q ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
    (hu : u ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) (h : q ≤ u) :
    (![q, u], u) ∈ SKSharp.jointDomain D 2 (· ≤ ·) := by
  unfold SKSharp.jointDomain
  simp only [Set.mem_ofPred_eq]
  have hl : List.ofFn (![q, u]) = [q, u] := by simp
  rw [hl]
  refine ⟨?_, ?_⟩
  · simp [h]
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (h' | h') | h' <;> rw [h'] <;> assumption

private theorem seed_clip_congr (D : SKUpper.Trial) (H : ℝ) (q : SKUpper.Level)
    (z z' : SKSharp.JointName 1 → Configuration D.N)
    (h1 : z (some 0, false) = z' (some 0, false))
    (h2 : z (some 0, true) = z' (some 0, true)) :
    SKSharp.shortTieClip D H q z = SKSharp.shortTieClip D H q z' := by
  simp only [SKSharp.shortTieClip, h1, h2]

private theorem seed_clip_ignores (D : SKUpper.Trial) (H : ℝ) (q : SKUpper.Level) :
    SKSharp.shortTieIgnores D (SKSharp.shortTieClip D H q) := by
  unfold SKSharp.shortTieIgnores SKSharp.Heat.Sites.IgnoresMovingPair
  intro z z' hz
  exact seed_clip_congr D H q z z' (hz (some 0, false) (by simp) (by simp))
    (hz (some 0, true) (by simp) (by simp))

private theorem seed_div_ignores {D : SKUpper.Trial} {j : ℕ} (G : SKSharp.JointTest j D.N)
    (c : ℝ) (h : SKSharp.shortTieIgnores D G) :
    SKSharp.shortTieIgnores D (fun w => G w / c) := by
  unfold SKSharp.shortTieIgnores SKSharp.Heat.Sites.IgnoresMovingPair at *
  intro z z' hz
  dsimp only
  rw [h z z' hz]

private theorem seed_mixed_ignores (D : SKUpper.Trial) (H W : ℝ) (q u : SKUpper.Level) :
    SKSharp.shortTieIgnores D (SKSharp.shortTieMixed D H W q u) := by
  unfold SKSharp.shortTieIgnores SKSharp.Heat.Sites.IgnoresMovingPair
  unfold SKSharp.shortTieMixed SKSharp.shortTieChild
  intro z z' hz
  have e1 : SKSharp.shortTieEarlier ((some 0 : Option (Fin 1)), false)
      = ((some 0 : Option (Fin 2)), false) := by
    simp [SKSharp.shortTieEarlier]
  have hc : SKSharp.shortTieClip D H q (z ∘ SKSharp.shortTieEarlier) =
      SKSharp.shortTieClip D H q (z' ∘ SKSharp.shortTieEarlier) := by
    apply seed_clip_congr
    · show z (SKSharp.shortTieEarlier ((some 0 : Option (Fin 1)), false)) =
        z' (SKSharp.shortTieEarlier ((some 0 : Option (Fin 1)), false))
      rw [e1]
      exact hz (some 0, false) (by simp) (by simp)
    · show z (SKSharp.shortTieEarlier ((some 0 : Option (Fin 1)), true)) =
        z' (SKSharp.shortTieEarlier ((some 0 : Option (Fin 1)), true))
      have e2 : SKSharp.shortTieEarlier ((some 0 : Option (Fin 1)), true)
          = ((some 0 : Option (Fin 2)), true) := by
        simp [SKSharp.shortTieEarlier]
      rw [e2]
      exact hz (some 0, true) (by simp) (by simp)
  have ho1 := hz (some (Fin.last 1), false) (by simp) (by simp)
  have ho2 := hz (some (Fin.last 1), true) (by simp) (by simp)
  rw [hc, ho1, ho2]

private theorem seed_mixed_start {D : SKUpper.Trial} {H W : ℝ} {q u t : SKUpper.Level}
    (hq : q ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
    (hu : u ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
    (hqu : q ≤ u) (hut : u ≤ t) :
    (![q], u) ∈ SKSharp.jointDomain D 1 (· ≤ ·) ∧
      SKSharp.ShortTieStart D ![q, u] (SKSharp.shortTieMixed D H W q u) u t := by
  refine ⟨seed_dom_one hq hu hqu, ?_⟩
  unfold SKSharp.ShortTieStart
  exact ⟨seed_dom_two hq hu hqu, rfl, seed_mixed_ignores D H W q u, hut⟩

public theorem ShortTieSeeds : SKSharp.ShortTieSeedsStatement := by
  unfold SKSharp.ShortTieSeedsStatement
  intro D H W q t hq ht hqt
  have hqt' : q ≤ t := le_of_lt hqt
  refine ⟨?_, seed_clip_ignores D H q, ?_⟩
  · unfold SKSharp.ShortTieStart
    exact ⟨seed_dom_one hq hq le_rfl, rfl,
      seed_div_ignores _ H (seed_clip_ignores D H q), hqt'⟩
  · intro u hu
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    have hmem : u ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D ∧ q ≤ u ∧ u ≤ t := by
      rcases hu with h | h
      · rw [h]
        exact ⟨hq, le_rfl, hqt'⟩
      · rw [h]
        exact ⟨ht, hqt', le_rfl⟩
    exact seed_mixed_start hq hmem.1 hmem.2.1 hmem.2.2

end SKSharp.Short.Proofs
