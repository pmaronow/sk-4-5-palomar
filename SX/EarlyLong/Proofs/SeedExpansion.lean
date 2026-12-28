module
public import SX.EarlyLong.Statements.Seed

namespace SKSharp.EarlyLong.Proofs

open SKSharp SKSharp.EL SKUpper

private theorem seed_time_mem (s : Site) (q : Level) (hq : prescribedOriginal s.D q) :
    emptyTimes q ∈ jointDomain s.D 0 (· < ·) := by
  obtain ⟨⟨a, b⟩, c⟩ := hq
  have h0 : (0 : Level) < q := a
  have h1 : q < (1 : Level) := b
  rw [jointDomain, Set.mem_ofPred_eq]
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [emptyTimes]
  · intro p hp
    simp [emptyTimes] at hp
    subst hp
    exact Set.mem_inter ⟨h0, h1⟩ c

public theorem SeedExpansion : SKSharp.EL.SeedExpansionStatement := by
  intro expand s q hq hC
  obtain ⟨hY, hX⟩ := hC
  have H := expand s.D s.m s.hm s.size s.time (WeakClock.of_upper s.clock) s.transport
    0 3 pool (le_refl 3) (by simp [pool]) (emptyTimes q)
    (seed_time_mem s q hq) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨-, -, -, -, hR0, hR1, hR2, hXE, -⟩ := H
  have e : (emptyTimes q).2 = q := rfl
  rw [e] at hR0 hR2
  rw [hY, mul_one] at hR0
  rw [hY, mul_one, hX, sub_self, mul_zero] at hR2
  have h0 : s.term 0 q = imageGamma s.D (varianceMap s.D q) := hR0
  have h1 : s.term 1 q = 0 := hR1 (fun _ => rfl)
  have h2 : s.term 2 q = 0 := hR2
  have h7 : s.term 7 q = 0 := by
    unfold Site.term
    simp [jointTerms, SKSharp.Heat.Sites.combHigherResponse]
  have hsum : expectedSelfOverlap s.D q = (∑ i : Fin 8, s.term i q) + s.rest q := by
    rw [← hX]
    exact hXE
  simp only [Fin.sum_univ_eight] at hsum
  linarith [h0, h1, h2, h7, hsum]

end SKSharp.EarlyLong.Proofs
