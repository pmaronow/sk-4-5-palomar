module
public import SKUpper.Route.TaggedTiedFourOccupiedChildren
public import SKUpper.Assemblies.VI.ReservedScalarPaidForkBlockV1

@[expose] public section
noncomputable section
open scoped Classical

namespace SKUpper.Route

open ScalarOccupiedForkTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem occupied_terminalBlocks_pos (T : ScalarOccupiedForkTree)
    (hT : T.FullyOccupied) (h : 0 < T.occurrences) : 0 < T.terminalBlocks := by
  induction T with
  | terminal n =>
    have hn : n ≠ 0 := Nat.ne_of_gt h
    simp [terminalBlocks,hn]
  | fork _ L R hL hR =>
    change 0 < L.terminalBlocks + R.terminalBlocks
    exact Nat.lt_of_lt_of_le (hL hT.2.2.1 hT.1) (Nat.le_add_right _ _)

private theorem occupied_fork_terminalBlocks_ge_two {d : ℕ} {L R : ScalarOccupiedForkTree}
    (h : (ScalarOccupiedForkTree.fork d L R).FullyOccupied) :
    2 ≤ (ScalarOccupiedForkTree.fork d L R).terminalBlocks := by
  have hl := occupied_terminalBlocks_pos L h.2.2.1 h.1
  have hr := occupied_terminalBlocks_pos R h.2.2.2 h.2.1
  change 2 ≤ L.terminalBlocks + R.terminalBlocks
  omega

private theorem occupied_terminal_of_blocks_le_one (T : ScalarOccupiedForkTree)
    (hT : T.FullyOccupied) (h : T.terminalBlocks ≤ 1) :
    ∃ n, T = .terminal n := by
  cases T with
  | terminal n => exact ⟨n,rfl⟩
  | fork d L R =>
    have he := occupied_fork_terminalBlocks_ge_two hT
    omega

private theorem occupied_bothTerminal_of_blocks_le_two {d : ℕ} {L R : ScalarOccupiedForkTree}
    (hT : (ScalarOccupiedForkTree.fork d L R).FullyOccupied)
    (h : (ScalarOccupiedForkTree.fork d L R).terminalBlocks ≤ 2) :
    ∃ m n, L = .terminal m ∧ R = .terminal n := by
  have hl := occupied_terminalBlocks_pos L hT.2.2.1 hT.1
  have hr := occupied_terminalBlocks_pos R hT.2.2.2 hT.2.1
  change L.terminalBlocks + R.terminalBlocks ≤ 2 at h
  obtain ⟨m,hm⟩ := occupied_terminal_of_blocks_le_one L hT.2.2.1 (by omega)
  obtain ⟨n,hn⟩ := occupied_terminal_of_blocks_le_one R hT.2.2.2 (by omega)
  exact ⟨m,n,hm,hn⟩

private theorem tiedFour_childContacts_of_terminalBlocks (T : ScalarOccupiedForkTree)
    (hT : T.FullyOccupied) (h : T.terminalBlocks ≤ 3) :
    ∃ C : TiedFourChildContacts, T = C.nativeTree := by
  cases T with
  | terminal n => exact ⟨.terminal n,rfl⟩
  | fork d L R =>
    have lFull : L.FullyOccupied := hT.2.2.1
    have rFull : R.FullyOccupied := hT.2.2.2
    have lPos := occupied_terminalBlocks_pos L lFull hT.1
    have rPos := occupied_terminalBlocks_pos R rFull hT.2.1
    change L.terminalBlocks + R.terminalBlocks ≤ 3 at h
    cases L with
    | terminal m =>
      cases R with
      | terminal n => exact ⟨.pair d m n,rfl⟩
      | fork e U V =>
        obtain ⟨l,r,hl,hr⟩ := occupied_bothTerminal_of_blocks_le_two rFull (by omega)
        subst U V
        exact ⟨.triple d e m l r,rfl⟩
    | fork e U V =>
      cases R with
      | terminal n =>
        obtain ⟨l,r,hl,hr⟩ := occupied_bothTerminal_of_blocks_le_two lFull (by omega)
        subst U V
        exact ⟨.tripleLeft d e l r n,rfl⟩
      | fork f W Z =>
        have h₁ := occupied_fork_terminalBlocks_ge_two lFull
        have h₂ := occupied_fork_terminalBlocks_ge_two rFull
        omega

private theorem occupied_factor_fullyOccupied (T : ScalarOccupiedForkTree)
    (hT : T.FullyOccupied) (paid : ℕ → Bool) (U : ScalarOccupiedForkTree)
    (hU : U ∈ T.simultaneousFactors paid) : U.FullyOccupied := by
  induction T with
  | terminal n =>
    cases n with
    | zero => exact (List.not_mem_nil hU).elim
    | succ n =>
      obtain rfl : U = .terminal (n+1) := List.mem_singleton.mp hU
      trivial
  | fork d L R hL hR =>
    by_cases hp : paid d = true
    · simp only [simultaneousFactors,hp,ite_true,List.mem_append] at hU
      exact hU.elim (hL hT.2.2.1) (hR hT.2.2.2)
    · simp only [simultaneousFactors,hp,Bool.false_eq_true,ite_false,List.mem_singleton] at hU
      exact hU ▸ hT

theorem tiedFour_occupiedFrontier_shapes_of_blocks_le_three (T : ScalarOccupiedForkTree)
    (hT : T.FullyOccupied) (paid : ℕ → Bool)
    (h : ∀ U ∈ T.simultaneousFactors paid, U.terminalBlocks ≤ 3) :
    ∃ children : List TiedFourChildContacts,
      T.simultaneousFactors paid = children.map TiedFourChildContacts.nativeTree := by
  have listPorts (L : List ScalarOccupiedForkTree)
      (hL : ∀ U ∈ L, ∃ C : TiedFourChildContacts, U = C.nativeTree) :
      ∃ children : List TiedFourChildContacts, L = children.map TiedFourChildContacts.nativeTree := by
    induction L with
    | nil => exact ⟨[],rfl⟩
    | cons U V ih =>
      obtain ⟨C,hC⟩ := hL U (List.mem_cons_self)
      obtain ⟨W,hW⟩ := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
      exact ⟨C :: W, congrArg₂ List.cons hC hW⟩
  exact listPorts _ fun U hU => tiedFour_childContacts_of_terminalBlocks U
    (occupied_factor_fullyOccupied T hT paid U hU) (h U hU)

end SKUpper.Route
