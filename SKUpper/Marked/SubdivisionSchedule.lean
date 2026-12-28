module
public import SKUpper.Marked.GenealogySourceLeaves

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon

def splitSchedule (level : ℕ → Level) (n : ℕ) (q : Level) (j : ℕ) : Level :=
  if j ≤ n then level j else if j = n+1 then q else level (j-1)

theorem splitSchedule_low (level : ℕ → Level) {n j : ℕ} (q : Level) (h : j ≤ n) :
    splitSchedule level n q j = level j := by simp only [splitSchedule,ite_eq_left h]

theorem splitSchedule_mid (level : ℕ → Level) (n : ℕ) (q : Level) :
    splitSchedule level n q (n+1) = q := by simp [splitSchedule]

theorem splitSchedule_high (level : ℕ → Level) {n j : ℕ} (q : Level) (h : n < j) :
    splitSchedule level n q (j+1) = level j := by
  simp only [splitSchedule,ite_eq_right (by omega : ¬j+1 ≤ n),ite_eq_right (by omega : j+1 ≠ n+1),
    Nat.add_sub_cancel]

theorem splitSchedule_antitone {level : ℕ → Level} (h : Antitone level) {n : ℕ} {q : Level}
    (lo : level (n+1) ≤ q) (hi : q ≤ level n) : Antitone (splitSchedule level n q) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [splitSchedule_low _ _ (by omega),splitSchedule_low _ _ hj.le]
    exact h (Nat.le_succ _)
  · rw [splitSchedule_mid,splitSchedule_low _ _ le_rfl]
    exact hi
  · rw [splitSchedule_high _ _ hj]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | h'
    · rw [splitSchedule_mid]
      exact lo
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [splitSchedule_high _ _ (by omega)]
      exact h (Nat.le_succ _)

theorem exists_cut {d : ℕ} (level : ℕ → Level) {q : Level} (zer : q ≤ level 0) (endpt : level d < q) :
    ∃ n : Fin d, level (n.val+1) < q ∧ q ≤ level n.val := by
  classical
  have existsHit : ∃ m, level m < q := ⟨d,endpt⟩
  let hit : ℕ := Nat.find existsHit
  have hl : level hit < q := Nat.find_spec existsHit
  have hpos : hit ≠ 0 := fun e => (not_lt_of_ge zer) (e ▸ hl)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hmin : hit ≤ d := Nat.find_min' existsHit endpt
  refine ⟨⟨n,by omega⟩,hn ▸ hl,?_⟩
  apply le_of_not_gt
  exact Nat.find_min existsHit (show n < hit by omega)

def splitTree {d : ℕ} (T : FiniteTerminalGenealogy d) : Fin d → FiniteTerminalGenealogy (d+1) :=
  match T with
  | .leaf => fun n => n.elim0
  | .fork U V => fun n => .fork (splitTree U n) (splitTree V n)
  | @FiniteTerminalGenealogy.advance d U => fun n =>
    if h : n.val < d then .advance (splitTree U ⟨n.val,h⟩) else .advance (.advance U)
termination_by structural T

def spinEquiv {d : ℕ} (T : FiniteTerminalGenealogy d) : (n : Fin d) →
    SpinAddress T ≃ SpinAddress (splitTree T n) :=
  match T with
  | .leaf => fun n => n.elim0
  | .fork U V => fun n => Equiv.sumCongr (spinEquiv U n) (spinEquiv V n)
  | @FiniteTerminalGenealogy.advance d U => fun n => by
    unfold splitTree
    split
    next h => exact spinEquiv U ⟨n.val,h⟩
    next _ => exact Equiv.refl _
termination_by structural T

def original {k : ℕ} (G : OriginalTree k) (n : Fin G.depth) (q : Level)
    (lo : G.level (n.val+1) ≤ q) (hi : q ≤ G.level n.val) : OriginalTree k where
  depth := G.depth + 1
  tree := splitTree G.tree n
  level := splitSchedule G.level n.val q
  schedule := ⟨splitSchedule_antitone G.schedule.1 lo hi,
    (splitSchedule_low _ _ (Nat.zero_le _)).trans G.schedule.2.1,
    (splitSchedule_high _ _ n.isLt).trans G.schedule.2.2⟩
  labels := G.labels.trans (spinEquiv G.tree n)

end SKUpper.Subdivision
