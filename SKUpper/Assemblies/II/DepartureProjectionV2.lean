module
public import SKUpper.Statements.II.DepartureProjectionV2

@[expose] public section
open MeasureTheory Set ProbabilityTheory

namespace SKUpper

theorem chronologicalBlock_end_le {n j b : ℕ} (hb : chronologicalBlock n j = some b) :
    b * 2 ^ (j + 1) + 2 ^ j ≤ n := by
  unfold chronologicalBlock at hb
  split at hb
  · rename_i hbit
    have hb' : n / 2 ^ (j + 1) = b := Option.some.inj hb
    have hd : n / 2 ^ j / 2 = b := by simpa [pow_succ, Nat.div_div_eq_div_mul] using hb'
    have hq : b * 2 + 1 = n / 2 ^ j := by omega
    calc
      b * 2 ^ (j + 1) + 2 ^ j = (b * 2 + 1) * 2 ^ j := by rw [pow_succ]; ring
      _ = n / 2 ^ j * 2 ^ j := by rw [hq]
      _ ≤ n := Nat.div_mul_le_self _ _
  · contradiction

theorem departureGridChronologyV2 : DepartureGridChronologyV2Statement := by
  intro I Ω _ _ P F Z G d hd
  dsimp only
  have hsel := G.selectMeasurable.comp hd
  refine ⟨?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · intro i x
    have hi : (G.select (d i)).val ≤ G.last := Nat.le_of_lt_succ (G.select (d i)).isLt
    have htime : G.representative (G.select (d i)).val = G.time (G.select (d i)) := by
      unfold DepartureGrid.representative
      congr 1
      exact Fin.ext (min_eq_left hi)
    exact (chronologyExpansionV2 (fun n => P[Z | F (G.representative n)] x)
      G.last (G.select (d i)).val hi).trans (congrArg (fun q : Level => P[Z | F q] x) htime)
  · intro b
    exact hsel (MeasurableSet.of_discrete
      (s := {v : Fin (G.last + 1) | chronologicalBlock (v.val + 1) j = some b}))
  · intro b c hbc
    rw [Set.disjoint_left]
    intro i hb hc
    exact hbc (Option.some.inj (hb.symm.trans hc))
  · intro i b hb
    exact (chronologicalBlock_end_le hb).trans (G.select (d i)).isLt

theorem departureProjectionV2_of_deps
    (joint : DepartureProjectionJointTerminalVersionStatement)
    (squares : DepartureProjectionDepartureSquareSumV2Statement) :
    DepartureProjectionV2Statement :=
  ⟨joint, departureGridChronologyV2, squares⟩

end SKUpper
