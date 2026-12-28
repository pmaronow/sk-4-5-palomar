module
public import SKUpper.Statements.III.PruneJointObservedRecordV2

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper
open FourPapersCommon

private theorem terminalAddress_nonempty {d : ℕ} (T : FiniteTerminalGenealogy d) :
    Nonempty (SpinAddress T) := by
  induction T with
  | leaf => exact ⟨()⟩
  | advance _ ih => exact ih
  | fork _ _ ih _ =>
    obtain ⟨a⟩ := ih
    exact ⟨.inl a⟩

private theorem retainedTerminalMeet {k n : ℕ} {H : HistoryTree k} {J : HistoryTree n}
    (keep : KeepsHistory H J) (i j : Fin k) :
    addressMeet J.skeleton (J.skeleton.terminal (keep.spin i), 1)
      (J.skeleton.terminal (keep.spin j), 1) =
    addressMeet H.skeleton (H.skeleton.terminal i, 1) (H.skeleton.terminal j, 1) := by
  have legal (t : Fin k) : legalAddress H.skeleton (H.skeleton.terminal t, 1) :=
    Or.inl (H.skeleton.ends t).symm
  have point (t : Fin k) : keep.point (H.skeleton.terminal t, 1) =
      (J.skeleton.terminal (keep.spin t), 1) := by
    simpa only [H.skeleton.ends, keep.terminals, J.skeleton.ends] using
      keep.keep_vertex (H.skeleton.terminal t)
  simpa only [point] using keep.ancestry _ _ (legal i) (legal j)

theorem pruneJointObservedRecordV2_of_parts
    (hMeet : SameOriginalTerminalStatement)
    (hPrune : FixedScheduleObservedPruningV2Statement)
    (hSubdivide : ObservedRecordSubdivisionV2Statement) : PruneJointObservedRecordStatement := by
  intro m k l R hR H A path mark
  obtain ⟨address⟩ := terminalAddress_nonempty H.original.tree
  have hk : 0 < k := Nat.zero_lt_of_lt (H.original.labels.symm address).isLt
  obtain ⟨J, _, _, hMeetJ, hProject⟩ :=
    hPrune m k A.arity R hR A.after.original A.keep.spin A.keep.spin_injective hk
  have hOld := hMeet H.vertices k H.skeleton H.original ⟨H.contraction⟩
  have hAfter := hMeet A.after.vertices A.arity A.after.skeleton A.after.original
    ⟨A.after.contraction⟩
  have hSame (i j : Fin k) : meetLevel J.level (J.labels i) (J.labels j) =
      meetLevel H.original.level (H.original.labels i) (H.original.labels j) := by
    rw [hMeetJ i j, hAfter (A.keep.spin i) (A.keep.spin j),
      retainedTerminalMeet A.keep i j, hOld i j]
  exact (hProject l path mark).trans (hSubdivide m k l R hR J H.original hSame path mark)

end SKUpper
