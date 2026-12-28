module
public import SKUpper.MarkedAdapters.FiniteProfileTreeMeshV3

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked

namespace SKUpper.Route.MarkedHeat

theorem retainedProfile_supportingClockTree {k : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (G : OriginalTree k) (j : ℕ) :
    ∃ W : OriginalTree k, W.level 1 = 1 ∧
      (∀ i l, meetLevel W.level (W.labels i) (W.labels l) =
        meetLevel (M.tree G j).level ((M.tree G j).labels i) ((M.tree G j).labels l)) ∧
      (∀ i < W.depth, Disjoint (range (M.round j)) (Ioo (W.level (i+1)) (W.level i))) := by
  obtain ⟨U,hMeet,hsupport⟩ := retainedProfile_supportingTreeV3 M G j
  let e := fun (n : ℕ) => if n = 0 then 0 else n+1
  let q := fun (n : ℕ) => U.level (n-1)
  have hstep (i : ℕ) (_ : i < U.depth) : e i ≤ e (i+1) := by
    dsimp [e]
    split <;> omega
  obtain ⟨T,heLabels,hLabels⟩ := finiteGenealogy_reindexV3 U.tree e (by simp [e]) hstep
  have hqE (i : ℕ) : q (e i) = U.level i := by
    cases i <;> simp [e,q]
  have hqa : Antitone q := fun _ _ h => U.schedule.1 (Nat.sub_le_sub_right h 1)
  let W : OriginalTree k := ⟨e U.depth,T,q,⟨hqa,U.schedule.2.1,(hqE _).trans U.schedule.2.2⟩,
    U.labels.trans heLabels⟩
  refine ⟨W,U.schedule.2.1,fun i l => ?_,fun i hi => ?_⟩
  · change q (observationCommonLevel T (heLabels (U.labels i)) (heLabels (U.labels l))) = _
    rw [hLabels,hqE]
    exact hMeet i l
  · change Disjoint (range (M.round j)) (Ioo (q (i+1)) (q i))
    cases i with
    | zero => simp [q]
    | succ i =>
      change Disjoint (range (M.round j)) (Ioo (U.level (i+1)) (U.level i))
      exact hsupport i (by change i+1 < e U.depth at hi; dsimp [e] at hi; split at hi <;> omega)

end SKUpper.Route.MarkedHeat
