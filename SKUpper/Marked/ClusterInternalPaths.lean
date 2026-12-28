module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section

namespace SKUpper.Marked
open FourPapersCommon

theorem fieldNodeDepth_le {j d : ℕ} (T : FiniteTerminalGenealogy j)
    (p : List FieldStep) (hp : fieldNodeDepth T p = some d) : d ≤ j := by
  induction T generalizing p with
  | leaf =>
    cases p
    · simpa [fieldNodeDepth] using hp.symm
    · simp [fieldNodeDepth] at hp
  | @advance n T ih =>
    cases p with
    | nil =>
      have h : n+1 = d := Option.some.inj hp
      omega
    | cons s rest =>
      cases s
      · exact (ih rest hp).trans (Nat.le_succ n)
      · simp [fieldNodeDepth] at hp
      · simp [fieldNodeDepth] at hp
  | @fork n T U ihT ihU =>
    cases p with
    | nil =>
      have h : n = d := Option.some.inj hp
      omega
    | cons s rest =>
      cases s
      · simp [fieldNodeDepth] at hp
      · exact ihT rest hp
      · exact ihU rest hp

theorem fieldNodeDepth_prefix {j d : ℕ} (T : FiniteTerminalGenealogy j)
    (p b : List FieldStep) (hp : fieldNodeDepth T (p++b) = some d) :
    ∃ e, fieldNodeDepth T p = some e ∧ d ≤ e := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨0,rfl,fieldNodeDepth_le _ _ hp⟩
    | cons s rest => simp [fieldNodeDepth] at hp
  | @advance n T ih =>
    cases p with
    | nil => exact ⟨n+1,rfl,fieldNodeDepth_le _ _ hp⟩
    | cons s rest =>
      cases s
      · exact ih rest hp
      · simp [fieldNodeDepth] at hp
      · simp [fieldNodeDepth] at hp
  | @fork n T U ihT ihU =>
    cases p with
    | nil => exact ⟨n,rfl,fieldNodeDepth_le _ _ hp⟩
    | cons s rest =>
      cases s
      · simp [fieldNodeDepth] at hp
      · exact ihT rest hp
      · exact ihU rest hp

theorem prefix_sameLevel_samePoint {v k : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p b : List FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j) (hd : fieldNodeDepth G.tree (p++b) = some d)
    (hlevel : G.level j = G.level d) :
    C.point (p++b) = C.point p := by
  induction b using List.reverseRecOn generalizing d with
  | nil => simp
  | append_singleton bs s ih =>
    rw [← List.append_assoc] at hd ⊢
    obtain ⟨e, he, hde⟩ := fieldNodeDepth_prefix G.tree (p++bs) [s] hd
    obtain ⟨j', hj', hej'⟩ := fieldNodeDepth_prefix G.tree p bs he
    have hej : e ≤ j := by
      have h := Option.some.inj (hj'.symm.trans hp)
      simpa only [h] using hej'
    have hje : G.level j = G.level e := by
      refine le_antisymm (G.schedule.1 hej) ?_
      exact (G.schedule.1 hde).trans_eq hlevel.symm
    have hed : G.level e = G.level d := hje.symm.trans hlevel
    have h := C.edge (p++bs) s e d he hd
    rw [ite_eq_left hed] at h
    exact h.trans (ih he hje)

theorem between_samePoint {v k : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p b c : List FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j)
    (hd : fieldNodeDepth G.tree ((p++b)++c) = some d)
    (heq : C.point ((p++b)++c) = C.point p) :
    ∃ e, fieldNodeDepth G.tree (p++b) = some e ∧ C.point (p++b) = C.point p := by
  obtain ⟨e, he, hde⟩ := fieldNodeDepth_prefix G.tree (p++b) c hd
  obtain ⟨j', hj', hej'⟩ := fieldNodeDepth_prefix G.tree p b he
  have hej : e ≤ j := by
    have h := Option.some.inj (hj'.symm.trans hp)
    simpa only [h] using hej'
  have hlevel : G.level j = G.level d :=
    (C.location p j hp).2.symm.trans
      ((congrArg Prod.snd heq).symm.trans (C.location _ d hd).2)
  have hje : G.level j = G.level e := le_antisymm (G.schedule.1 hej)
    ((G.schedule.1 hde).trans_eq hlevel.symm)
  exact ⟨e,he,prefix_sameLevel_samePoint C p b hp he hje⟩

end SKUpper.Marked
