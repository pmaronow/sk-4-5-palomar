module
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Marked.ClusterInternalPaths

@[expose] public section
noncomputable section

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy

theorem fieldNodeDepth_commonFieldPathV3 {j : ℕ} (T : FiniteTerminalGenealogy j)
    (a b : SpinAddress T) :
    fieldNodeDepth T (commonFieldPath T a b) = some (observationCommonLevel T a b) := by
  induction T with
  | leaf => rfl
  | @advance d T ih => simpa only [commonFieldPath, fieldNodeDepth, observationCommonLevel, Sum.elim_inl, Sum.elim_inr] using ih a b
  | fork T U ihT ihU =>
    cases a with
    | inl a =>
      cases b with
      | inl b => simpa only [commonFieldPath, fieldNodeDepth, observationCommonLevel, Sum.elim_inl, Sum.elim_inr] using ihT a b
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b => rfl
      | inr b => simpa only [commonFieldPath, fieldNodeDepth, observationCommonLevel, Sum.elim_inl, Sum.elim_inr] using ihU a b

theorem meetLevel_commV3 {j : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (a b : SpinAddress T) : meetLevel q a b = meetLevel q b a := by
  induction T with
  | leaf => rfl
  | advance U ih => exact ih a b
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact ihU a b
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b => rfl
      | inr b => exact ihV a b

theorem meetLevel_le_of_native_departureV3 {k : ℕ} (G : OriginalTree k)
    (fresh : Fin k × Fin k) (retained i : Fin k) {d : ℕ}
    (hd : fieldNodeDepth G.tree (commonFieldPath G.tree (G.labels fresh.1) (G.labels fresh.2)) = some d)
    (h : (∃ step rest, commonFieldPath G.tree (G.labels fresh.1) (G.labels fresh.2) =
        commonFieldPath G.tree (G.labels retained) (G.labels i) ++ (step :: rest)) ∨
      ∃ tail e, commonFieldPath G.tree (G.labels retained) (G.labels i) =
        commonFieldPath G.tree (G.labels fresh.1) (G.labels fresh.2) ++ tail ∧
        fieldNodeDepth G.tree (commonFieldPath G.tree (G.labels retained) (G.labels i)) = some e ∧
        G.level e = G.level d) :
    meetLevel G.level (G.labels i) (G.labels retained) ≤ pairMeet G fresh := by
  let fork := commonFieldPath G.tree (G.labels fresh.1) (G.labels fresh.2)
  let depart := commonFieldPath G.tree (G.labels retained) (G.labels i)
  let e := observationCommonLevel G.tree (G.labels retained) (G.labels i)
  have hDepart : fieldNodeDepth G.tree depart = some e := fieldNodeDepth_commonFieldPathV3 _ _ _
  have hFork : G.level d = pairMeet G fresh := by
    rw [fieldNodeDepth_commonFieldPathV3] at hd
    exact congrArg G.level (Option.some.inj hd.symm)
  rw [meetLevel_commV3 _ G.tree, ← hFork]
  change G.level e ≤ G.level d
  rcases h with ⟨step,rest,he⟩ | ⟨tail,e',_,he,hLevel⟩
  · have hPath : fieldNodeDepth G.tree (depart ++ step :: rest) = some d := by
      change fieldNodeDepth G.tree fork = some d at hd
      rwa [show fork = depart ++ step :: rest from he] at hd
    obtain ⟨e',he',hle⟩ := fieldNodeDepth_prefix G.tree depart (step :: rest) hPath
    have ee : e' = e := Option.some.inj (he'.symm.trans hDepart)
    exact G.schedule.1 (ee ▸ hle)
  · have ee : e' = e := Option.some.inj (he.symm.trans hDepart)
    exact (ee ▸ hLevel).le

end SKUpper.Marked
