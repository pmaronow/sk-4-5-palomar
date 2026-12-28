module
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.CrossedReuseRanks

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory Set
open scoped Classical

namespace SKUpper

private def prescribedMarkLevels {k : ℕ} (H : HistoryTree k) (p q : Level) : Prop :=
  ∀ m ∈ H.marks, m.rank = none →
    (m.name = 0 → H.skeleton.level m.vertex = q) ∧
    (m.name ≠ 0 → H.skeleton.level m.vertex = p)

private theorem basePrescribedMarkLevels {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) : prescribedMarkLevels A.val.base p q := by
  let H := A.val.base
  obtain ⟨hsch, hG⟩ := A.property.1
  obtain ⟨m₀, hm₀, name₀, _, point₀⟩ := A.property.2.1
  obtain ⟨m₁, hm₁, name₁, _, point₁⟩ := A.property.2.2.1
  have depth₀ : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [hG]; rfl
  have depth₁ : fieldNodeDepth H.original.tree [.advance, .left, .advance] = some 1 := by
    rw [hG]
    rfl
  have level₀ := (H.contraction.location _ _ depth₀).2
  have level₁ := (H.contraction.location _ _ depth₁).2
  change H.contraction.point [.advance] = _ at point₀
  change H.contraction.point [.advance, .left, .advance] = _ at point₁
  rw [point₀, hG] at level₀
  rw [point₁, hG] at level₁
  intro m hm _
  constructor
  · intro h
    rw [H.marksNamed m hm m₀ hm₀ (h.trans name₀.symm)]
    exact level₀
  · intro h
    have hb := H.marksBelow m hm
    change m.name < A.val.base.nextMark at hb
    rw [A.property.2.2.2] at hb
    have hn : m.name = 1 := by omega
    rw [H.marksNamed m hm m₁ hm₁ (hn.trans name₁.symm)]
    exact level₁

private theorem prescribedMarkLevels_of_append {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) {p q : Level} (hH : prescribedMarkLevels H p q)
    {extra : List (HistoryMark B.after.vertices)} (hB : AppendMarks B extra)
    (hExtra : ∀ m ∈ extra, m.rank ≠ none) : prescribedMarkLevels B.after p q := by
  intro m hm hr
  rw [hB.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    have hlevel := B.keep.same_time (n.vertex, H.skeleton.level n.vertex) (Or.inl rfl)
    rw [B.keep.keep_vertex] at hlevel
    change B.after.skeleton.level (B.keep.vertex n.vertex) = H.skeleton.level n.vertex at hlevel
    simpa only [hlevel] using hH n hn hr
  · exact (hExtra m hm hr).elim

private theorem newChoiceMark_ranked {v w : ℕ} (n : ℕ) (i : Fin (w + 1))
    (b : AddressChoice v) : ∀ m ∈ newChoiceMark n i b, m.rank ≠ none := by
  cases b with
  | inl a => simp [newChoiceMark]
  | inr a =>
      rcases a with ⟨j, r⟩
      rintro m hm
      simp only [newChoiceMark, List.mem_singleton] at hm
      subst m
      simp

private theorem prescribedMarkLevels_of_move {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    {p q : Level} (hH : prescribedMarkLevels H p q)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u) :
    prescribedMarkLevels (u.apply A).after p q := by
  cases u with
  | oldPair i j hij =>
      exact prescribedMarkLevels_of_append _ hH (hA.1 i j hij).2.2.2
        (fun _ hm => (List.not_mem_nil hm).elim)
  | oldFresh i b =>
      obtain ⟨v, _, _, _, _, hm⟩ := hA.2.1 i b hu
      exact prescribedMarkLevels_of_append _ hH hm (newChoiceMark_ranked _ _ b)
  | separate b c =>
      obtain ⟨v, w, _, _, _, _, _, _, hm⟩ := hA.2.2.1 b c hu.1 hu.2
      apply prescribedMarkLevels_of_append _ hH hm
      intro m h
      rw [List.mem_append] at h
      exact h.elim (newChoiceMark_ranked _ _ b m) (newChoiceMark_ranked _ _ c m)
  | same b =>
      obtain ⟨v, _, _, _, _, _, hm⟩ := hA.2.2.2.1 b hu
      exact prescribedMarkLevels_of_append _ hH hm (newChoiceMark_ranked _ _ b)
  | branch b r =>
      obtain ⟨v, w, _, _, _, _, _, _, _, _, _, hm⟩ :=
        hA.2.2.2.2.1 b r hu.1 hu.2.1 hu.2.2
      apply prescribedMarkLevels_of_append _ hH hm
      intro m h
      rw [List.mem_append] at h
      rcases h with h | h
      · exact newChoiceMark_ranked _ _ b m h
      · simp only [List.mem_singleton] at h
        subst m
        simp

private theorem originalMeetOfOrigin {k : ℕ} {H : HistoryTree k} {p q : Level}
    (hH : prescribedMarkLevels H p q) (ab : Fin k × Fin k) :
    (H.testedOrigin ab = .earlier → pairMeet H.original ab = q) ∧
    (H.testedOrigin ab = .later → pairMeet H.original ab = p) := by
  let i := H.testedVertex ab
  have loc : H.skeleton.level i = pairMeet H.original ab := testedVertex_level H ab
  have hOrigin : H.testedOrigin ab = (match H.marks.find? (fun m => decide (m.vertex = i)) with
    | none => TestedOrigin.unmarked
    | some m => match m.rank with
      | some w => .drawn m.name w
      | none => if m.name = 0 then .earlier else .later) := rfl
  rw [hOrigin]
  cases hm : H.marks.find? (fun m => decide (m.vertex = i)) with
  | none => simp
  | some m =>
      have hi : m.vertex = i :=
        of_decide_eq_true (List.find?_some (p := fun m : HistoryMark H.vertices => decide (m.vertex = i)) hm)
      cases hr : m.rank with
      | some w => simp [hr]
      | none =>
          obtain ⟨hq, hp⟩ := hH m (List.mem_of_find?_eq_some hm) hr
          by_cases hn : m.name = 0
          · simp [hr, hn, ← loc, ← hi, hq hn]
          · simp [hr, hn, ← loc, ← hi, hp hn]

theorem protectedAppend_originalMeetLevelsV6 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v) :
    let X := A.val.summand u v
    ∀ ab : Fin X.arity × Fin X.arity,
      (X.history.testedOrigin ab = .earlier → pairMeet X.history.original ab = q) ∧
      (X.history.testedOrigin ab = .later → pairMeet X.history.original ab = p) := by
  have first := prescribedMarkLevels_of_move A.val.firstGeometry (basePrescribedMarkLevels A) u hu
  have second := prescribedMarkLevels_of_move (A.val.secondGeometry u) first v hv
  exact originalMeetOfOrigin second

theorem protectedAppend_protectedMeetV6 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u) :
    let X := A.val.summand u v
    pairMeet X.history.original (X.original 2, X.original 3) = q := by
  dsimp only [ConnectedAppends.summand, Function.comp_apply]
  rw [pairMeet_keep, pairMeet_keep]
  obtain ⟨_, hG⟩ := A.property.1
  rw [hG]
  rfl

theorem ConnectedAppends.pair_neV6 {D : Trial} (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) (slot : Fin 3) :
    ((A.summand u v).pair 2 3 slot).1 ≠ ((A.summand u v).pair 2 3 slot).2 := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  fin_cases slot
  · exact fun h => (by decide : (2 : Fin 4) ≠ 3) (U.keep.spin_injective (V.keep.spin_injective h))
  · exact fun h => U.distinct (V.keep.spin_injective h)
  · exact V.distinct

end SKUpper
