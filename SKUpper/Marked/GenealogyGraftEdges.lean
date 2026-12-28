module
public import SKUpper.Marked.GenealogyGraftPaths

public section
noncomputable section
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem graftOldPath_injective {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : Function.Injective (graftOldPath v) := by
  intro p q he
  have hp : p <+: q := (graftOldPath_prefix_iff v p q).mp (he ▸ List.prefix_rfl)
  have hq : q <+: p := (graftOldPath_prefix_iff v q p).mp (he ▸ List.prefix_rfl)
  exact hp.eq_of_length_le hq.length_le

theorem graftFreshPath_injective {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : Function.Injective (graftFreshPath v) := by
  intro n m he
  have hl := congrArg List.length he
  rw [graftFreshPath_length, graftFreshPath_length] at hl
  omega

theorem graftSite_prefix_fresh {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (n : ℕ) :
    nativeVertexPath v <+: graftFreshPath v n := List.prefix_append _ _

theorem not_graftFreshPath_prefix_old {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (n : ℕ) (p : List FieldStep) :
    ¬ graftFreshPath v n <+: graftOldPath v p := by
  intro he
  have ha := (graftOldPath_site_prefix_iff v p).mp ((graftSite_prefix_fresh v n).trans he)
  obtain ⟨tail, rfl⟩ := ha
  rw [graftOldPath_at_append, graftFreshPath] at he
  simp at he

theorem graftOldPath_prefix_fresh {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {n : ℕ} {p : List FieldStep}
    (he : graftOldPath v p <+: graftFreshPath v n) : graftOldPath v p <+: nativeVertexPath v := by
  rcases List.prefix_or_prefix_of_prefix he (graftSite_prefix_fresh v n) with hp | hp
  · exact hp
  · have ha := (graftOldPath_site_prefix_iff v p).mp hp
    obtain ⟨tail, rfl⟩ := ha
    rw [graftOldPath_at_append, graftFreshPath] at he
    simp at he

theorem graftOldPath_ne_site {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) :
    graftOldPath v p ≠ nativeVertexPath v := by
  intro he
  have ha := (graftOldPath_site_prefix_iff v p).mp (he ▸ List.prefix_rfl)
  have hl := congrArg List.length he
  rw [graftOldPath_length, ite_eq_left ha] at hl
  have hp := ha.length_le
  omega

theorem graftFreshPath_ne_site {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (n : ℕ) :
    graftFreshPath v n ≠ nativeVertexPath v := by
  intro he
  have hl := congrArg List.length he
  rw [graftFreshPath_length] at hl
  omega

theorem graftOldPath_ne_fresh {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) (n : ℕ) :
    graftOldPath v p ≠ graftFreshPath v n := by
  intro he
  exact not_graftFreshPath_prefix_old v n p (he ▸ List.prefix_rfl)

private theorem exists_step_of_prefix_length {p q : List FieldStep}
    (hp : p <+: q) (hl : q.length = p.length + 1) : ∃ s, q = p ++ [s] := by
  obtain ⟨tail, rfl⟩ := hp
  have hn : tail.length = 1 := by simp only [List.length_append] at hl; omega
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hn
  exact ⟨s, rfl⟩

private theorem graftOldPath_adjacent {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {p q : List FieldStep} (s : FieldStep)
    (he : graftOldPath v q = graftOldPath v p ++ [s]) : ∃ u, q = p ++ [u] := by
  have hp : p <+: q := (graftOldPath_prefix_iff v p q).mp (he ▸ List.prefix_append _ _)
  have hl0 := hp.length_le
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    graftOldPath_length] at hl
  apply exists_step_of_prefix_length hp
  by_cases ha : nativeVertexPath v <+: p
  · have hb := ha.trans hp
    simp [ha, hb] at hl
    omega
  · by_cases hb : nativeVertexPath v <+: q
    · simp [ha, hb] at hl
      have heq := hp.eq_of_length_le (by omega)
      exact (ha (heq ▸ hb)).elim
    · simp [ha, hb] at hl
      omega

private theorem graftOldPath_adjacent_site {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {p : List FieldStep} (s : FieldStep)
    (he : nativeVertexPath v = graftOldPath v p ++ [s]) : nativeVertexPath v = p ++ [s] := by
  have hp : graftOldPath v p <+: nativeVertexPath v := he ▸ List.prefix_append _ _
  have hn : ¬ nativeVertexPath v <+: p := by
    intro ha
    have hl := (graftOldPath_site_prefix_iff v p).mpr ha
    exact graftOldPath_ne_site v p (hp.eq_of_length_le hl.length_le)
  rwa [graftOldPath_eq_of_not_prefix v hn] at he

private theorem graftSite_adjacent_old {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {p : List FieldStep} (s : FieldStep)
    (he : graftOldPath v p = nativeVertexPath v ++ [s]) : p = nativeVertexPath v := by
  have hp := (graftOldPath_site_prefix_iff v p).mp (he ▸ List.prefix_append _ _)
  have hl := congrArg List.length he
  simp only [graftOldPath_length, hp, ite_true, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add] at hl
  exact (hp.eq_of_length (by omega)).symm

inductive GraftEdgeOrigin {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p r : List FieldStep) (j k : ℕ) : Prop
  | old (a : List FieldStep) (s : FieldStep)
      (in_path : p = graftOldPath v a) (in_depth : fieldNodeDepth T a = some j)
      (out_path : r = graftOldPath v (a ++ [s]) ∨
        r = nativeVertexPath v ∧ a ++ [s] = nativeVertexPath v)
      (out_depth : fieldNodeDepth T (a ++ [s]) = some k)
  | forkLeft (in_path : p = nativeVertexPath v) (out_path : r = graftOldPath v (nativeVertexPath v))
      (in_depth : j = v.depth) (out_depth : k = v.depth)
  | forkRight (in_path : p = nativeVertexPath v) (out_path : r = graftFreshPath v 0)
      (in_depth : j = v.depth) (out_depth : k = v.depth)
  | fresh (n : ℕ) (bound : n+1 ≤ v.depth)
      (in_path : p = graftFreshPath v n) (out_path : r = graftFreshPath v (n+1))
      (in_depth : j = v.depth-n) (out_depth : k = v.depth-(n+1))

theorem graftEdgeOrigin {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {p : List FieldStep} {s : FieldStep}
    {j k : ℕ} (h : fieldNodeDepth (finiteCascadeVertexGraft v) p = some j)
    (h' : fieldNodeDepth (finiteCascadeVertexGraft v) (p ++ [s]) = some k) :
    GraftEdgeOrigin v p (p ++ [s]) j k := by
  cases graftPathOrigin v h with
  | old a ha hd =>
    cases graftPathOrigin v h' with
    | old b hb hk =>
      rw [ha] at hb
      obtain ⟨t, rfl⟩ := graftOldPath_adjacent v s hb.symm
      exact .old a t ha hd (Or.inl (ha ▸ hb)) hk
    | site hb hk =>
      have hstep := graftOldPath_adjacent_site v s (ha ▸ hb).symm
      exact .old a s ha hd (Or.inr ⟨hb, hstep.symm⟩) (by rw [← hstep, hk, nativeVertexPath_depth])
    | fresh n _ hb _ =>
      have hm : graftOldPath v a <+: graftFreshPath v n := by
        rw [← hb, ha]
        exact List.prefix_append _ _
      have hl := (graftOldPath_prefix_fresh v hm).length_le
      have hne := graftOldPath_ne_site v a
      have hp := graftOldPath_prefix_fresh v hm
      have hlt : (graftOldPath v a).length < (nativeVertexPath v).length :=
        lt_of_le_of_ne hl (fun he => hne (hp.eq_of_length he))
      have ht := congrArg List.length hb
      simp only [ha, List.length_append, graftFreshPath_length, List.length_cons,
        List.length_nil, Nat.zero_add] at ht
      omega
  | site ha hd =>
    cases graftPathOrigin v h' with
    | old b hb hk =>
      have he := graftSite_adjacent_old v s (ha ▸ hb).symm
      refine .forkLeft ha (hb.trans (congrArg (graftOldPath v) he)) hd ?_
      rw [he, nativeVertexPath_depth] at hk
      exact (Option.some.inj hk).symm
    | site hb _ =>
      have ht := congrArg List.length hb
      rw [ha] at ht
      simp at ht
    | fresh n _ hb hk =>
      have ht := congrArg List.length hb
      rw [ha, graftFreshPath_length] at ht
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at ht
      have hn : n = 0 := by omega
      subst n
      exact .forkRight ha hb hd (by simpa using hk)
  | fresh n hn ha hd =>
    cases graftPathOrigin v h' with
    | old b hb _ =>
      exact (not_graftFreshPath_prefix_old v n b (by rw [← hb, ha]; exact List.prefix_append _ _)).elim
    | site hb _ =>
      have ht := congrArg List.length hb
      simp only [ha, List.length_append, graftFreshPath_length, List.length_cons,
        List.length_nil, Nat.zero_add] at ht
      omega
    | fresh m hm hb hk =>
      have ht := congrArg List.length hb
      simp only [ha, List.length_append, graftFreshPath_length, List.length_cons,
        List.length_nil, Nat.zero_add] at ht
      have he : m = n+1 := by omega
      subst m
      exact .fresh n hm ha hb hd hk

end SKUpper
