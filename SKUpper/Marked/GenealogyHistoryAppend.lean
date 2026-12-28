module
public import SKUpper.Marked.GenealogyContraction
public import SKUpper.Marked.GenealogyObservations

public section
noncomputable section
open MeasureTheory
namespace SKUpper
namespace StructuralGraft

variable {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1))

private abbrev A := H.skeleton.attachTerminal i

private def freshKey : ℕ := Finset.univ.sup H.vertexKey + 1

private theorem oldKey_lt_fresh (j : Fin (H.vertices+1)) : H.vertexKey j < freshKey H := by
  have hh : H.vertexKey j ≤ Finset.univ.sup H.vertexKey := Finset.le_sup (Finset.mem_univ j)
  exact Nat.lt_succ_of_le hh

private def key (u : Fin ((A H i).vertices+1)) : ℕ := by
  classical
  exact if h : ∃ j, (A H i).keep j = u then H.vertexKey h.choose else freshKey H

private theorem key_keep (j : Fin (H.vertices+1)) : key H i ((A H i).keep j) = H.vertexKey j := by
  classical
  have h : ∃ b, (A H i).keep b = (A H i).keep j := ⟨j,rfl⟩
  have he : h.choose = j := (A H i).keep.injective h.choose_spec
  simp [key]

private theorem key_injective : Function.Injective (key H i) := by
  classical
  intro u w he
  by_cases hu : ∃ j, (A H i).keep j = u <;> by_cases hw : ∃ j, (A H i).keep j = w
  · obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hw
    rw [key_keep, key_keep] at he
    exact congrArg (A H i).keep (H.vertexKeyInjective he)
  · obtain ⟨a,rfl⟩ := hu
    rw [key_keep] at he
    simp only [key, hw, dite_false] at he
    exact ((oldKey_lt_fresh H a).ne he).elim
  · obtain ⟨b,rfl⟩ := hw
    rw [key_keep] at he
    simp only [key, hu, dite_false] at he
    exact ((oldKey_lt_fresh H b).ne he.symm).elim
  · exact ((A H i).allVertices u).resolve_left hu |>.trans (((A H i).allVertices w).resolve_left hw).symm

private def carryMark (M : HistoryMark H.vertices) : HistoryMark (A H i).vertices :=
  ⟨M.name,M.rank,(A H i).keep M.vertex⟩

private theorem carryMark_injective : Function.Injective (carryMark H i) := by
  intro M N h
  cases M
  cases N
  simp only [carryMark, HistoryMark.mk.injEq] at h ⊢
  exact ⟨h.1,h.2.1,(A H i).keep.injective h.2.2⟩

def history : HistoryTree (k+1) where
  original := H.appendOriginalAt i
  vertices := (A H i).vertices
  skeleton := (A H i).after
  contraction := contraction H i
  vertexKey := key H i
  vertexKeyInjective := key_injective H i
  nextMark := H.nextMark + 2
  marks := H.marks.map (carryMark H i)
  marksNodup := H.marksNodup.map (carryMark_injective H i)
  marksBelow := by
    intro M h
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp h
    exact (H.marksBelow N hN).trans_le (Nat.le_add_right _ _)
  marksNamed := by
    intro M hM N hN he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hM
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hN
    exact congrArg (carryMark H i) (H.marksNamed a ha b hb he)

def keep : KeepsHistory H (history H i) where
  spin := Fin.castSucc
  spin_injective := fun _ _ h => Fin.castSucc_inj.mp h
  vertex := (A H i).keep
  vertex_key := key_keep H i
  point := H.skeleton.attachTerminalOldPoint i
  point_injective := fun _ _ _ _ h => H.skeleton.attachTerminalOldPoint_injective i h
  keep_vertex := fun j => Prod.ext rfl ((A H i).keepLevel j).symm
  same_time := fun _ _ => rfl
  legality := fun a => ((A H i).keepAddress a).mpr
  ancestry := fun a b _ _ => (A H i).keepMeet a b
  terminals := fun j => ((A H i).keepOld j).symm

def oldFresh (a : Fin k) : AddressedAppend H where
  arity := k+1
  after := history H i
  keep := keep H i
  first := a.castSucc
  second := Fin.last k
  distinct := Fin.castSucc_ne_last a
  exhaustive := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast j => exact Or.inl ⟨j,rfl⟩

theorem oldFresh_geometry (a : Fin k) :
    let B := oldFresh H i a
    ∃ u, Located B (i, H.skeleton.level i) u ∧ B.first = B.keep.spin a ∧
      FreshExit B u B.second ∧
      OnlyAppendVertices B [(i,H.skeleton.level i)] [B.after.skeleton.terminal B.second] ∧
      AppendMarks B [] := by
  let B := oldFresh H i a
  refine ⟨(A H i).keep i,?_,rfl,?_,?_,?_⟩
  · exact Prod.ext rfl ((A H i).keepLevel i).symm
  · refine ⟨fun j => Fin.castSucc_ne_last j,?_⟩
    have hx := (A H i).exit
    change (if (A H i).after.level ((A H i).keep i) = 1 then
        (A H i).after.terminal (Fin.last k) = (A H i).keep i else _)
    rw [(A H i).keepLevel]
    by_cases hi : H.skeleton.level i = 1
    · rw [ite_eq_left hi] at hx ⊢
      exact hx
    · rw [ite_eq_right hi] at hx ⊢
      refine ⟨?_,hx.1,?_⟩
      · change (A H i).after.terminal (Fin.last k) ≠ (0 : Fin ((A H i).vertices+1))
        rw [← H.skeleton.attachTerminal_keep_root i]
        exact hx.2.1 0
      · intro p _ h
        exact hx.2.1 p.1 (congrArg Prod.fst h).symm
  · intro j
    rcases (A H i).allVertices j with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (List.mem_singleton.mpr h))
  · exact ⟨rfl, (List.append_nil _).symm⟩

theorem history_old_path (p : List FieldStep) :
    (history H i).contraction.point (graftOldPath (H.nativeCursor i) p) =
      (keep H i).point (H.contraction.point p) :=
  contraction_old_path H i p

theorem oldFresh_observations {m l : ℕ} (R : CascadeRow m)
    (hK : Marked.RecordKernelsOn R H.original.level) (a : Fin k)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    let B := oldFresh H i a
    (observedTreeLaw R B.after.original (B.keep.spin ∘ path) mark).map
      (fun z : ObservedTreeSample m B.arity l => (z.1, z.2.1 ∘ B.keep.spin, z.2.2)) =
    observedTreeLaw R H.original path mark := by
  exact observedTreeLaw_appendOriginalAt R H i hK path mark

private abbrev H₁ := history H i
private abbrev i₁ (j : Fin (H.vertices+1)) := (A H i).keep j
private abbrev A₂ (j : Fin (H.vertices+1)) := (A H i).second j

def pairHistory (j : Fin (H.vertices+1)) : HistoryTree (k+1+1) :=
  { history (H₁ H i) (i₁ H i j) with
    nextMark := H.nextMark + 2
    marksBelow := by
      intro M hM
      change M ∈ (H.marks.map (carryMark H i)).map (carryMark (H₁ H i) (i₁ H i j)) at hM
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hM
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (H.marksBelow b hb).trans_le (Nat.le_add_right _ _) }

def pairKeep (j : Fin (H.vertices+1)) : KeepsHistory H (pairHistory H i j) where
  spin := (keep (H₁ H i) (i₁ H i j)).spin ∘ (keep H i).spin
  spin_injective := (keep (H₁ H i) (i₁ H i j)).spin_injective.comp (keep H i).spin_injective
  vertex := (keep (H₁ H i) (i₁ H i j)).vertex ∘ (keep H i).vertex
  vertex_key := fun u => ((keep (H₁ H i) (i₁ H i j)).vertex_key ((keep H i).vertex u)).trans
    ((keep H i).vertex_key u)
  point := (keep (H₁ H i) (i₁ H i j)).point ∘ (keep H i).point
  point_injective := fun a b ha hb e => (keep H i).point_injective a b ha hb
    ((keep (H₁ H i) (i₁ H i j)).point_injective _ _
      ((keep H i).legality _ ha) ((keep H i).legality _ hb) e)
  keep_vertex := fun u => (congrArg (keep (H₁ H i) (i₁ H i j)).point ((keep H i).keep_vertex u)).trans
    ((keep (H₁ H i) (i₁ H i j)).keep_vertex ((keep H i).vertex u))
  same_time := fun _a ha => ((keep (H₁ H i) (i₁ H i j)).same_time _
    ((keep H i).legality _ ha)).trans ((keep H i).same_time _ ha)
  legality := fun _a ha => (keep (H₁ H i) (i₁ H i j)).legality _ ((keep H i).legality _ ha)
  ancestry := fun _a _b ha hb => ((keep (H₁ H i) (i₁ H i j)).ancestry _ _
    ((keep H i).legality _ ha) ((keep H i).legality _ hb)).trans
      ((keep H i).ancestry _ _ ha hb)
  terminals := fun a => (congrArg (keep (H₁ H i) (i₁ H i j)).vertex ((keep H i).terminals a)).trans
    ((keep (H₁ H i) (i₁ H i j)).terminals ((keep H i).spin a))

def separate (j : Fin (H.vertices+1)) : AddressedAppend H where
  arity := k+1+1
  after := pairHistory H i j
  keep := pairKeep H i j
  first := (Fin.last k).castSucc
  second := Fin.last (k+1)
  distinct := Fin.castSucc_ne_last _
  exhaustive := by
    intro a
    induction a using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast a =>
      induction a using Fin.lastCases with
      | last => exact Or.inr (Or.inl rfl)
      | cast a => exact Or.inl ⟨a,rfl⟩

private theorem separate_first_exit (j : Fin (H.vertices+1)) :
    FreshExit (separate H i j) ((separate H i j).keep.vertex i) (separate H i j).first := by
  let B := separate H i j
  let T₁ := (A H i).after
  let T₂ := (A₂ H i j).after
  let e₁ := (A H i).keep
  let e₂ := (A₂ H i j).keep
  let t₁ := T₁.terminal (Fin.last k)
  refine ⟨?_,?_⟩
  · intro a
    exact fun h => Fin.castSucc_ne_last a (Fin.castSucc_inj.mp h)
  change (if T₂.level (e₂ (e₁ i)) = 1 then T₂.terminal (Fin.last k).castSucc = e₂ (e₁ i)
    else T₂.terminal (Fin.last k).castSucc ≠ 0 ∧
      T₂.parent (T₂.terminal (Fin.last k).castSucc) = e₂ (e₁ i) ∧
        OutsideOld B (T₂.terminal (Fin.last k).castSucc))
  rw [(A₂ H i j).keepLevel, (A H i).keepLevel, (A₂ H i j).keepOld]
  have h₁ := (A H i).exit
  by_cases hi : H.skeleton.level i = 1
  · rw [ite_eq_left hi] at h₁ ⊢
    exact congrArg e₂ h₁
  · rw [ite_eq_right hi] at h₁ ⊢
    refine ⟨?_,?_,?_⟩
    · have hz₂ : e₂ 0 = 0 := T₁.attachTerminal_keep_root (e₁ j)
      have hz₁ : e₁ 0 = 0 := H.skeleton.attachTerminal_keep_root i
      intro h
      exact h₁.2.1 0 ((e₂.injective (h.trans hz₂.symm)).trans hz₁.symm)
    · exact (T₁.attachTerminal_keep_parent (e₁ j) t₁).trans (congrArg e₂ h₁.1)
    · intro p _ he
      exact h₁.2.1 p.1 (e₂.injective (congrArg Prod.fst he).symm)

private theorem separate_second_exit (j : Fin (H.vertices+1)) :
    FreshExit (separate H i j) ((separate H i j).keep.vertex j) (separate H i j).second := by
  let B := separate H i j
  let T₁ := (A H i).after
  let T₂ := (A₂ H i j).after
  let e₁ := (A H i).keep
  let e₂ := (A₂ H i j).keep
  let t₂ := T₂.terminal (Fin.last (k+1))
  refine ⟨?_,?_⟩
  · intro a
    exact Fin.castSucc_ne_last _
  change (if T₂.level (e₂ (e₁ j)) = 1 then t₂ = e₂ (e₁ j)
    else t₂ ≠ 0 ∧ T₂.parent t₂ = e₂ (e₁ j) ∧ OutsideOld B t₂)
  rw [(A₂ H i j).keepLevel]
  have h₂ := (A₂ H i j).exit
  by_cases hj : T₁.level (e₁ j) = 1
  · rw [ite_eq_left hj] at h₂ ⊢
    exact h₂
  · rw [ite_eq_right hj] at h₂ ⊢
    refine ⟨?_,h₂.1,?_⟩
    · have hz : e₂ 0 = 0 := T₁.attachTerminal_keep_root (e₁ j)
      exact fun h => h₂.2.1 0 (h.trans hz.symm)
    · intro p _ he
      exact h₂.2.1 (e₁ p.1) (congrArg Prod.fst he).symm

private theorem separate_only_vertices (j : Fin (H.vertices+1))
    (attachments : List (TreeAddress H.vertices)) :
    let B := separate H i j
    OnlyAppendVertices B attachments [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] := by
  intro B u
  rcases (A₂ H i j).allVertices u with ⟨a,rfl⟩ | hb
  · rcases (A H i).allVertices a with ⟨b,rfl⟩ | ha
    · exact Or.inl ⟨b,rfl⟩
    · apply Or.inr
      apply Or.inr
      apply List.mem_cons.mpr
      left
      change (A₂ H i j).keep a = (A₂ H i j).after.terminal (Fin.last k).castSucc
      rw [(A₂ H i j).keepOld, ha]
  · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hb))))

private theorem separate_marks (j : Fin (H.vertices+1)) : AppendMarks (separate H i j) [] := by
  refine ⟨rfl,?_⟩
  change (H.marks.map (carryMark H i)).map (carryMark (H₁ H i) (i₁ H i j)) =
    H.marks.map (fun m => ⟨m.name,m.rank,(A₂ H i j).keep ((A H i).keep m.vertex)⟩) ++ []
  exact List.map_map.trans (List.append_nil _).symm

theorem separate_geometry (j : Fin (H.vertices+1)) :
    let B := separate H i j
    ∃ v w, Located B (i,H.skeleton.level i) v ∧ Located B (j,H.skeleton.level j) w ∧
      FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
      OnlyAppendVertices B [(i,H.skeleton.level i), (j,H.skeleton.level j)]
        [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B [] := by
  let B := separate H i j
  refine ⟨B.keep.vertex i,B.keep.vertex j,B.keep.keep_vertex i,B.keep.keep_vertex j,
    separate_first_exit H i j,separate_second_exit H i j,?_,separate_only_vertices H i j _,separate_marks H i j⟩
  intro h
  obtain ⟨hj,hi⟩ := ((A H i).second_sameTerminal_iff j).mp h
  exact ⟨congrArg B.keep.vertex hj,
    ((A₂ H i j).keepLevel _).trans (((A H i).keepLevel i).trans hi)⟩

def same : AddressedAppend H := separate H i i

theorem same_geometry :
    let B := same H i
    ∃ v, Located B (i,H.skeleton.level i) v ∧
      FreshExit B v B.first ∧ FreshExit B v B.second ∧ DistinctExitFields B v v ∧
      OnlyAppendVertices B [(i,H.skeleton.level i)]
        [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B [] := by
  let B := same H i
  refine ⟨B.keep.vertex i,B.keep.keep_vertex i,separate_first_exit H i i,separate_second_exit H i i,
    ?_,separate_only_vertices H i i _,separate_marks H i i⟩
  intro h
  have hi := (((A H i).second_sameTerminal_iff i).mp h).2
  exact ⟨rfl, ((A₂ H i i).keepLevel _).trans (((A H i).keepLevel i).trans hi)⟩

theorem history_degree (u : Fin (H.vertices+1)) :
    outgoingCount (history H i).skeleton ((keep H i).vertex u) =
      outgoingCount H.skeleton u + (if i = u then 1 else 0) :=
  (A H i).degree u

theorem separate_degree (j u : Fin (H.vertices+1)) :
    let B := separate H i j
    outgoingCount B.after.skeleton (B.keep.vertex u) =
      outgoingCount H.skeleton u + (if i = u then 1 else 0) + (if j = u then 1 else 0) :=
  (A H i).second_degree j u

theorem separate_same_field_iff (j : Fin (H.vertices+1)) :
    let B := separate H i j
    B.after.skeleton.terminal B.first = B.after.skeleton.terminal B.second ↔
      i = j ∧ H.skeleton.level i = 1 :=
  (A H i).second_sameTerminal_iff j

theorem separate_observations {m l : ℕ} (R : CascadeRow m)
    (hK : Marked.RecordKernelsOn R H.original.level) (j : Fin (H.vertices+1))
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    let B := separate H i j
    (observedTreeLaw R B.after.original (B.keep.spin ∘ path) mark).map
      (fun z : ObservedTreeSample m B.arity l => (z.1, z.2.1 ∘ B.keep.spin, z.2.2)) =
    observedTreeLaw R H.original path mark := by
  let forget (n : ℕ) (z : ObservedTreeSample m (n+1) l) : ObservedTreeSample m n l :=
    (z.1, z.2.1 ∘ Fin.castSucc, z.2.2)
  have hm (n : ℕ) : Measurable (forget n) :=
    measurable_fst.prodMk
      ((Measurable.of_eval (fun a => (measurable_pi_apply a.castSucc).comp
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  change (observedTreeLaw R ((H₁ H i).appendOriginalAt (i₁ H i j))
    (Fin.castSucc ∘ (Fin.castSucc ∘ path)) mark).map (forget k ∘ forget (k+1)) =
      observedTreeLaw R H.original path mark
  rw [← Measure.map_map (hm k) (hm (k+1))]
  have h₂ := observedTreeLaw_appendOriginalAt R (H₁ H i) (i₁ H i j) hK (Fin.castSucc ∘ path) mark
  change (observedTreeLaw R ((H₁ H i).appendOriginalAt (i₁ H i j))
    (Fin.castSucc ∘ (Fin.castSucc ∘ path)) mark).map (forget (k+1)) =
    observedTreeLaw R (H₁ H i).original (Fin.castSucc ∘ path) mark at h₂
  rw [h₂]
  exact observedTreeLaw_appendOriginalAt R H i hK path mark

end StructuralGraft
end SKUpper
