module
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2
import SKUpper.Marked.ClusterInternalPaths
import all SKUpper.Assemblies.VI.ReservedClassFourMeetV5

@[expose] public section
noncomputable section
open FourPapersCommon

namespace SKUpper.Route

private theorem sharedPrefix {p q w : List FieldStep}
    (hp : p <+: w) (hq : q <+: w) (hlen : p.length ≤ q.length) : p <+: q := by
  have hpr := List.prefix_iff_eq_take.mp hp
  have hqr := List.prefix_iff_eq_take.mp hq
  apply List.prefix_iff_eq_take.mpr
  rw [hqr, List.take_take, min_eq_left hlen]
  exact hpr

private theorem pointLevel_mono {k : ℕ} (H : HistoryTree k) {p q : List FieldStep}
    (hpq : p <+: q) (hq : ∃ d, fieldNodeDepth H.original.tree q = some d) :
    (H.contraction.point p).2 ≤ (H.contraction.point q).2 := by
  obtain ⟨d, hd⟩ := hq
  obtain ⟨s, rfl⟩ := hpq
  obtain ⟨e, he, hde⟩ := Marked.fieldNodeDepth_prefix H.original.tree p s hd
  rw [(H.contraction.location _ _ he).2, (H.contraction.location _ _ hd).2]
  exact H.original.schedule.1 hde

private theorem pointLevel_common {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    (H.contraction.point
      (commonFieldPath H.original.tree (H.original.labels i) (H.original.labels j))).2 =
      pairMeet H.original (i,j) :=
  (H.contraction.location _ _
    (SKUpper.commonPath H.original.tree (H.original.labels i) (H.original.labels j)).1).2

private def shallowerPath (p q : List FieldStep) := if p.length ≤ q.length then p else q
private def deeperPath (p q : List FieldStep) := if p.length ≤ q.length then q else p

private theorem shallowerPath_prefix {p q w : List FieldStep}
    (hp : p <+: w) (hq : q <+: w) : shallowerPath p q <+: q := by
  unfold shallowerPath
  split_ifs with h
  · exact sharedPrefix hp hq h
  · exact ⟨[], List.append_nil _⟩

private theorem deeperPath_prefix {p q w : List FieldStep}
    (hp : p <+: w) (hq : q <+: w) : deeperPath p q <+: w := by
  unfold deeperPath
  split_ifs
  · exact hq
  · exact hp

private theorem shallowerPath_valid {j : ℕ} (T : FiniteTerminalGenealogy j)
    (p q : List FieldStep)
    (hp : ∃ d, fieldNodeDepth T p = some d)
    (hq : ∃ d, fieldNodeDepth T q = some d) :
    ∃ d, fieldNodeDepth T (shallowerPath p q) = some d := by
  unfold shallowerPath
  split_ifs
  · exact hp
  · exact hq

private theorem deeperPath_valid {j : ℕ} (T : FiniteTerminalGenealogy j)
    (p q : List FieldStep)
    (hp : ∃ d, fieldNodeDepth T p = some d)
    (hq : ∃ d, fieldNodeDepth T q = some d) :
    ∃ d, fieldNodeDepth T (deeperPath p q) = some d := by
  unfold deeperPath
  split_ifs
  · exact hq
  · exact hp

private theorem pointLevel_shallower {k : ℕ} (H : HistoryTree k) {p q w : List FieldStep}
    (hp : p <+: w) (hq : q <+: w)
    (hp' : ∃ d, fieldNodeDepth H.original.tree p = some d)
    (hq' : ∃ d, fieldNodeDepth H.original.tree q = some d) :
    (H.contraction.point (shallowerPath p q)).2 =
      min (H.contraction.point p).2 (H.contraction.point q).2 := by
  unfold shallowerPath
  split_ifs with h
  · exact (min_eq_left (pointLevel_mono H (sharedPrefix hp hq h) hq')).symm
  · exact (min_eq_right (pointLevel_mono H (sharedPrefix hq hp (by omega)) hp')).symm

private theorem pointLevel_deeper {k : ℕ} (H : HistoryTree k) {p q w : List FieldStep}
    (hp : p <+: w) (hq : q <+: w)
    (hp' : ∃ d, fieldNodeDepth H.original.tree p = some d)
    (hq' : ∃ d, fieldNodeDepth H.original.tree q = some d) :
    (H.contraction.point (deeperPath p q)).2 =
      max (H.contraction.point p).2 (H.contraction.point q).2 := by
  unfold deeperPath
  split_ifs with h
  · exact (max_eq_right (pointLevel_mono H (sharedPrefix hp hq h) hq')).symm
  · exact (max_eq_left (pointLevel_mono H (sharedPrefix hq hp (by omega)) hp')).symm

theorem reservedFixedDeparture_centered_eq_meetsV1 {D : Trial}
    (key : ReservedSourceKeyV2) (M : Marked.SourceMoves D 4) :
    let X := M.reservedSummand
    let f := if key.originalFirst then X.second else X.first
    let o := if key.originalFirst then X.first else X.second
    let G := X.history.original
    reservedFixedDepartureV2 key false M =
      if key.freshPart = .thermal then
        min (pairMeet G o) (max (pairMeet G (X.original 0,f.1)) (pairMeet G (X.original 0,f.2)))
      else key.meet M := by
  dsimp only
  let X := M.reservedSummand
  let f := if key.originalFirst then X.second else X.first
  let o := if key.originalFirst then X.first else X.second
  let G := X.history.original
  let p := commonFieldPath G.tree (G.labels (X.original 0)) (G.labels f.1)
  let q := commonFieldPath G.tree (G.labels (X.original 0)) (G.labels f.2)
  have hp := SKUpper.commonPath G.tree (G.labels (X.original 0)) (G.labels f.1)
  have hq := SKUpper.commonPath G.tree (G.labels (X.original 0)) (G.labels f.2)
  change (if key.freshPart = .thermal then min (pairMeet G o)
      (X.history.contraction.point (deeperPath p q)).2 else key.meet M) = _
  rw [pointLevel_deeper X.history hp.2.1 hq.2.1 ⟨_,hp.1⟩ ⟨_,hq.1⟩,
    pointLevel_common X.history (X.original 0) f.1, pointLevel_common X.history (X.original 0) f.2]

theorem reservedFixedDeparture_raw_eq_meetsV1 {D : Trial}
    (key : ReservedSourceKeyV2) (M : Marked.SourceMoves D 4)
    (hOriginal :
      let X := M.reservedSummand
      let o := if key.originalFirst then X.first else X.second
      let G := X.history.original
      commonFieldPath G.tree (G.labels o.1) (G.labels o.2) <+:
        terminalNode G.tree (G.labels (X.original 0))) :
    let X := M.reservedSummand
    let f := if key.originalFirst then X.second else X.first
    let o := if key.originalFirst then X.first else X.second
    let G := X.history.original
    reservedFixedDepartureV2 key true M =
      min (pairMeet G f)
        (max (min (pairMeet G o) (pairMeet G (f.1, X.original 0)))
          (max (pairMeet G (f.1, X.original 2)) (pairMeet G (f.1, X.original 3)))) := by
  dsimp only at hOriginal ⊢
  let X := M.reservedSummand
  let f := if key.originalFirst then X.second else X.first
  let o := if key.originalFirst then X.first else X.second
  let G := X.history.original
  let p := fun i j => commonFieldPath G.tree (G.labels i) (G.labels j)
  let m := fun i : Fin 4 => p f.1 (X.original i)
  let s := shallowerPath (p o.1 o.2) (m 0)
  let e := deeperPath (m 2) (m 3)
  let d := deeperPath s e
  have hc (i j : Fin X.arity) := SKUpper.commonPath G.tree (G.labels i) (G.labels j)
  have hv (i j : Fin X.arity) : ∃ r, fieldNodeDepth G.tree (p i j) = some r := ⟨_,(hc i j).1⟩
  have hs : s <+: terminalNode G.tree (G.labels f.1) :=
    (shallowerPath_prefix hOriginal (hc f.1 (X.original 0)).2.2).trans
      (hc f.1 (X.original 0)).2.1
  have he : e <+: terminalNode G.tree (G.labels f.1) :=
    deeperPath_prefix (hc f.1 (X.original 2)).2.1 (hc f.1 (X.original 3)).2.1
  have hsv : ∃ r, fieldNodeDepth G.tree s = some r :=
    shallowerPath_valid G.tree _ _ (hv o.1 o.2) (hv f.1 (X.original 0))
  have hev : ∃ r, fieldNodeDepth G.tree e = some r :=
    deeperPath_valid G.tree _ _ (hv f.1 (X.original 2)) (hv f.1 (X.original 3))
  have hd := deeperPath_prefix hs he
  have hdv : ∃ r, fieldNodeDepth G.tree d = some r := deeperPath_valid G.tree _ _ hsv hev
  change (X.history.contraction.point (shallowerPath (p f.1 f.2) d)).2 = _
  rw [pointLevel_shallower X.history (hc f.1 f.2).2.1 hd (hv f.1 f.2) hdv]
  change min (X.history.contraction.point (p f.1 f.2)).2
    (X.history.contraction.point (deeperPath s e)).2 = _
  rw [pointLevel_deeper X.history hs he hsv hev]
  change min (X.history.contraction.point (p f.1 f.2)).2
    (max (X.history.contraction.point (shallowerPath (p o.1 o.2) (m 0))).2
      (X.history.contraction.point (deeperPath (m 2) (m 3))).2) = _
  rw [pointLevel_shallower X.history hOriginal (hc f.1 (X.original 0)).2.2
    (hv o.1 o.2) (hv f.1 (X.original 0)),
    pointLevel_deeper X.history (hc f.1 (X.original 2)).2.1 (hc f.1 (X.original 3)).2.1
      (hv f.1 (X.original 2)) (hv f.1 (X.original 3))]
  exact congrArg₂ min (pointLevel_common X.history f.1 f.2)
    (congrArg₂ max (congrArg₂ min (pointLevel_common X.history o.1 o.2)
      (pointLevel_common X.history f.1 (X.original 0)))
      (congrArg₂ max (pointLevel_common X.history f.1 (X.original 2))
        (pointLevel_common X.history f.1 (X.original 3))))

theorem reservedFixedDeparture_raw_mem_nativeMeetsV1 {D : Trial}
    (key : ReservedSourceKeyV2) (M : Marked.SourceMoves D 4) :
    let X := M.reservedSummand
    let f := if key.originalFirst then X.second else X.first
    let o := if key.originalFirst then X.first else X.second
    let G := X.history.original
    reservedFixedDepartureV2 key true M ∈
      [pairMeet G f, pairMeet G o, pairMeet G (f.1, X.original 0),
        pairMeet G (f.1, X.original 2), pairMeet G (f.1, X.original 3)] := by
  dsimp only
  let X := M.reservedSummand
  let f := if key.originalFirst then X.second else X.first
  let o := if key.originalFirst then X.first else X.second
  let G := X.history.original
  let p := fun i j => commonFieldPath G.tree (G.labels i) (G.labels j)
  let m := fun i : Fin 4 => p f.1 (X.original i)
  let s := shallowerPath (p f.1 f.2)
    (deeperPath (shallowerPath (p o.1 o.2) (m 0)) (deeperPath (m 2) (m 3)))
  have hs : s = p f.1 f.2 ∨ s = p o.1 o.2 ∨ s = m 0 ∨ s = m 2 ∨ s = m 3 := by
    unfold s shallowerPath deeperPath
    split_ifs <;> simp
  change (X.history.contraction.point s).2 ∈
    [pairMeet G f, pairMeet G o, pairMeet G (f.1, X.original 0),
      pairMeet G (f.1, X.original 2), pairMeet G (f.1, X.original 3)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hs with h | h | h | h | h <;> rw [h]
  · exact Or.inl (pointLevel_common X.history f.1 f.2)
  · exact Or.inr (Or.inl (pointLevel_common X.history o.1 o.2))
  · exact Or.inr (Or.inr (Or.inl (pointLevel_common X.history f.1 (X.original 0))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (pointLevel_common X.history f.1 (X.original 2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (pointLevel_common X.history f.1 (X.original 3)))))

end SKUpper.Route
