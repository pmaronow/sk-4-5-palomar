module
public import SKUpper.Assemblies.VI.ReservedClassSevenThermalSquaresV4
public import SKUpper.Assemblies.VI.ReservedClassFourMeetV5
import all SKUpper.Assemblies.VI.ReservedClassSevenThermalSquaresV4
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

@[expose] public section
noncomputable section
open FourPapersCommon MeasureTheory Set
open scoped Classical
namespace SKUpper

private theorem keep_ancestryV4 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (keep : KeepsHistory H J) {i j : Fin (H.vertices+1)}
    (h : onAncestry H.skeleton i j) :
    onAncestry J.skeleton (keep.vertex i) (keep.vertex j) := by
  have hmeet := (meet_vertex H.skeleton i (a := atVertex H.skeleton j) (Or.inl rfl)).mpr
    (through_vertex H.skeleton |>.mpr h)
  have hp := keep.ancestry (atVertex H.skeleton i) (atVertex H.skeleton j) (Or.inl rfl) (Or.inl rfl)
  have hi := keep.same_time (atVertex H.skeleton i) (Or.inl rfl)
  change (keep.point (i,H.skeleton.level i)).2 = H.skeleton.level i at hi
  rw [keep.keep_vertex] at hi
  change addressMeet J.skeleton (keep.point (i,H.skeleton.level i))
    (keep.point (j,H.skeleton.level j)) = _ at hp
  rw [keep.keep_vertex, keep.keep_vertex, hmeet, ← hi] at hp
  exact (meet_vertex J.skeleton (keep.vertex i) (a := atVertex J.skeleton (keep.vertex j))
    (Or.inl rfl)).mp hp |>.1

private theorem inherited_ranklessMarkV4 {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {fresh : List (HistoryMark A.after.vertices)} (marks : AppendMarks A fresh)
    (draws : ∀ m ∈ fresh, m.rank ≠ none) {m : HistoryMark A.after.vertices}
    (hm : m ∈ A.after.marks) (hn : m.rank = none) :
    ∃ n ∈ H.marks, n.rank = none ∧ n.name = m.name ∧ A.keep.vertex n.vertex = m.vertex := by
  rw [marks.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hm
    exact ⟨n, hn', hn, rfl, rfl⟩
  · exact (draws m hm hn).elim

private theorem move_ranklessMarkV4 {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (geometry : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : legalMove D H.skeleton u) {m : HistoryMark (u.apply A).after.vertices}
    (hm : m ∈ (u.apply A).after.marks) (hn : m.rank = none) :
    ∃ n ∈ H.marks, n.rank = none ∧ n.name = m.name ∧ (u.apply A).keep.vertex n.vertex = m.vertex := by
  have drawn {w : ℕ} {i : Fin ((u.apply A).after.vertices+1)} (b : AddressChoice H.vertices)
      (x : HistoryMark (u.apply A).after.vertices) (hx : x ∈ newChoiceMark w i b) :
      x.rank ≠ none := by
    rcases b with b | ⟨b,r⟩
    · simp [newChoiceMark] at hx
    · rcases List.mem_singleton.mp hx with rfl
      simp
  cases u with
  | oldPair i j h =>
    exact inherited_ranklessMarkV4 _ (geometry.1 i j h).2.2.2 (by simp) hm hn
  | oldFresh i b =>
    obtain ⟨x, _, _, _, _, marks⟩ := geometry.2.1 i b hu
    exact inherited_ranklessMarkV4 _ marks (drawn b) hm hn
  | separate b c =>
    obtain ⟨x, y, _, _, _, _, _, _, marks⟩ := geometry.2.2.1 b c hu.1 hu.2
    exact inherited_ranklessMarkV4 _ marks
      (fun m hx => (List.mem_append.mp hx).elim (drawn b m) (drawn c m)) hm hn
  | same b =>
    obtain ⟨x, _, _, _, _, _, marks⟩ := geometry.2.2.2.1 b hu
    exact inherited_ranklessMarkV4 _ marks (drawn b) hm hn
  | branch b r =>
    obtain ⟨x, z, _, _, _, _, _, _, _, _, _, marks⟩ := geometry.2.2.2.2.1 b r hu.1 hu.2.1 hu.2.2
    refine inherited_ranklessMarkV4 _ marks (fun m hx => ?_) hm hn
    rcases List.mem_append.mp hx with hx | hx
    · exact drawn b m hx
    · rcases List.mem_singleton.mp hx with rfl
      simp

private theorem ranklessMark_ancestralV4 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) {m : HistoryMark A.val.base.vertices}
    (hm : m ∈ A.val.base.marks) : onAncestry A.val.base.skeleton m.vertex
      (A.val.base.skeleton.terminal 0) := by
  let H := A.val.base
  obtain ⟨antitone, original⟩ := A.property.1
  have hnum := H.marksBelow m hm
  rw [A.property.2.2.2] at hnum
  have hnames : m.name = 0 ∨ m.name = 1 := by omega
  rcases hnames with h₀ | h₁
  · obtain ⟨n, hn, hname, _, hpoint⟩ := A.property.2.1
    have he : m = n := H.marksNamed m hm n hn (h₀.trans hname.symm)
    have hp : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 2) =
        [.advance] := by rw [original]; rfl
    have hh := (commonPoint_ancestry H 0 2).1
    change onAncestry H.skeleton (H.contraction.point
      (commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 2))).1
      (H.skeleton.terminal 0) at hh
    rwa [hp, hpoint, ← he] at hh
  · obtain ⟨n, hn, hname, _, hpoint⟩ := A.property.2.2.1
    have he : m = n := H.marksNamed m hm n hn (h₁.trans hname.symm)
    have hp : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) =
        [.advance,.left,.advance] := by rw [original]; rfl
    have hh := (commonPoint_ancestry H 0 1).1
    change onAncestry H.skeleton (H.contraction.point
      (commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1))).1
      (H.skeleton.terminal 0) at hh
    rwa [hp, hpoint, ← he] at hh

private theorem originalSlot_is_presetV4 (o f : TestedOrigin) (originalFirst : Bool)
    (classified : componentClass true o f .prefix .prefix .whole = some 6)
    (fresh : (if originalFirst then !isDrawn o else isDrawn o && !isDrawn f) = true) :
    (if originalFirst then o else f) = .earlier ∨ (if originalFirst then o else f) = .later := by
  cases originalFirst <;> cases o <;> cases f <;> simp_all [componentClass, isDrawn]

private theorem rankless_mark_of_originalSlotV4 {k : ℕ} {H : HistoryTree k} {ab : Fin k × Fin k}
    (h : H.testedOrigin ab = .earlier ∨ H.testedOrigin ab = .later) :
    ∃ m ∈ H.marks, m.rank = none ∧ m.vertex = H.testedVertex ab := by
  unfold HistoryTree.testedOrigin at h
  dsimp only at h
  cases hm : H.marks.find? (fun m => decide (m.vertex = H.testedVertex ab)) with
  | none => simp [hm] at h
  | some m =>
    have hv := List.find?_some hm
    cases hr : m.rank with
    | none => exact ⟨m, List.mem_of_find?_eq_some hm, hr, of_decide_eq_true hv⟩
    | some w => simp [hm,hr] at h

private theorem packet_prefixOnOriginalStemV4 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u) (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (ab : Fin (A.val.summand u v).arity × Fin (A.val.summand u v).arity)
    (preset : let X := A.val.summand u v
      X.history.testedOrigin ab = .earlier ∨ X.history.testedOrigin ab = .later) :
    let X := A.val.summand u v
    let G := X.history.original
    (pairMeet G ab = q ∨ pairMeet G ab = p) ∧
      pairMeet G ab ≤ pairMeet G (ab.1, X.original 0) ∧
      q ≤ pairMeet G (X.original 2, X.original 0) := by
  let X := A.val.summand u v
  let G := X.history.original
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have hu' : ReservedMoveLegalV4 D A.val.base u := by cases u <;> exact hu
  have hv' : ReservedMoveLegalV4 D U.after v := by cases v <;> exact hv
  have hmeet := reservedClassFourMarkedMeetV5 sameOriginalTerminal_of_contraction A u hu' v hv' ab
  have hr : pairMeet G ab = q ∨ pairMeet G ab = p :=
    preset.imp hmeet.1 hmeet.2
  obtain ⟨m, hm, hmr, hmv⟩ := rankless_mark_of_originalSlotV4 preset
  obtain ⟨n, hn, hnr, _, v₂⟩ := move_ranklessMarkV4 (A.val.secondGeometry u) v hv hm hmr
  obtain ⟨o, ho, _, _, v₁⟩ := move_ranklessMarkV4 A.val.firstGeometry u hu hn hnr
  have an₀ := ranklessMark_ancestralV4 A ho
  have an₁ := keep_ancestryV4 U.keep an₀
  rw [U.keep.terminals, v₁] at an₁
  have an₂ := keep_ancestryV4 V.keep an₁
  rw [V.keep.terminals, v₂, hmv] at an₂
  have ha := (commonPoint_ancestry X.history ab.1 ab.2).1
  change onAncestry X.history.skeleton (X.history.testedVertex ab)
    (X.history.skeleton.terminal ab.1) at ha
  have hcommon := commonPoint_max X.history (a := ab.1) (b := X.original 0) ha an₂
  rw [commonPoint_time, testedVertex_level] at hcommon
  refine ⟨hr, hcommon, ?_⟩
  change q ≤ pairMeet V.after.original (V.keep.spin (U.keep.spin 2), V.keep.spin (U.keep.spin 0))
  rw [pairMeet_keep, pairMeet_keep]
  obtain ⟨anti, hg⟩ := A.property.1
  rw [hg]
  exact le_rfl

private theorem reservedPairedMoves_from_phasePacketV4 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2}
    {y : key.Labels} {M : Marked.SourceMoves D 4}
    (moves : paired.moves key y = some M) :
    ∃ (A : protectedAppendsChoice D (if key.tied then y.1.2 else y.1.1) y.1.2)
      (u : A.val.FirstChoice) (v : A.val.SecondChoice u),
      M = ⟨A.val.base, A.val.first, u, A.val.second u, v⟩ := by
  classical
  unfold ReservedPairedAppendsV3.moves at moves
  split at moves
  · rename_i hz
    let z : exterior := ⟨y.1,hz⟩
    let A := paired.appends key.tied z
    let ranks := List.ofFn y.2
    change (do
      let u ← key.first.read (v := A.base.vertices) (k := 4) ranks
      let v ← key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
        (ranks.drop key.first.rankCount)
      return (⟨A.base,A.first,u,A.second u,v⟩ : Marked.SourceMoves D 4)) = some M at moves
    cases hu : key.first.read (v := A.base.vertices) (k := 4) ranks with
    | none => simp [hu] at moves
    | some u =>
      cases hv : key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
          (ranks.drop key.first.rankCount) with
      | none => simp [hu,hv] at moves
      | some v =>
        have he : M = (⟨A.base,A.first,u,A.second u,v⟩ : Marked.SourceMoves D 4) := by
          simpa [hu,hv,eq_comm] using moves
        let picks (B : ConnectedAppends D 4) := ∃ (b : B.FirstChoice) (c : B.SecondChoice b),
          M = (⟨B.base,B.first,b,B.second b,c⟩ : Marked.SourceMoves D 4)
        have chosen : picks A := ⟨u,v,he⟩
        cases ht : key.tied
        · have hA : A = (paired.strict z).val := by simp [A, ReservedPairedAppendsV3.appends, ht]
          obtain ⟨b,c,h⟩ : picks (paired.strict z).val := hA ▸ chosen
          exact ⟨paired.strict z, b, c, h⟩
        · have hA : A = (paired.tied z).val := by simp [A, ReservedPairedAppendsV3.appends, ht]
          obtain ⟨b,c,h⟩ : picks (paired.tied z).val := hA ▸ chosen
          exact ⟨paired.tied z, b, c, h⟩
  · simp at moves

theorem reservedPairedPiece_prefixOnOriginalStemV4 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let X := (P.native.source y).reservedSummand
    let ab := if key.originalFirst then X.first else X.second
    let G := X.history.original
    (pairMeet G ab = y.1.2 ∨ (key.tied = false ∧ pairMeet G ab = y.1.1)) ∧
      pairMeet G ab ≤ pairMeet G (ab.1, X.original 0) ∧
      y.1.2 ≤ pairMeet G (X.original 2, X.original 0) := by
  obtain ⟨A, u, v, he⟩ := reservedPairedMoves_from_phasePacketV4 paired (P.moves_eq y hy)
  obtain ⟨_, M, hM, nonzero, classified, picked⟩ := P.occupied_subset hy
  have hM' : M = P.native.source y := Option.some.inj (hM.symm.trans (P.moves_eq y hy))
  subst M
  have hCoefficient : (P.native.source y).coefficient ≠ 0 :=
    fun e => nonzero (by rw [e, mul_zero])
  let U := u.apply A.val.first
  let X := A.val.summand u v
  let ab := if key.originalFirst then X.first else X.second
  have hCoeff :
      u.coefficient D A.val.base.skeleton * v.coefficient D U.after.skeleton ≠ 0 := by
    rw [he] at hCoefficient
    exact hCoefficient
  have hu : legalMove D A.val.base.skeleton u :=
    legalMove_of_coefficient_neV4 u (fun h => hCoeff (by rw [h, zero_mul]))
  have hv : legalMove D U.after.skeleton v :=
    legalMove_of_coefficient_neV4 v (fun h => hCoeff (by rw [h, mul_zero]))
  have hp := originalSlot_is_presetV4 _ _ key.originalFirst classified picked
  rw [he] at hp
  change (if key.originalFirst then X.history.testedOrigin X.first else X.history.testedOrigin X.second) = .earlier ∨
    (if key.originalFirst then X.history.testedOrigin X.first else X.history.testedOrigin X.second) = .later at hp
  have preset : X.history.testedOrigin ab = .earlier ∨ X.history.testedOrigin ab = .later := by
    cases h : key.originalFirst <;> simpa only [ab, h, Bool.false_eq_true, ite_false, ite_true] using hp
  obtain ⟨hr, ha, hq⟩ := packet_prefixOnOriginalStemV4 A u v hu hv ab preset
  dsimp only
  rw [he]
  change (pairMeet X.history.original ab = y.1.2 ∨
    (key.tied = false ∧ pairMeet X.history.original ab = y.1.1)) ∧
    pairMeet X.history.original ab ≤ pairMeet X.history.original (ab.1, X.original 0) ∧
    y.1.2 ≤ pairMeet X.history.original (X.original 2, X.original 0)
  refine ⟨?_,ha,hq⟩
  rcases hr with hr | hr
  · exact Or.inl hr
  · by_cases ht : key.tied = true
    · exact Or.inl (hr.trans (ite_eq_left ht))
    · exact Or.inr ⟨Bool.eq_false_of_not_eq_true ht, hr.trans (ite_eq_right ht)⟩

end SKUpper
