module
public import SKUpper.Route.Marked.ThirdNativeTerminalHistory
public import SKUpper.Route.Marked.ThirdNativeChronological

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

private theorem meet_diag {k : ℕ} (G : OriginalTree k) (i : Fin k) : pairMeet G (i,i) = 1 := by
  rw [pairMeet,meetLevel,observationCommonLevel_self,G.schedule.2.1]

private theorem terminalFields_injective {k : ℕ} (H : HistoryTree k)
    (h : ∀ i j, i ≠ j → pairMeet H.original (i,j) ≠ 1) : Function.Injective H.skeleton.terminal := by
  intro i j e
  by_contra hn
  apply h i j hn
  rw [show pairMeet H.original (i,j) = addressMeet H.skeleton
      (H.skeleton.terminal i,1) (H.skeleton.terminal j,1) from
    sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j, e]
  simp [addressMeet]

set_option maxHeartbeats 1100000 in

theorem NativeRankState.within {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : NativeRankState D p q r used W H) (hk : 0 < k) (weight : W ∈ Icc (0 : ℝ) 1)
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (occ : occupiedMove D H.skeleton u) (charged : moveCDF D H.skeleton u ≠ 0)
    (slot : Fin 2 ↪ Fin n) (fresh : ∀ i, slot i ∉ used)
    (reads : ∀ i, r (slot i) = moveSlots (moveRankPair u) i)
    (noTop : ∀ i, r (slot i) ∈ Ioo 0 (1-D.s) → freeQuantile D (r (slot i)) ≠ 1) :
    NativeRankState D p q r (used ∪ Finset.univ.map slot) (W * moveCDF D H.skeleton u) (u.apply A).after := by
  let used' := used ∪ Finset.univ.map slot
  let M := moveCDF D H.skeleton u
  have hM := moveCDF_unit D H.skeleton u
  have old : used ⊆ used' := Finset.subset_union_left
  have found (i : Fin 2) : slot i ∈ used' :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have recorded (w : ℝ) (hw : w ∈ u.creationRanks) :
      ∃ i : Fin 2, r (slot i) = w ∧ r (slot i) ∈ Ioo 0 (1-D.s) := by
    obtain ⟨i,he,ha⟩ := occupiedMove_creation_slot occ hw
    exact ⟨i,(reads i).trans he,by rwa [reads i,he]⟩
  have hLegal := occupiedMove_legal occ
  refine ⟨occupiedMove_terminal_injective A geo u occ h.distinctFields (fun w hw => ?_),?_,?_,?_⟩
  · obtain ⟨i,he,ha⟩ := recorded w hw
    exact he ▸ noTop i ha
  · intro i h0 h1
    rcases within_level_provenance A geo u hLegal i h1 with ⟨j,he⟩ | ⟨w,hw,he⟩
    · rw [← he]
      exact (h.interior j (he.trans_ne h0) (he.trans_ne h1)).imp_right
        (Or.imp_right (fun ⟨i,hi,hx⟩ => ⟨i,old hi,hx⟩))
    · obtain ⟨i,hi,ha⟩ := recorded w hw
      exact Or.inr (Or.inr ⟨slot i,found i,ha,(congrArg (freeQuantile D) hi).trans he⟩)
  · intro noZero
    have hOld := h.zero (fun ⟨i,hi,hx⟩ => noZero ⟨i,old hi,hx⟩)
    apply positiveRootMeets_after_within A geo hk u hLegal (occupiedMove_coefficient_ne occ charged) hOld
    intro w hw hw₀
    obtain ⟨i,he,ha⟩ := recorded w hw
    exact noZero ⟨slot i,found i,ha,(congrArg (freeQuantile D) he).trans hw₀⟩
  · intro z hzP hzQ triangle
    have hz : z < 1 := hzP.trans_le p.property.2
    rcases tripleMeet_after_within A geo u hLegal hz triangle with prior | new
    · exact (h.mono old (mul_le_of_le_one_right weight.1 hM.2)).ternary z hzP hzQ prior
    · rcases withinExtraChild_terminal_charge occ new with small | ⟨meet,i,atNew⟩ | ⟨first,second⟩
      · exact Or.inl ((mul_le_of_le_one_left hM.1 weight.2).trans small)
      · obtain ⟨a,b,he⟩ := meet
        have ne : a ≠ b := by
          intro e
          subst b
          rw [meet_diag] at he
          exact hz.ne he.symm
        have prev : TapeDrawAt D r used z := by
          have hp := h.pair ne
          rw [show pairMeet H.original (a,b) = z from he] at hp
          exact ((hp.resolve_left hzP.ne).resolve_left hzQ.ne)
        obtain ⟨j,hj,atOld⟩ := prev
        have ne' : j ≠ slot i := fun e => fresh i (e ▸ hj)
        exact Or.inr ⟨j,old hj,slot i,found i,ne',atOld,(reads i).symm ▸ atNew⟩
      · exact Or.inr ⟨slot 0,found 0,slot 1,found 1,slot.injective.ne (by decide),
          (reads 0).symm ▸ first,(reads 1).symm ▸ second⟩

private theorem two_labels_no_triple (G : OriginalTree 2) {z : Level} (hz : z < 1) :
    ¬ HasTripleMeet G z := by
  rintro ⟨a,b,c,ab,ac,bc⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact hz.ne (show (1 : Level) = z by simpa only [meet_diag] using ab).symm
          | exact hz.ne (show (1 : Level) = z by simpa only [meet_diag] using ac).symm
          | exact hz.ne (show (1 : Level) = z by simpa only [meet_diag] using bc).symm

theorem nativeRankState_independent {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (i : Fin n) (hi : i ∈ used)
    (active : r i ∈ Ioo 0 (1-D.s)) (noTop : freeQuantile D (r i) ≠ 1) :
    NativeRankState D p q r used W (A.independent (r i)) := by
  let w := r i
  let J := A.independent w
  have hv (i : Fin 2) (j : Fin 2) (h : i ≠ j) : pairMeet J.original (i,j) = freeQuantile D w := by
    have eq : pairMeet J.original (0,1) = freeQuantile D w :=
      (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans
        (geo.2.2.2.2.2 w active).choose_spec.2.1
    have rev : pairMeet J.original (1,0) = freeQuantile D w :=
      (show pairMeet J.original (1,0) = pairMeet J.original (0,1) from Marked.meetLevel_commV3 _ _ _ _).trans eq
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact eq | exact rev
  refine ⟨terminalFields_injective J (fun a b h => (hv a b h).trans_ne noTop),?_,?_,?_⟩
  · intro j h0 h1
    exact Or.inr (Or.inr ⟨i,hi,active,(independent_nonterminal_level A geo active j h0 h1).symm⟩)
  · intro noZero
    have hp : 0 < freeQuantile D w := lt_of_le_of_ne bot_le (fun e => noZero ⟨i,hi,active,e.symm⟩)
    exact independent_positiveRootMeets A geo w active hp
  · intro z hp _ ht
    exact (two_labels_no_triple J.original (hp.trans_le p.property.2) ht).elim

theorem nativeRankState_single {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {W : ℝ} {H : HistoryTree 2}
    (shape : IsSingleForkOriginal p H.original) (hp : 0 < p) (hp1 : p < 1) :
    NativeRankState D p q r used W H := by
  have hPair (a b : Fin 2) (ne : a ≠ b) : pairMeet H.original (a,b) = p := by
    obtain ⟨_,e⟩ := shape
    rw [e]
    fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim | rfl
  refine ⟨terminalFields_injective H (fun a b ne => (hPair a b ne).trans_ne hp1.ne),?_,
    fun _ => singleFork_positiveRootMeets shape hp,?_⟩
  · intro i h0 h1
    obtain ⟨m,he⟩ := has_vertex_original_level (show ∃ a, H.skeleton.level a = H.skeleton.level i from ⟨i,rfl⟩)
    obtain ⟨_,hs⟩ := shape
    rw [hs] at he
    obtain _ | _ | m := m
    · exact (h1 he.symm).elim
    · exact Or.inl he.symm
    · exact (h0 he.symm).elim
  · intro z hz _ ht
    exact (no_lower_triple_single shape hz ht).elim

theorem nativeRankState_protected {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {W : ℝ} {H : HistoryTree 4}
    (shape : IsProtectedOriginal p q H.original) (hp : 0 < p) (hq : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) : NativeRankState D p q r used W H := by
  have hPair (a b : Fin 4) (ne : a ≠ b) : pairMeet H.original (a,b) = p ∨ pairMeet H.original (a,b) = q := by
    obtain ⟨_,e⟩ := shape
    rw [e]
    fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
  refine ⟨terminalFields_injective H (fun a b ne => (hPair a b ne).elim
    (fun e => e.trans_ne hp1.ne) (fun e => e.trans_ne hq1.ne)),?_,
    fun _ => protected_positiveRootMeets shape hp hq,?_⟩
  · intro i h0 h1
    obtain ⟨m,he⟩ := has_vertex_original_level (show ∃ a, H.skeleton.level a = H.skeleton.level i from ⟨i,rfl⟩)
    obtain ⟨_,hs⟩ := shape
    rw [hs] at he
    obtain _ | _ | _ | m := m
    · exact (h1 he.symm).elim
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl he.symm)
    · exact (h0 he.symm).elim
  · intro z hzP hzQ ht
    exact (no_lower_triple_protected shape hzP hzQ ht).elim

end SKUpper.Route.MarkedHeat.ThirdNative
