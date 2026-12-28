module
public import SKUpper.MarkedAdapters.FiniteProfileSupportingMeshV3

@[expose] public section
noncomputable section
open MeasureTheory Set

set_option maxHeartbeats 1400000

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy

private def addedAdvances {j : ℕ} (T : FiniteTerminalGenealogy j) :
    (n : ℕ) → FiniteTerminalGenealogy (j+n)
  | 0 => T
  | n+1 => .advance (addedAdvances T n)

private def addedAdvanceLabels {j : ℕ} (T : FiniteTerminalGenealogy j) (n : ℕ) :
    SpinAddress T ≃ SpinAddress (addedAdvances T n) := by
  induction n with
  | zero => exact Equiv.refl _
  | succ n ih => exact ih

private theorem addedAdvanceMeet {j : ℕ} (T : FiniteTerminalGenealogy j) (n : ℕ)
    (i k : SpinAddress T) :
    observationCommonLevel (addedAdvances T n) (addedAdvanceLabels T n i) (addedAdvanceLabels T n k) =
      observationCommonLevel T i k := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem castTreeLabels {j d : ℕ} (T : FiniteTerminalGenealogy j) (h : j = d) :
    ∃ e : SpinAddress T ≃ SpinAddress (h ▸ T : FiniteTerminalGenealogy d),
      ∀ i k, observationCommonLevel (h ▸ T : FiniteTerminalGenealogy d) (e i) (e k) =
        observationCommonLevel T i k := by
  subst d
  exact ⟨Equiv.refl _,fun _ _ => rfl⟩

theorem finiteGenealogy_reindexV3 {j : ℕ} (T : FiniteTerminalGenealogy j)
    (reindex : ℕ → ℕ) (hzero : reindex 0 = 0) (hmono : ∀ i < j, reindex i ≤ reindex (i+1)) :
    ∃ (U : FiniteTerminalGenealogy (reindex j)) (e : SpinAddress T ≃ SpinAddress U),
      ∀ i k, observationCommonLevel U (e i) (e k) = reindex (observationCommonLevel T i k) := by
  induction T with
  | leaf =>
    have h : 0 = reindex 0 := hzero.symm
    obtain ⟨e,he⟩ := castTreeLabels FiniteTerminalGenealogy.leaf h
    exact ⟨h ▸ FiniteTerminalGenealogy.leaf,e,fun i k => (he i k).trans h⟩
  | @advance j T ih =>
    obtain ⟨U,e,he⟩ := ih (fun i hi => hmono i (hi.trans (Nat.lt_succ_self j)))
    let n := reindex (j+1) - reindex j
    have h : reindex j+n = reindex (j+1) := Nat.add_sub_of_le (hmono j (Nat.lt_succ_self j))
    let V := addedAdvances U n
    obtain ⟨e',he'⟩ := castTreeLabels V h
    refine ⟨h ▸ V,(e.trans (addedAdvanceLabels U n)).trans e',fun i k => ?_⟩
    simp only [Equiv.trans_apply]
    rw [he', addedAdvanceMeet, he]
  | @fork j T U ihT ihU =>
    obtain ⟨T',eT,hT⟩ := ihT hmono
    obtain ⟨U',eU,hU⟩ := ihU hmono
    refine ⟨.fork T' U',Equiv.sumCongr eT eU,?_⟩
    intro i k
    cases i with
    | inl i => cases k with
      | inl k => exact hT i k
      | inr k => rfl
    | inr i => cases k with
      | inl k => rfl
      | inr k => exact hU i k

private theorem commonLevel_le_depth {d : ℕ} (T : FiniteTerminalGenealogy d)
    (i k : SpinAddress T) : observationCommonLevel T i k ≤ d := by
  induction T with
  | leaf => exact le_rfl
  | @advance d T ih => exact (ih i k).trans (Nat.le_succ d)
  | fork T U ihT ihU =>
    cases i with
    | inl i => cases k with
      | inl k => exact ihT i k
      | inr k => exact le_rfl
    | inr i => cases k with
      | inl k => exact le_rfl
      | inr k => exact ihU i k

theorem retainedProfile_supportingTreeV3 {k : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (G : OriginalTree k) (n : ℕ) :
    ∃ J : OriginalTree k,
      (∀ i j, meetLevel J.level (J.labels i) (J.labels j) =
        meetLevel (M.tree G n).level ((M.tree G n).labels i) ((M.tree G n).labels j)) ∧
      ∀ j < J.depth, Disjoint (range (M.round n)) (Ioo (J.level (j+1)) (J.level j)) := by
  obtain ⟨q,d,reindex,hq,h0,hd,e0,ed,emono,ee,hSupport⟩ := retainedProfile_supportingMeshV3 M G n
  obtain ⟨T,e,he⟩ := finiteGenealogy_reindexV3 G.tree reindex e0 emono
  let J : OriginalTree k := ⟨reindex G.depth,T,q,⟨hq,h0,ed ▸ hd⟩,G.labels.trans e⟩
  refine ⟨J,?_,?_⟩
  · intro i j
    change q (observationCommonLevel T (e (G.labels i)) (e (G.labels j))) =
      (M.tree G n).level (observationCommonLevel G.tree (G.labels i) (G.labels j))
    rw [he]
    exact ee _ (commonLevel_le_depth G.tree _ _)
  · simpa only [J,ed] using hSupport

end SKUpper.Marked
