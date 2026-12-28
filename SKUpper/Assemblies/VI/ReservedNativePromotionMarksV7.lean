module
public import SKUpper.Assemblies.VI.ReservedNativeClassPromotionV6
import all SKUpper.Joint.ContractedMeets

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy

private theorem commonFieldPath_congrV7 {d : ℕ} {T U : FiniteTerminalGenealogy d} (h : T = U)
    {A : Type} (e : A ≃ SpinAddress T) (f : A ≃ SpinAddress U) (he : HEq e f) (i j : A) :
    commonFieldPath T (e i) (e j) = commonFieldPath U (f i) (f j) := by
  subst U
  cases he
  rfl

theorem commonFieldPath_splitV7 {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d)
    (i j : SpinAddress T) :
    commonFieldPath (splitTree T n) (spinEquiv T n i) (spinEquiv T n j) =
      doubleAdvance (skip n) (commonFieldPath T i j) := by
  induction T with
  | leaf => exact n.elim0
  | fork U V hU hV =>
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg (.left :: ·) (hU n i j)
    · rfl
    · rfl
    · exact congrArg (.right :: ·) (hV n i j)
  | @advance d U hU =>
    by_cases h : n.val < d
    · have sk : skip n = skip (⟨n.val,h⟩ : Fin d) + 1 := by
        change d + 1 - (n.val + 1) = d - (n.val + 1) + 1
        omega
      have eq : splitTree (.advance U) n = .advance (splitTree U ⟨n.val,h⟩) := by simp [splitTree,h]
      refine (commonFieldPath_congrV7 eq _ (spinEquiv U ⟨n.val,h⟩) ?_ i j).trans ?_
      · simp only [spinEquiv, h, dite_eq_left]
        first | rfl | exact HEq.trans (cast_heq _ _) (cast_heq _ _) | simp [eq_mpr_eq_cast]
      · simpa only [commonFieldPath, sk, doubleAdvance] using congrArg (.advance :: ·) (hU ⟨n.val,h⟩ i j)
    · have sk : skip n = 0 := by
        change d + 1 - (n.val + 1) = 0
        omega
      have eq : splitTree (.advance U) n = .advance (.advance U) := by simp [splitTree,h]
      refine (commonFieldPath_congrV7 eq _ (Equiv.refl _) ?_ i j).trans ?_
      · simp only [spinEquiv, h]
        first | rfl | exact HEq.trans (cast_heq _ _) (cast_heq _ _) | simp [eq_mpr_eq_cast]
      · simp only [commonFieldPath, sk, doubleAdvance, Equiv.refl_apply]

private theorem commonFieldPath_geometryV7 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (i j : SpinAddress T) :
    fieldNodeDepth T (commonFieldPath T i j) = some (observationCommonLevel T i j) ∧
      commonFieldPath T i j <+: terminalNode T i ∧
      commonFieldPath T i j <+: terminalNode T j := by
  induction T with
  | leaf => exact ⟨rfl, List.nil_prefix, List.nil_prefix⟩
  | advance U hU =>
    obtain ⟨h, hi, hj⟩ := hU i j
    exact ⟨h, List.cons_prefix_cons.mpr ⟨rfl,hi⟩, List.cons_prefix_cons.mpr ⟨rfl,hj⟩⟩
  | fork U V hU hV =>
    rcases i with i|i <;> rcases j with j|j
    · obtain ⟨h, hi, hj⟩ := hU i j
      exact ⟨h, List.cons_prefix_cons.mpr ⟨rfl,hi⟩, List.cons_prefix_cons.mpr ⟨rfl,hj⟩⟩
    · exact ⟨rfl, List.nil_prefix, List.nil_prefix⟩
    · exact ⟨rfl, List.nil_prefix, List.nil_prefix⟩
    · obtain ⟨h, hi, hj⟩ := hV i j
      exact ⟨h, List.cons_prefix_cons.mpr ⟨rfl,hi⟩, List.cons_prefix_cons.mpr ⟨rfl,hj⟩⟩

private theorem commonFieldPath_atVertexV7 {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    let p := commonFieldPath H.original.tree (H.original.labels i) (H.original.labels j)
    (H.contraction.point p).2 = H.skeleton.level (H.contraction.point p).1 := by
  intro p
  obtain ⟨hd, hi, hj⟩ := commonFieldPath_geometryV7 H.original.tree
    (H.original.labels i) (H.original.labels j)
  let d := observationCommonLevel H.original.tree (H.original.labels i) (H.original.labels j)
  have hp : fieldNodeDepth H.original.tree p = some d := hd
  let v := (H.contraction.point p).1
  have ancestor (l : Fin k) (h : p <+: terminalNode H.original.tree (H.original.labels l)) :
      onAncestry H.skeleton v (H.skeleton.terminal l) := by
    obtain ⟨s, h⟩ := h
    have hvalid := Marked.fieldNodeDepth_terminalNode H.original.tree (H.original.labels l)
    have hclimb := contractionAncestry H.contraction p s (h.symm ▸ hvalid)
    rwa [h, H.contraction.terminals] at hclimb
  have q_le : (H.contraction.point p).2 ≤ H.skeleton.level v := by
    rcases (H.contraction.location p d hp).1 with h | h
    · exact h.le
    · exact h.2.le
  apply le_antisymm q_le
  rw [(H.contraction.location p d hp).2]
  have hmeet := sameOriginalTerminal_of_contraction H.vertices k H.skeleton H.original ⟨H.contraction⟩ i j
  change H.original.level d = _ at hmeet
  rw [hmeet]
  unfold addressMeet
  dsimp only
  split_ifs
  · rw [min_self]
    change (H.skeleton.level v : ℝ) ≤ 1
    exact (H.skeleton.level v).property.2
  · change (H.skeleton.level v : ℝ) ≤ 1
    exact (H.skeleton.level v).property.2
  · change (H.skeleton.level v : ℝ) ≤ 1
    exact (H.skeleton.level v).property.2
  · let levelSet : Set ℝ := {r | ∃ b, onAncestry H.skeleton b (H.skeleton.terminal i) ∧
        onAncestry H.skeleton b (H.skeleton.terminal j) ∧ r = (H.skeleton.level b : ℝ)}
    have mem : (H.skeleton.level v : ℝ) ∈ levelSet :=
      ⟨v, ancestor i hi, ancestor j hj, rfl⟩
    have upper : BddAbove levelSet := by
      refine ⟨1, ?_⟩
      rintro r ⟨b, _, _, rfl⟩
      exact (H.skeleton.level b).property.2
    have lo : 0 ≤ sSup levelSet := (H.skeleton.level v).property.1.trans (le_csSup upper mem)
    have high : sSup levelSet ≤ 1 := by
      apply csSup_le ⟨_,mem⟩
      rintro r ⟨b, _, _, rfl⟩
      exact (H.skeleton.level b).property.2
    change (H.skeleton.level v : ℝ) ≤ (projIcc 0 1 (by norm_num) (sSup levelSet) : ℝ)
    rw [projIcc_of_mem _ (show sSup levelSet ∈ Icc (0 : ℝ) 1 from ⟨lo, high⟩)]
    exact le_csSup upper mem

theorem nativePromotion_testedVertexV7 {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (b : Fin k × Fin k) :
    (nativePromotion H a lo hi).after.testedVertex b = keep a.1 (H.testedVertex b) := by
  have h := exists_cut (d := H.original.depth) H.original.level (q := a.2)
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact lt_of_le_of_lt (show (0 : Level) ≤ _ from
      (H.skeleton.level _).property.1) lo)
  let n := h.choose
  let p := commonFieldPath H.original.tree (H.original.labels b.1) (H.original.labels b.2)
  change (contractedPoint H a n (commonFieldPath (splitTree H.original.tree n)
    (spinEquiv H.original.tree n (H.original.labels b.1))
    (spinEquiv H.original.tree n (H.original.labels b.2)))).1 =
      keep a.1 (H.contraction.point p).1
  rw [commonFieldPath_splitV7, contracted_old]
  change (point a.1 a.2 (H.contraction.point p)).1 = keep a.1 (H.contraction.point p).1
  have atVertex := commonFieldPath_atVertexV7 H b.1 b.2
  change (H.contraction.point p).2 = H.skeleton.level (H.contraction.point p).1 at atVertex
  have eq : H.contraction.point p = (_, H.skeleton.level (H.contraction.point p).1) :=
    Prod.ext rfl atVertex
  nth_rw 1 [eq]
  rw [point_vertex H.skeleton a.1 a.2 hi]

theorem nativePromotion_testedOriginV7 {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (b : Fin k × Fin k) :
    (nativePromotion H a lo hi).after.testedOrigin b = H.testedOrigin b := by
  let P := nativePromotion H a lo hi
  let old : HistoryMark H.vertices → Bool := fun m => decide (m.vertex = H.testedVertex b)
  let lifted : HistoryMark (H.vertices+1) → Bool :=
    fun m => decide (m.vertex = keep a.1 (H.testedVertex b))
  have pred : lifted ∘ carry a.1 = old := by
    funext m
    change decide (keep a.1 m.vertex = keep a.1 (H.testedVertex b)) =
      decide (m.vertex = H.testedVertex b)
    simp only [keep, Fin.succAbove_right_inj]
  have hfind : P.after.marks.find? (fun m => decide (m.vertex = P.after.testedVertex b)) =
      (H.marks.find? old).map (carry a.1) := by
    rw [show P.after.testedVertex b = keep a.1 (H.testedVertex b) from nativePromotion_testedVertexV7 H a lo hi b]
    change (H.marks.map (carry a.1)).find? lifted = _
    rw [List.find?_map, pred]
  change P.after.testedOrigin b = H.testedOrigin b
  dsimp only [HistoryTree.testedOrigin]
  rw [hfind]
  change _ = (match H.marks.find? old with
    | none => TestedOrigin.unmarked
    | some m => match m.rank with
      | some w => TestedOrigin.drawn m.name w
      | none => if m.name = 0 then TestedOrigin.earlier else TestedOrigin.later)
  cases H.marks.find? old <;> rfl

theorem nativePromotion_classTerm_eqV7 (D : Trial) (glue : RowPathCompositionStatement)
    (physicalRowLaw : AdmissibleRow (physicalRow D)) (clock : VarianceClockGeometry D)
    (scalarRowLaw : AdmissibleRow (responseScalarRow D)) (matchLaw : MatchLabelledAncestorLevelsStatement)
    {H : HistoryTree 4} (X : ConnectedSummand H) (a : TreeAddress X.history.vertices)
    (lo : X.history.skeleton.level (X.history.skeleton.parent a.1) < a.2)
    (hi : a.2 < X.history.skeleton.level a.1) (q : Level) (strict : Bool) (c : Fin 13) :
    reservedClassTermValueV6 D q strict c X = reservedClassTermValueV6 D q strict c
      (nativePromotedClassSummandV6 X a lo hi) := by
  apply nativePromotion_classTerm_eqV6 D glue physicalRowLaw clock scalarRowLaw matchLaw X a lo hi
  dsimp only [nativePromotedClassSummandV6]
  intro l r p
  simp only [nativePromotion_testedOriginV7]

end SKUpper.Subdivision
