module
public import SX.Long.Statements.ExteriorTwig
import SpineTrim
import KSpineOutsideTrim
import HeatPairTrialMarginal
import UPhysicalMomentCS
import UNearMaskReceipts
import HeatGridLabels

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Thermal
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.LongTwig
open SKSharp.Long.Exterior

private theorem arm_labels {p : Level} {a b : LongTwig.X} {V : LongTwig.Tree}
    (hV : Arm p a b V) : V.labels = b ::ₘ a ::ₘ 0 := by
  rcases hV with rfl | ⟨r, _, rfl⟩
  · rfl
  · show (a ::ₘ 0) + ((b ::ₘ 0) + 0) = b ::ₘ a ::ₘ 0
    rw [add_zero, Multiset.cons_add, zero_add, Multiset.cons_swap]

private theorem arm_ordered {p : Level} {a b : LongTwig.X} {V : LongTwig.Tree}
    (hV : Arm p a b V) : Deletion.Ordered p V := by
  rcases hV with rfl | ⟨r, hr, rfl⟩
  · trivial
  · exact ⟨hr.le, trivial, trivial, trivial⟩

private theorem arm_trim {p : Level} {a b : LongTwig.X} {V : LongTwig.Tree}
    (hV : Arm p a b V) (keep : LongTwig.X → Prop) (hb : keep b) (ha : ¬ keep a) :
    V.trimKeep keep = some (CompactTree.twig b) := by
  rcases hV with rfl | ⟨r, hr, rfl⟩
  · simp [leaf, CompactTree.trimKeep, hb, Multiset.filter_singleton, ha, CompactTree.twig]
  · simp [CompactTree.branchAt, CompactTree.trimKeep, CompactForest.trimKeep,
      hb, ha, CompactTree.twig]

private theorem leaf_trim_none (a b : LongTwig.X) (keep : LongTwig.X → Prop)
    (hb : ¬ keep b) (ha : ¬ keep a) : (leaf a b).trimKeep keep = none :=
  CompactTree.trimKeep_eq_none_of_none_kept keep _ (by
    intro x hx
    simp only [leaf, CompactTree.labels, Multiset.mem_cons, Multiset.notMem_zero,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact hb
    · exact ha)

private theorem ordered_of_before {q : Level} {U : LongTwig.Tree} (ho : U.orderedForks)
    (hb : Before q U) : Deletion.Ordered q U := by
  cases U with
  | leaf A => trivial
  | fork r cs => exact ⟨(hb r cs rfl).le, (Deletion.from_strict ho).2⟩

private abbrev oName (u : Choice) : LongTwig.X := .inl (side (!u.1))

private theorem pack_ordered (p q : Level) (u : Choice) (U V W : LongTwig.Tree)
    (hU : Deletion.Ordered q U) (hqp : q ≤ p) (hV : Deletion.Ordered p V)
    (hW : Deletion.Ordered p W) : Deletion.Ordered 0 (pack p q u U V W) := by
  obtain ⟨c, h, e, g⟩ := u
  have h0 : (0 : Level) ≤ q := q.property.1
  cases c <;> cases h <;>
    exact ⟨h0, by first | exact hU | trivial, by first | exact hU | trivial,
      ⟨hqp, by first | exact hV | exact hW, by first | exact hW | exact hV, trivial⟩, trivial⟩

private theorem pack_labels (p q : Level) (u : Choice) (U V W : LongTwig.Tree) :
    (pack p q u U V W).labels = oName u ::ₘ (U.labels + (V.labels + W.labels)) := by
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h
  · show U.labels + ((_ ::ₘ 0) + ((V.labels + (W.labels + 0)) + 0)) = _
    simp only [add_zero, Multiset.cons_add, zero_add, Multiset.add_cons]
    rfl
  · show U.labels + ((_ ::ₘ 0) + ((W.labels + (V.labels + 0)) + 0)) = _
    simp only [add_zero, Multiset.cons_add, zero_add, Multiset.add_cons, add_comm W.labels]
    rfl
  · show (_ ::ₘ 0) + (U.labels + ((V.labels + (W.labels + 0)) + 0)) = _
    simp only [add_zero, Multiset.cons_add, zero_add]
    rfl
  · show (_ ::ₘ 0) + (U.labels + ((W.labels + (V.labels + 0)) + 0)) = _
    simp only [add_zero, Multiset.cons_add, zero_add, add_comm W.labels]
    rfl

private theorem fork3_sep (x y : LongTwig.X) (q p : Level) (C D A B : LongTwig.Tree)
    (hC : ¬(x ∈ C.labels ∧ y ∈ C.labels)) (hD : ¬(x ∈ D.labels ∧ y ∈ D.labels))
    (hP : ¬(x ∈ A.labels + (B.labels + 0) ∧ y ∈ A.labels + (B.labels + 0))) :
    ¬ (CompactTree.fork q (.cons C (.cons D (.cons (.fork p (.cons A (.cons B .nil))) .nil)))).shareLeaf
        x y ∧
      (CompactTree.fork q (.cons C (.cons D (.cons (.fork p (.cons A (.cons B .nil))) .nil)))).sharedLevel
        x y = q := by
  have hP' : ¬(x ∈ (CompactTree.fork p (.cons A (.cons B .nil))).labels ∧
      y ∈ (CompactTree.fork p (.cons A (.cons B .nil))).labels) := hP
  constructor
  · intro hs
    rcases hs with h | h | h | h
    · exact hC (GridTree.shareLeaf_names x y C h)
    · exact hD (GridTree.shareLeaf_names x y D h)
    · exact hP' (GridTree.shareLeaf_names x y _ h)
    · exact h
  · show CompactTree.sharedLevelForest x y q _ = q
    simp only [CompactTree.sharedLevelForest, hC, hD, hP', ↓reduceIte]

private theorem pack_sep (x y : LongTwig.X) (p q : Level) (u : Choice) (U V W : LongTwig.Tree)
    (hU : ¬(x ∈ U.labels ∧ y ∈ U.labels)) (hO : ¬(x = oName u ∧ y = oName u))
    (hVW : ¬(x ∈ V.labels + W.labels ∧ y ∈ V.labels + W.labels)) :
    ¬ (pack p q u U V W).shareLeaf x y ∧ (pack p q u U V W).sharedLevel x y = q := by
  obtain ⟨c, h, e, g⟩ := u
  have hO' : ¬(x ∈ (CompactTree.twig (oName (c, h, e, g))).labels ∧
      y ∈ (CompactTree.twig (oName (c, h, e, g))).labels) := by
    simpa [CompactTree.twig, CompactTree.labels] using hO
  have hVW' : ¬(x ∈ V.labels + (W.labels + 0) ∧ y ∈ V.labels + (W.labels + 0)) := by
    simpa only [add_zero] using hVW
  have hWV' : ¬(x ∈ W.labels + (V.labels + 0) ∧ y ∈ W.labels + (V.labels + 0)) := by
    simpa only [add_zero, add_comm W.labels] using hVW
  cases c <;> cases h
  · exact fork3_sep x y q p U _ V W hU hO' hVW'
  · exact fork3_sep x y q p U _ W V hU hO' hWV'
  · exact fork3_sep x y q p _ U V W hO' hU hVW'
  · exact fork3_sep x y q p _ U W V hO' hU hWV'

private theorem pack_trim_congr (keep : LongTwig.X → Prop) (p q : Level) (u : Choice)
    {U U' V V' W W' : LongTwig.Tree} (hU : U.trimKeep keep = U'.trimKeep keep)
    (hV : V.trimKeep keep = V'.trimKeep keep) (hW : W.trimKeep keep = W'.trimKeep keep) :
    (pack p q u U V W).trimKeep keep = (pack p q u U' V' W').trimKeep keep := by
  have e1 : ∀ (t t' : LongTwig.Tree) (ts : CompactForest LongTwig.X),
      t.trimKeep keep = t'.trimKeep keep →
      CompactForest.trimKeep keep (.cons t ts) = CompactForest.trimKeep keep (.cons t' ts) := by
    intro t t' ts h
    rw [CompactForest.trimKeep, CompactForest.trimKeep, h]
  have e2 : ∀ (t : LongTwig.Tree) (ts ts' : CompactForest LongTwig.X),
      CompactForest.trimKeep keep ts = CompactForest.trimKeep keep ts' →
      CompactForest.trimKeep keep (.cons t ts) = CompactForest.trimKeep keep (.cons t ts') := by
    intro t ts ts' h
    rw [CompactForest.trimKeep, CompactForest.trimKeep, h]
  have e3 : ∀ (r : Level) (cs cs' : CompactForest LongTwig.X),
      CompactForest.trimKeep keep cs = CompactForest.trimKeep keep cs' →
      (CompactTree.fork r cs).trimKeep keep = (CompactTree.fork r cs').trimKeep keep := by
    intro r cs cs' h
    simp only [CompactTree.trimKeep, h]
  have hP : ∀ A A' B B' : LongTwig.Tree, A.trimKeep keep = A'.trimKeep keep →
      B.trimKeep keep = B'.trimKeep keep →
      (CompactTree.fork p (.cons A (.cons B .nil))).trimKeep keep =
        (CompactTree.fork p (.cons A' (.cons B' .nil))).trimKeep keep := by
    intro A A' B B' hA hB
    exact e3 _ _ _ ((e1 _ _ _ hA).trans (e2 _ _ _ (e1 _ _ _ hB)))
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h
  · exact e3 _ _ _ ((e1 _ _ _ hU).trans (e2 _ _ _ (e2 _ _ _ (e1 _ _ _ (hP _ _ _ _ hV hW)))))
  · exact e3 _ _ _ ((e1 _ _ _ hU).trans (e2 _ _ _ (e2 _ _ _ (e1 _ _ _ (hP _ _ _ _ hW hV)))))
  · exact e3 _ _ _ (e2 _ _ _ ((e1 _ _ _ hU).trans (e2 _ _ _ (e1 _ _ _ (hP _ _ _ _ hV hW)))))
  · exact e3 _ _ _ (e2 _ _ _ ((e1 _ _ _ hU).trans (e2 _ _ _ (e1 _ _ _ (hP _ _ _ _ hW hV)))))

private theorem twig_trim_none (keep : LongTwig.X → Prop) (x : LongTwig.X) (hx : ¬ keep x) :
    (CompactTree.twig x).trimKeep keep = none :=
  CompactTree.trimKeep_eq_none_of_none_kept keep _ (by
    intro y hy
    simp only [CompactTree.twig, CompactTree.labels, Multiset.mem_cons, Multiset.notMem_zero,
      or_false] at hy
    exact hy ▸ hx)

private theorem pack_trim_pair (keep : LongTwig.X → Prop) (p q : Level) (u : Choice)
    {U V W : LongTwig.Tree} {a b : LongTwig.X}
    (hU : U.trimKeep keep = some (CompactTree.twig a))
    (hO : ¬ keep (oName u))
    (hVW : (V.trimKeep keep = some (CompactTree.twig b) ∧ W.trimKeep keep = none) ∨
      (V.trimKeep keep = none ∧ W.trimKeep keep = some (CompactTree.twig b))) :
    (pack p q u U V W).trimKeep keep =
      some (.fork q (.cons (CompactTree.twig a) (.cons (CompactTree.twig b) .nil))) := by
  obtain ⟨c, h, e, g⟩ := u
  rcases hVW with ⟨hV, hW⟩ | ⟨hV, hW⟩ <;> cases c <;> cases h
  all_goals first
    | (have hT : (CompactTree.twig (.inl (side true) : LongTwig.X)).trimKeep keep = none :=
          twig_trim_none keep _ hO
       simp only [pack, CompactTree.trimKeep, CompactForest.trimKeep, hU, hV, hW, hT,
         Bool.false_eq_true, ↓reduceIte])
    | (have hT : (CompactTree.twig (.inl (side false) : LongTwig.X)).trimKeep keep = none :=
          twig_trim_none keep _ hO
       simp only [pack, CompactTree.trimKeep, CompactForest.trimKeep, hU, hV, hW, hT,
         Bool.false_eq_true, ↓reduceIte])

private def six (f : Panel) : Finset LongTwig.X :=
  {.inl (side false), .inl (side true), mark f.i false, mark f.i true, mark f.j false,
    mark f.j true}

private noncomputable def phys (d : Row) (f : Panel) (q : Level) (w : LongTwig.X → Configuration d.D.N) : ℝ :=
  LongTwig.seed d.D d.H q (old w) *((atPair f.i w - expectedSelfOverlap d.D q) *
    (atPair f.j w - expectedSelfOverlap d.D q))

private theorem phys_local (d : Row) (f : Panel) (q : Level)
    (w w' : LongTwig.X → Configuration d.D.N) (h : ∀ x ∈ six f, w x = w' x) :
    phys d f q w = phys d f q w' := by
  unfold phys LongTwig.seed atPair
  simp only [old]
  rw [h _ (by simp [six]), h _ (by simp [six]), h _ (by simp [six]), h _ (by simp [six]),
    h _ (by simp [six]), h _ (by simp [six])]

private theorem pm_eq (d : Row) (f : Panel) (q : Level) (T : LongTwig.Tree)
    (hi : ¬ T.shareLeaf (mark f.i false) (mark f.i true) ∧
      T.sharedLevel (mark f.i false) (mark f.i true) = q)
    (hj : ¬ T.shareLeaf (mark f.j false) (mark f.j true) ∧
      T.sharedLevel (mark f.j false) (mark f.j true) = q) :
    productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j} T =
      T.namedEval (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s (phys d f q) := by
  unfold productMoment
  congr 1
  funext w
  rw [Finset.prod_pair f.ne]
  simp only [markedFluctuation, hi.1, hi.2, hj.1, hj.2, ↓reduceIte, phys]

private theorem U_nodup (f : Panel) (u : Choice) (U : LongTwig.Tree)
    (hUl : U.labels = cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0) : U.labels.Nodup := by
  have hne := f.ne
  rw [hUl]
  simp [cName, xName, yName, mark, side, hne]

private theorem pack_nodup (f : Panel) (p q : Level) (u : Choice) (U V W : LongTwig.Tree)
    (hUl : U.labels = cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)
    (hV : Arm p (hName u) (xMate f u) V) (hW : Arm p (kName u) (yMate f u) W) :
    (pack p q u U V W).labels.Nodup := by
  have hne := f.ne
  rw [pack_labels, hUl, arm_labels hV, arm_labels hW]
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;> cases e <;> cases g <;>
    simp [oName, cName, xName, yName, hName, kName, xMate, yMate, mark, side, current, hne,
      Ne.symm hne]

private theorem pack_mem (f : Panel) (p q : Level) (u : Choice) (U V W : LongTwig.Tree)
    (hUl : U.labels = cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)
    (hV : Arm p (hName u) (xMate f u) V) (hW : Arm p (kName u) (yMate f u) W) :
    ∀ x ∈ six f, x ∈ (pack p q u U V W).labels := by
  intro x hx
  rw [pack_labels, hUl, arm_labels hV, arm_labels hW]
  obtain ⟨c, h, e, g⟩ := u
  simp only [six, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> cases e <;> cases g <;>
    simp [oName, cName, xName, yName, xMate, yMate]

private theorem pack_sep_i (f : Panel) (p q : Level) (u : Choice) (U V W : LongTwig.Tree)
    (hUl : U.labels = cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)
    (hV : Arm p (hName u) (xMate f u) V) (hW : Arm p (kName u) (yMate f u) W) :
    ¬ (pack p q u U V W).shareLeaf (mark f.i false) (mark f.i true) ∧
      (pack p q u U V W).sharedLevel (mark f.i false) (mark f.i true) = q := by
  have hne := f.ne
  apply pack_sep
  · rw [hUl]
    obtain ⟨c, h, e, g⟩ := u
    cases e <;> simp [cName, xName, yName, mark, hne]
  · simp [oName, mark]
  · rw [arm_labels hV, arm_labels hW]
    obtain ⟨c, h, e, g⟩ := u
    cases e <;> simp [hName, kName, xMate, yMate, mark, hne]

private theorem pack_sep_j (f : Panel) (p q : Level) (u : Choice) (U V W : LongTwig.Tree)
    (hUl : U.labels = cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)
    (hV : Arm p (hName u) (xMate f u) V) (hW : Arm p (kName u) (yMate f u) W) :
    ¬ (pack p q u U V W).shareLeaf (mark f.j false) (mark f.j true) ∧
      (pack p q u U V W).sharedLevel (mark f.j false) (mark f.j true) = q := by
  have hne := f.ne
  apply pack_sep
  · rw [hUl]
    obtain ⟨c, h, e, g⟩ := u
    cases g <;> simp [cName, xName, yName, mark, Ne.symm hne]
  · simp [oName, mark]
  · rw [arm_labels hV, arm_labels hW]
    obtain ⟨c, h, e, g⟩ := u
    cases g <;> simp [hName, kName, xMate, yMate, mark, Ne.symm hne]

private theorem part_one (d : Row) (f : Panel) (u : Choice) (p q : Level) (hqp : q ≤ p)
    (U : LongTwig.Tree) (hL : Legal f u q U) (V W : LongTwig.Tree)
    (hV : Arm p (hName u) (xMate f u) V) (hW : Arm p (kName u) (yMate f u) W) :
    productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j} (pack p q u U V W) =
      productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j}
        (pack p q u U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u))) := by
  have hV0 : Arm p (hName u) (xMate f u) (leaf (hName u) (xMate f u)) := Or.inl rfl
  have hW0 : Arm p (kName u) (yMate f u) (leaf (kName u) (yMate f u)) := Or.inl rfl
  have hUl := hL.2.2.2
  have hUo := ordered_of_before hL.1 hL.2.1
  rw [pm_eq d f q _ (pack_sep_i f p q u U V W hUl hV hW) (pack_sep_j f p q u U V W hUl hV hW),
    pm_eq d f q _ (pack_sep_i f p q u U _ _ hUl hV0 hW0) (pack_sep_j f p q u U _ _ hUl hV0 hW0)]
  let keep : LongTwig.X → Prop := fun x => x ∈ six f
  have hxM : keep (xMate f u) := by
    obtain ⟨c, h, e, g⟩ := u
    cases e <;> simp [keep, six, xMate]
  have hyM : keep (yMate f u) := by
    obtain ⟨c, h, e, g⟩ := u
    cases g <;> simp [keep, six, yMate]
  have hhN : ¬ keep (hName u) := by
    simp [keep, six, hName, current, side, mark]
  have hkN : ¬ keep (kName u) := by
    simp [keep, six, kName, current, side, mark]
  have htr : (pack p q u U V W).trimKeep keep =
      (pack p q u U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u))).trimKeep keep :=
    pack_trim_congr keep p q u rfl
      ((arm_trim hV keep hxM hhN).trans (arm_trim hV0 keep hxM hhN).symm)
      ((arm_trim hW keep hyM hkN).trans (arm_trim hW0 keep hyM hkN).symm)
  have hmem0 := pack_mem f p q u U _ _ hUl hV0 hW0
  obtain ⟨T', hT'⟩ : ∃ T', (pack p q u U (leaf (hName u) (xMate f u))
      (leaf (kName u) (yMate f u))).trimKeep keep = some T' := by
    cases hc : (pack p q u U (leaf (hName u) (xMate f u))
        (leaf (kName u) (yMate f u))).trimKeep keep with
    | none =>
      exfalso
      have h0 := CompactTree.trimKeep_none_label_filter keep _ hc
      have hx : mark f.i false ∈ six f := by simp [six]
      exact ((@Multiset.filter_eq_nil _ keep (fun _ => Classical.propDecidable _) _).mp h0) _
        (hmem0 _ hx) hx
    | some T' => exact ⟨T', rfl⟩
  rw [CompactTree.eval_trim (M := six f) _ _ _
      (Sites.forward 0 _ (pack_ordered p q u U V W hUo hqp (arm_ordered hV) (arm_ordered hW)))
      (pack_nodup f p q u U V W hUl hV hW) (pack_mem f p q u U V W hUl hV hW)
      (htr.trans hT') (phys d f q) (phys_local d f q),
    CompactTree.eval_trim (M := six f) _ _ _
      (Sites.forward 0 _ (pack_ordered p q u U _ _ hUo hqp (arm_ordered hV0) (arm_ordered hW0)))
      (pack_nodup f p q u U _ _ hUl hV0 hW0) hmem0 hT' (phys d f q) (phys_local d f q)]

private theorem namedEval_eq_namedTrialEndpoint' {X : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree X) (ho : T.orderedForks) (M : Finset X) {x y : X}
    (hx : x ∈ M) (hy : y ∈ M) (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => F (w x, w y)) =
      Spine.namedTrialEndpoint D ht M (fun a => F (readAssignment a x, readAssignment a y)) T := by
  unfold CompactTree.namedEval Spine.namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)),
    CompactShape.mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx, read_mem _ hy]

private theorem pair_eval (d : Row) (hν : ∀ q, freeMeasure d.D {q} = 0) (q : Level) (k : ℕ)
    (a b : LongTwig.X)
    (hab : (a = mark k false ∧ b = mark k true) ∨ (a = mark k true ∧ b = mark k false)) :
    (CompactTree.fork q (.cons (CompactTree.twig a) (.cons (CompactTree.twig b) .nil))).namedEval
      (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (fun w => (atPair k w - expectedSelfOverlap d.D q) ^ 2) = replicaVariance d.D q := by
  let T : LongTwig.Tree :=
    CompactTree.fork q (.cons (CompactTree.twig a) (.cons (CompactTree.twig b) .nil))
  let x : LongTwig.X := mark k false
  let y : LongTwig.X := mark k true
  have hxy : x ≠ y := mark_distinct k
  have ho : T.orderedForks := by
    refine ⟨fun _ _ h => ?_, trivial, fun _ _ h => ?_, trivial, trivial⟩ <;> cases h
  have hl : T.labels = a ::ₘ b ::ₘ 0 := by
    show (a ::ₘ 0) + ((b ::ₘ 0) + 0) = a ::ₘ b ::ₘ 0
    rw [add_zero, Multiset.cons_add, zero_add]
  have hd : T.labels.Nodup := by
    rw [hl]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mark]
  have hx : x ∈ T.labels := by
    rw [hl]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [x]
  have hy : y ∈ T.labels := by
    rw [hl]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [y]
  have hS : ¬ T.shareLeaf x y := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
      exact hxy (h1.trans h2.symm)
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
      exact hxy (h1.trans h2.symm)
    · exact h
  have hlev : T.sharedLevel x y = q := by
    have h1 : ¬(x ∈ (CompactTree.twig a).labels ∧ y ∈ (CompactTree.twig a).labels) := by
      rintro ⟨h1, h2⟩
      simp only [CompactTree.twig, CompactTree.labels, Multiset.mem_cons, Multiset.notMem_zero,
        or_false] at h1 h2
      exact hxy (h1.trans h2.symm)
    have h2 : ¬(x ∈ (CompactTree.twig b).labels ∧ y ∈ (CompactTree.twig b).labels) := by
      rintro ⟨h1, h2⟩
      simp only [CompactTree.twig, CompactTree.labels, Multiset.mem_cons, Multiset.notMem_zero,
        or_false] at h1 h2
      exact hxy (h1.trans h2.symm)
    show CompactTree.sharedLevelForest x y q _ = q
    simp only [CompactTree.sharedLevelForest, h1, h2, ↓reduceIte]
  let F : SKSharp.Path.PairSpin d.D → ℝ :=
    fun ω => (overlap d.D.N ω.1 ω.2 - expectedSelfOverlap d.D q) ^ 2
  have h2 := Spine.trialNamedEndpoint_pair d.D d.hm d.size d.ht d.hc hν T ho hd hxy hx hy hS F
  rw [hlev, replica_centered_square d.D d.ht.1 q] at h2
  refine (namedEval_eq_namedTrialEndpoint' d.D d.ht.1 T ho _ ?_ ?_ F).trans h2
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr rfl

private theorem sq_eval (d : Row) (hν : ∀ q, freeMeasure d.D {q} = 0) (q : Level) (k : ℕ)
    (T : LongTwig.Tree) (hT : Deletion.Ordered 0 T) (hn : T.labels.Nodup)
    (hM : mark k false ∈ T.labels ∧ mark k true ∈ T.labels) (a b : LongTwig.X)
    (hab : (a = mark k false ∧ b = mark k true) ∨ (a = mark k true ∧ b = mark k false))
    (htr : T.trimKeep (fun x => x ∈ ({mark k false, mark k true} : Finset LongTwig.X)) =
      some (.fork q (.cons (CompactTree.twig a) (.cons (CompactTree.twig b) .nil)))) :
    T.namedEval (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (fun w => (atPair k w - expectedSelfOverlap d.D q) ^ 2) = replicaVariance d.D q := by
  rw [CompactTree.eval_trim (M := {mark k false, mark k true}) _ _ _ (Sites.forward 0 _ hT) hn
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hM.1
      · exact hM.2) htr]
  · exact pair_eval d hν q k a b hab
  · intro w w' h
    unfold atPair
    rw [h _ (by simp), h _ (by simp)]

private theorem bound (d : Row) (hH : 0 ≤ d.H) (f : Panel) (q : Level) (T : LongTwig.Tree)
    (hi : T.namedEval (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (fun w => (atPair f.i w - expectedSelfOverlap d.D q) ^ 2) = replicaVariance d.D q)
    (hj : T.namedEval (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (fun w => (atPair f.j w - expectedSelfOverlap d.D q) ^ 2) = replicaVariance d.D q) :
    |T.namedEval (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s (phys d f q)| ≤
      2 * d.H * replicaVariance d.D q := by
  unfold CompactTree.namedEval at hi hj ⊢
  dsimp only at hi hj ⊢
  let _ := CompactShape.outcomeSingleton (S := Configuration d.D.N) (CompactShape.shapeOf T).1
  have : IsProbabilityMeasure (CompactShape.spinLaw (trialCompleted d.D d.ht.1) d.D.profile.val
      d.D.s (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2) :=
    CompactShape.spinLaw_probability _ _ _ _ _
  have hpt : ∀ σ, |phys d f q ((CompactShape.shapeOf T).1.readName σ)| ≤
      d.H * ((atPair f.i ((CompactShape.shapeOf T).1.readName σ) - expectedSelfOverlap d.D q) ^ 2 +
        (atPair f.j ((CompactShape.shapeOf T).1.readName σ) - expectedSelfOverlap d.D q) ^ 2) := by
    intro σ
    set A := atPair f.i ((CompactShape.shapeOf T).1.readName σ) - expectedSelfOverlap d.D q
    set B := atPair f.j ((CompactShape.shapeOf T).1.readName σ) - expectedSelfOverlap d.D q
    have hG := UpperFlank.centeredPairClipAt_bound d.D hH q
      ((CompactShape.shapeOf T).1.readName σ (.inl (side false))) ((CompactShape.shapeOf T).1.readName σ (.inl (side true)))
    have hAB : |A * B| ≤ (A ^ 2 + B ^ 2) / 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (A + B)], by nlinarith [sq_nonneg (A - B)]⟩
    show |LongTwig.seed d.D d.H q (old ((CompactShape.shapeOf T).1.readName σ)) * (A * B)| ≤ _
    rw [abs_mul]
    calc _ ≤ (2 * d.H) * ((A ^ 2 + B ^ 2) / 2) :=
          mul_le_mul hG hAB (abs_nonneg _) (by linarith)
      _ = _ := by ring
  calc _ ≤ ∫ σ, |phys d f q ((CompactShape.shapeOf T).1.readName σ)| ∂_ := abs_integral_le_integral_abs
    _ ≤ ∫ σ, d.H * ((atPair f.i ((CompactShape.shapeOf T).1.readName σ) - expectedSelfOverlap d.D q) ^ 2 +
        (atPair f.j ((CompactShape.shapeOf T).1.readName σ) - expectedSelfOverlap d.D q) ^ 2) ∂_ :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = 2 * d.H * replicaVariance d.D q := by
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite, hi, hj]
      ring

private theorem part_two (d : Row) (hH : 0 ≤ d.H) (hν : ∀ q, freeMeasure d.D {q} = 0)
    (f : Panel) (u : Choice) (p q : Level) (hqp : q ≤ p) (U : LongTwig.Tree)
    (hL : Legal f u q U) :
    |productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j}
        (pack p q u U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u)))| ≤
      2 * d.H * replicaVariance d.D q := by
  have hV0 : Arm p (hName u) (xMate f u) (leaf (hName u) (xMate f u)) := Or.inl rfl
  have hW0 : Arm p (kName u) (yMate f u) (leaf (kName u) (yMate f u)) := Or.inl rfl
  have hUl := hL.2.2.2
  have hUo := ordered_of_before hL.1 hL.2.1
  have hne := f.ne
  have hT := pack_ordered p q u U _ _ hUo hqp (arm_ordered hV0) (arm_ordered hW0)
  have hn := pack_nodup f p q u U _ _ hUl hV0 hW0
  have hmem := pack_mem f p q u U _ _ hUl hV0 hW0
  have hUn := U_nodup f u U hUl
  have hxU : xName f u ∈ U.labels := by rw [hUl]; simp
  have hyU : yName f u ∈ U.labels := by rw [hUl]; simp
  rw [pm_eq d f q _ (pack_sep_i f p q u U _ _ hUl hV0 hW0) (pack_sep_j f p q u U _ _ hUl hV0 hW0)]
  apply bound d hH f q
  · let keep : LongTwig.X → Prop := fun x => x ∈ ({mark f.i false, mark f.i true} : Finset LongTwig.X)
    have hk : ∀ z ∈ U.labels, keep z ↔ z = xName f u := by
      intro z hz
      rw [hUl] at hz
      obtain ⟨c, h, e, g⟩ := u
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> cases e <;>
        simp [keep, cName, xName, yName, mark, Ne.symm hne]
    refine sq_eval d hν q f.i _ hT hn ⟨hmem _ (by simp [six]), hmem _ (by simp [six])⟩
      (xName f u) (xMate f u) ?_ ?_
    · obtain ⟨c, h, e, g⟩ := u
      cases e <;> simp [xName, xMate]
    · have k1 : keep (xMate f u) := by
        obtain ⟨c, h, e, g⟩ := u
        cases e <;> simp [keep, xMate]
      have k2 : ¬ keep (hName u) := by simp [keep, hName, mark]
      have k3 : ¬ keep (yMate f u) := by
        intro h
        simp only [keep, Finset.mem_insert, Finset.mem_singleton, yMate, mark, Sum.inr.injEq,
          Prod.mk.injEq] at h
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hne h.symm
      have k4 : ¬ keep (kName u) := by simp [keep, kName, mark]
      exact pack_trim_pair keep p q u
        (CompactTree.trimKeep_one_selected U hL.1 hUn _ hxU keep hk) (by simp [keep, oName, mark])
        (Or.inl ⟨arm_trim hV0 keep k1 k2, leaf_trim_none _ _ keep k3 k4⟩)
  · let keep : LongTwig.X → Prop := fun x => x ∈ ({mark f.j false, mark f.j true} : Finset LongTwig.X)
    have hk : ∀ z ∈ U.labels, keep z ↔ z = yName f u := by
      intro z hz
      rw [hUl] at hz
      obtain ⟨c, h, e, g⟩ := u
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> cases g <;> simp [keep, cName, xName, yName, mark, hne]
    refine sq_eval d hν q f.j _ hT hn ⟨hmem _ (by simp [six]), hmem _ (by simp [six])⟩
      (yName f u) (yMate f u) ?_ ?_
    · obtain ⟨c, h, e, g⟩ := u
      cases g <;> simp [yName, yMate]
    · have k1 : keep (yMate f u) := by
        obtain ⟨c, h, e, g⟩ := u
        cases g <;> simp [keep, yMate]
      have k2 : ¬ keep (kName u) := by simp [keep, kName, mark]
      have k3 : ¬ keep (xMate f u) := by
        intro h
        simp only [keep, Finset.mem_insert, Finset.mem_singleton, xMate, mark, Sum.inr.injEq,
          Prod.mk.injEq] at h
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hne h
      have k4 : ¬ keep (hName u) := by simp [keep, hName, mark]
      exact pack_trim_pair keep p q u
        (CompactTree.trimKeep_one_selected U hL.1 hUn _ hyU keep hk) (by simp [keep, oName, mark])
        (Or.inr ⟨leaf_trim_none _ _ keep k3 k4, arm_trim hW0 keep k1 k2⟩)

private theorem main (d : Row) (hH : 0 ≤ d.H) (hν : ∀ q, freeMeasure d.D {q} = 0)
    (f : Panel) (u : Choice) (p q : Level) (hqp : q ≤ p) :
    ∀ U, Legal f u q U →
      (∀ V W, Arm p (hName u) (xMate f u) V → Arm p (kName u) (yMate f u) W →
        productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j} (pack p q u U V W) =
          productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j}
            (pack p q u U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u)))) ∧
      |productMoment d.D d.ht.1 (LongTwig.seed d.D d.H q) {f.i, f.j}
          (pack p q u U (leaf (hName u) (xMate f u)) (leaf (kName u) (yMate f u)))| ≤
        2 * d.H * replicaVariance d.D q :=
  fun U hL => ⟨fun V W hV hW => part_one d f u p q hqp U hL V W hV hW,
    part_two d hH hν f u p q hqp U hL⟩

public theorem ExteriorTwigPhysical : SKSharp.Long.Exterior.TwigPhysicalStatement := by
  intro d t hd f u z hz
  have hH : 0 ≤ d.H := hd.scale.pos.2.2.1.le
  have hν : ∀ q, freeMeasure d.D {q} = 0 := actualFree_atomless d.geo.clock d.geo.mass
  have hqp : z.2 ≤ z.1 := hz.1.2.1.le
  exact ⟨main d hH hν f u z.1 z.2 hqp, main d hH hν f u (diag z).1 (diag z).2 le_rfl⟩

end SKSharp.Long.Proofs
