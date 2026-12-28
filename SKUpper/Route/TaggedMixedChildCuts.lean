module
public import SKUpper.Route.TaggedMixedChildCurrent
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route
open TaggedDisconnectedV3

open private oldAndCurrentIntegral_congr from SKUpper.Assemblies.III.TaggedEarlierV3
open private children addressSplit through atVertex terminalAddr tagVertices tagProduct tagVertexWeight
    cutProduct_iff vertexWeight oneOn tagValue tag_old tag_fresh tag_separate tag_same tag_branch
    markedAt originalMark vertex_legal legal_choice_addr through_split through_child child_lt child_unique anc_levels anc_refl
    from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

def UniqueOriginalCut {k : ℕ} (H : HistoryTree k) (q : Fin (H.vertices+1)) : Prop :=
  (∃ m, H.marks.find? (fun m => decide (m.vertex = q)) = some m ∧ m.rank = none) ∧
  ∀ j, H.skeleton.level j = H.skeleton.level q →
    (∃ m, H.marks.find? (fun m => decide (m.vertex = j)) = some m ∧ m.rank = none) → j = q

def taggedAddressCut {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (a b : TreeAddress v) : Prop :=
  (onAncestry T q a.1 ∧ T.level q ≤ a.2) ∧
  (onAncestry T q b.1 ∧ T.level q ≤ b.2) ∧
  ¬∃ j ∈ taggedVertexChildren T q, onAncestry T j a.1 ∧ onAncestry T j b.1

def taggedCurrentMoveAtCut {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) : WithinMove H.vertices k → Prop
  | .oldPair i j _ => taggedAddressCut H.skeleton q (H.skeleton.terminal i,1) (H.skeleton.terminal j,1)
  | .oldFresh i b => taggedAddressCut H.skeleton q (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b)
  | .separate b c => taggedAddressCut H.skeleton q (choiceAddress D H.skeleton b) (choiceAddress D H.skeleton c)
  | .same b => choiceAddress D H.skeleton b = (q,H.skeleton.level q)
  | .branch _ _ => False

private theorem tagVertices_eq_of_unique {k : ℕ} {H : HistoryTree k}
    {q : Fin (H.vertices+1)} (hq : UniqueOriginalCut H q) :
    tagVertices H (H.skeleton.level q) = {q} := by
  ext j
  simp only [tagVertices, Finset.mem_filter, Finset.mem_univ, true_and, markedAt, Finset.mem_singleton]
  constructor
  · exact fun h => hq.2 j h.1 h.2
  · rintro rfl
    exact ⟨rfl,hq.1⟩

private theorem indicator_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then (1 : ℝ) else 0) = if Q then 1 else 0) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

private theorem originalTag_iff_of_indicator {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (s : Level) (P : Prop) [Decidable P]
    (h : tagValue s B = if P then 1 else 0) :
    atOriginalTag B.after (B.first,B.second) s ↔ P :=
  indicator_iff h

theorem taggedCurrentMoveAtCut_iff {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior)
    (v : WithinMove H.vertices k) (hv : legalWithinMove D H v) :
    let B := v.apply A
    atOriginalTag B.after (B.first,B.second) (H.skeleton.level q) ↔
      taggedCurrentMoveAtCut (D := D) H q v := by
  let T := H.skeleton
  let s := T.level q
  have hVertices : tagVertices H (H.skeleton.level q) = {q} := tagVertices_eq_of_unique hq
  have hTerminal (i : Fin k) : terminalAddr H i = (T.terminal i,1) :=
    Prod.ext rfl (T.ends i)
  have he (a b : TreeAddress H.vertices) (ha : legalAddress T a) (hb : legalAddress T b) :
      tagProduct H s a b = if taggedAddressCut T q a b then 1 else 0 := by
    change tagProduct H s a b = if addressSplit T q a b then 1 else 0
    change tagProduct H (H.skeleton.level q) a b = _
    simpa only [tagProduct,hVertices,Finset.sum_singleton] using cutProduct_iff T ha hb (q := q)
  have hAddr (a : AddressChoice H.vertices) (ha : legalChoice D T a) :
      legalAddress T (choiceAddress D T a) := legal_choice_addr ha
  cases v with
  | oldPair i j h =>
    apply originalTag_iff_of_indicator (A.oldPair i j h) (H.skeleton.level q)
      (taggedAddressCut T q (T.terminal i,1) (T.terminal j,1))
    refine (tag_old hGeom hs i j h).trans ?_
    simpa only [hTerminal] using
      (he (terminalAddr H i) (terminalAddr H j) (vertex_legal _ _) (vertex_legal _ _))
  | oldFresh i b =>
    apply originalTag_iff_of_indicator (A.oldFresh i b) (H.skeleton.level q)
      (taggedAddressCut T q (T.terminal i,1) (choiceAddress D T b))
    refine (tag_fresh hGeom hs i hv).trans ?_
    simpa only [hTerminal] using (he (terminalAddr H i) _ (vertex_legal _ _) (hAddr b hv))
  | separate b c =>
    apply originalTag_iff_of_indicator (A.separate b c) (H.skeleton.level q)
      (taggedAddressCut T q (choiceAddress D T b) (choiceAddress D T c))
    exact (tag_separate hGeom hs hv.1 hv.2).trans (he _ _ (hAddr b hv.1) (hAddr c hv.2))
  | same b =>
    apply originalTag_iff_of_indicator (A.same b) (H.skeleton.level q)
      (choiceAddress D T b = (q,T.level q))
    refine (tag_same hGeom hs hv).trans ?_
    simp only [tagVertexWeight,hVertices,Finset.sum_singleton,vertexWeight,oneOn,
      Set.indicator_apply,Set.mem_singleton_iff,atVertex]
    change (if choiceAddress D T b = (q,T.level q) then (1 : ℝ) else 0) =
      if choiceAddress D T b = (q,T.level q) then 1 else 0
    by_cases h : choiceAddress D T b = (q,T.level q) <;> simp [h]
  | branch b w =>
    apply originalTag_iff_of_indicator (A.branch b w) (H.skeleton.level q) False
    simpa only [ite_false] using tag_branch hGeom (H.skeleton.level q) hv.1 hv.2.1 hv.2.2

theorem taggedAddressCut_iff_child_placements {v k : ℕ} (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (a b : TreeAddress v)
    (ha : legalAddress T a) (hb : legalAddress T b) :
    taggedAddressCut T q a b ↔
      (a = (q,T.level q) ∧ b = (q,T.level q)) ∨
      (a = (q,T.level q) ∧ ∃ j ∈ taggedVertexChildren T q, onAncestry T j b.1) ∨
      (b = (q,T.level q) ∧ ∃ i ∈ taggedVertexChildren T q, onAncestry T i a.1) ∨
      (∃ i ∈ taggedVertexChildren T q, ∃ j ∈ taggedVertexChildren T q,
        i ≠ j ∧ onAncestry T i a.1 ∧ onAncestry T j b.1) := by
  have atQ : through T q (atVertex T q) := ⟨anc_refl T q, le_rfl⟩
  have noChild (j : Fin (v+1)) (hj : j ∈ children T q) :
      ¬onAncestry T j (atVertex T q).1 := fun he => (child_lt T hj).not_ge (anc_levels T he)
  change addressSplit T q a b ↔ _
  constructor
  · rintro ⟨hqa,hqb,hBoth⟩
    rcases through_split T ha hqa with eA | ⟨i,hi,hI⟩
    · rcases through_split T hb hqb with eB | ⟨j,hj,hJ⟩
      · exact Or.inl ⟨eA,eB⟩
      · exact Or.inr (Or.inl ⟨eA,j,hj,hJ⟩)
    · rcases through_split T hb hqb with eB | ⟨j,hj,hJ⟩
      · exact Or.inr (Or.inr (Or.inl ⟨eB,i,hi,hI⟩))
      · have ne : i ≠ j := fun h => hBoth ⟨i,hi,hI,h ▸ hJ⟩
        exact Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,ne,hI,hJ⟩))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,j,hj,hJ⟩ | ⟨rfl,i,hi,hI⟩ | ⟨i,hi,j,hj,ne,hI,hJ⟩)
    · exact ⟨atQ,atQ,fun ⟨i,hi,hI,_⟩ => noChild i hi hI⟩
    · exact ⟨atQ,(through_child T hb hj hJ).1,fun ⟨i,hi,hI,_⟩ => noChild i hi hI⟩
    · exact ⟨(through_child T ha hi hI).1,atQ,fun ⟨j,hj,_,hJ⟩ => noChild j hj hJ⟩
    · refine ⟨(through_child T ha hi hI).1,(through_child T hb hj hJ).1,?_⟩
      rintro ⟨l,hl,hA,hB⟩
      exact ne ((child_unique T hi hl hI hA).trans (child_unique T hl hj hB hJ))

theorem taggedFourthMoment_withinMove_eq_cutRows {D : Trial} {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q : Fin (H.vertices+1)) (hq : UniqueOriginalCut H q)
    (hs : H.skeleton.level q ∈ physicalInterior) :
    withinMoveIntegral (D := D) H
      (fun v => taggedSecondFourSpin D (v.apply A) i j (H.skeleton.level q)) =
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) H (fun v =>
        let B := v.apply A
        if taggedCurrentMoveAtCut (D := D) H q v then
          taggedScalarSpinMoment D B.after.original (fun σ =>
            (Paper.spinSign (σ (B.keep.spin i) 0) * Paper.spinSign (σ (B.keep.spin j) 0)) *
            (Paper.spinSign (σ B.first 0) * Paper.spinSign (σ B.second 0))) else 0) := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  rw [taggedFourthMoment_withinMove_eq_current A hGeom hk]
  apply oldAndCurrentIntegral_congr H hk
  intro v hv
  have hv' : legalWithinMove D H v := by
    cases v <;> first | exact hv | exact False.elim hv
  unfold taggedSecondFourSpin
  dsimp only
  have hMask : atOriginalTag (v.apply A).after ((v.apply A).first,(v.apply A).second)
      (H.skeleton.level q) ↔ taggedCurrentMoveAtCut (D := D) H q v :=
    taggedCurrentMoveAtCut_iff A hGeom q hq hs v hv'
  rw [hMask]

end SKUpper.Route
