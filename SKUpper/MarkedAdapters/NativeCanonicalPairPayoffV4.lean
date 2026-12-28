module
public import SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
public import SKUpper.MarkedAdapters.RoundedRankLawV4
public import SKUpper.Marked.GenealogyRankMarks
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import SKUpper.Joint.MarkedAddresses
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper Set

set_option maxHeartbeats 1200000

namespace SKUpper.Marked

open SourceConstruction
open private AppendLabel appendLabel appendLabel_surjective appendixRelabel appendixRelabel_apply
  freshLabels_injective oldExit_contacts futureExit_contacts oldTerminal terminalMeet
  rowTestValue_eq_of_meets rowTestValue_relabel relabelOriginal
  from SKUpper.MarkedAdapters.RoundedRankLawV4
open private vertexAddress nativeMeet_eq_vertexMeet vertexMeet_old_pair vertexMeet_swap
  twoFresh_vertexMeet keep_terminal_address meet_to_terminal_of_path path_of_meet_to_terminal
  from SKUpper.MarkedAdapters.RoundedRankGeometryV4

def nativePairPayoffV4 (D : Trial) {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) : SourceTest D B.arity :=
  fun σ => P (σ ∘ B.keep.spin) * (F (σ B.first) * F (σ B.second))

def freshPairConditionalPayoffV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (H : HistoryTree k) (a b : TreeAddress H.vertices) (P : SourceTest D k)
    (F : SourceSpin D → ℝ) : ℝ :=
  ∫ z, P (fun i => spinAt (H.original.labels i) z.2) *
      (sourceConditionalMean R z.1 a.2 (sourceAddressField R H a z) F *
        sourceConditionalMean R z.1 b.2 (sourceAddressField R H b z) F)
    ∂rawLaw R H.original.level H.original.tree

def futurePairConditionalPayoffV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (H : HistoryTree k) (a : TreeAddress H.vertices) (r : Level) (P : SourceTest D k)
    (F : SourceSpin D → ℝ) : ℝ :=
  ∫ z, P (fun i => spinAt (H.original.labels i) z.2) *
      sourceFutureSquare R z.1 a.2 r (sourceAddressField R H a z) F
    ∂rawLaw R H.original.level H.original.tree

private def labeledNativeMeet {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (i j : AppendLabel k) : Level :=
  meetLevel A.after.original.level (A.after.original.labels (appendLabel A i))
    (A.after.original.labels (appendLabel A j))

private theorem pairPayoff_eq_of_nativeMeets (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {H : HistoryTree k} (A B : AddressedAppend H)
    (P : SourceTest D k) (F : SourceSpin D → ℝ)
    (sameLabels : ∀ i l, appendLabel A i = appendLabel A l ↔ appendLabel B i = appendLabel B l)
    (sameMeets : ∀ i l, labeledNativeMeet A i l = labeledNativeMeet B i l) :
    rowTestValue D R A.after.original (nativePairPayoffV4 D A P F) =
      rowTestValue D R B.after.original (nativePairPayoffV4 D B P F) := by
  let e := appendixRelabel A B sameLabels
  let G := A.after.original
  let J := relabelOriginal B.after.original e
  have he (i : AppendLabel k) : e (appendLabel A i) = appendLabel B i :=
    appendixRelabel_apply A B sameLabels i
  have hm (i l : Fin A.arity) : meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel J.level (J.labels i) (J.labels l) := by
    obtain ⟨u,rfl⟩ := appendLabel_surjective A i
    obtain ⟨w,rfl⟩ := appendLabel_surjective A l
    change labeledNativeMeet A u w = meetLevel B.after.original.level
      (B.after.original.labels (e (appendLabel A u))) (B.after.original.labels (e (appendLabel A w)))
    rw [he, he]
    exact sameMeets u w
  change rowTestValue D R G _ = _
  rw [rowTestValue_eq_of_meets D hR G J hm, rowTestValue_relabel]
  congr 1
  funext σ
  have hOld : (σ ∘ e) ∘ A.keep.spin = σ ∘ B.keep.spin :=
    funext fun i => congrArg σ (he (.inl i))
  have hFirst : e A.first = B.first := he (.inr false)
  have hSecond : e A.second = B.second := he (.inr true)
  simp only [nativePairPayoffV4, hOld, Function.comp_apply, hFirst, hSecond]

private theorem nativeMeet_eq_contacts {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (a b : TreeAddress H.vertices) (ab ba : Level)
    (first : ∀ i, terminalMeet A.after (A.keep.spin i) A.first =
      addressMeet H.skeleton (oldTerminal H i) a ∧
      terminalMeet A.after A.first (A.keep.spin i) = addressMeet H.skeleton a (oldTerminal H i))
    (second : ∀ i, terminalMeet A.after (A.keep.spin i) A.second =
      addressMeet H.skeleton (oldTerminal H i) b ∧
      terminalMeet A.after A.second (A.keep.spin i) = addressMeet H.skeleton b (oldTerminal H i))
    (pair : terminalMeet A.after A.first A.second = ab)
    (rev : terminalMeet A.after A.second A.first = ba)
    (i j : AppendLabel k) :
    labeledNativeMeet A i j =
      match i,j with
      | .inl i,.inl j => addressMeet H.skeleton (oldTerminal H i) (oldTerminal H j)
      | .inl i,.inr false => addressMeet H.skeleton (oldTerminal H i) a
      | .inl i,.inr true => addressMeet H.skeleton (oldTerminal H i) b
      | .inr false,.inl i => addressMeet H.skeleton a (oldTerminal H i)
      | .inr true,.inl i => addressMeet H.skeleton b (oldTerminal H i)
      | .inr false,.inr true => ab
      | .inr true,.inr false => ba
      | _,_ => 1 := by
  unfold labeledNativeMeet
  rw [nativeMeet_eq_vertexMeet]
  change terminalMeet A.after (appendLabel A i) (appendLabel A j) = _
  rcases i with i | i <;> rcases j with j | j
  · exact vertexMeet_old_pair A i j
  · cases j
    · exact (first i).1
    · exact (second i).1
  · cases i
    · exact (first j).2
    · exact (second j).2
  · cases i <;> cases j
    · simp [terminalMeet, appendLabel, vertexAddress, addressMeet, A.after.skeleton.ends]
    · exact pair
    · exact rev
    · simp [terminalMeet, appendLabel, vertexAddress, addressMeet, A.after.skeleton.ends]

private theorem nativeMeet_twoExits {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (a b : TreeAddress H.vertices) {u v : Fin (A.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (la : Located A a u) (lb : Located A b v)
    (f : FreshExit A u A.first) (g : FreshExit A v A.second) (distinct : DistinctExitFields A u v) :
    terminalMeet A.after A.first A.second = addressMeet H.skeleton a b ∧
      terminalMeet A.after A.second A.first = addressMeet H.skeleton b a := by
  unfold terminalMeet
  rw [vertexMeet_swap _ (A.after.skeleton.terminal A.second), twoFresh_vertexMeet A f g distinct]
  refine ⟨?_, ?_⟩
  · rw [← show A.keep.point a = vertexAddress A.after.skeleton u from la,
      ← show A.keep.point b = vertexAddress A.after.skeleton v from lb]
    exact A.keep.ancestry _ _ ha hb
  · rw [vertexMeet_swap _ u v, ← show A.keep.point a = vertexAddress A.after.skeleton u from la,
      ← show A.keep.point b = vertexAddress A.after.skeleton v from lb]
    exact A.keep.ancestry _ _ hb ha

theorem nativeFreshPairPayoff_eq_of_contactsV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {H : HistoryTree k} (a b : TreeAddress H.vertices)
    (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b) (A B : AddressedAppend H)
    {v w : Fin (A.after.vertices+1)} {x y : Fin (B.after.vertices+1)}
    (va : Located A a v) (wa : Located A b w) (fa : FreshExit A v A.first) (ga : FreshExit A w A.second)
    (da : DistinctExitFields A v w)
    (vb : Located B a x) (wb : Located B b y) (fb : FreshExit B x B.first) (gb : FreshExit B y B.second)
    (db : DistinctExitFields B x y) (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    rowTestValue D R A.after.original (nativePairPayoffV4 D A P F) =
      rowTestValue D R B.after.original (nativePairPayoffV4 D B P F) := by
  apply pairPayoff_eq_of_nativeMeets D R hR A B P F
  · intro i j
    exact ⟨fun e => congrArg _ (freshLabels_injective A fa ga e),
      fun e => congrArg _ (freshLabels_injective B fb gb e)⟩
  · intro i j
    obtain ⟨a₁,a₂⟩ := nativeMeet_twoExits A a b ha hb va wa fa ga da
    obtain ⟨b₁,b₂⟩ := nativeMeet_twoExits B a b ha hb vb wb fb gb db
    exact (nativeMeet_eq_contacts A a b _ _ (oldExit_contacts A ha va fa) (oldExit_contacts A hb wa ga)
      a₁ a₂ i j).trans (nativeMeet_eq_contacts B a b _ _ (oldExit_contacts B ha vb fb)
        (oldExit_contacts B hb wb gb) b₁ b₂ i j).symm

@[no_expose] def structuralGraftProjectOldV4 {m k : ℕ} (H : HistoryTree k)
    (v : Fin (H.vertices+1)) (z : RowRecord m (k+1) (StructuralGraft.history H v)) :
    RowRecord m k H :=
  (z.1,projectOld (H.nativeCursor v) z.2)

theorem sourceAddressField_structuralAppendV4 {m k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (H : HistoryTree k) (v : Fin (H.vertices+1)) (b : TreeAddress H.vertices)
    (hb : legalAddress H.skeleton b) (z : RowRecord m (k+1) (StructuralGraft.history H v)) :
    let J := StructuralGraft.history H v
    let K := StructuralGraft.keep H v
    sourceAddressField R J (K.point b) z =
      sourceAddressField R H b (structuralGraftProjectOldV4 H v z) := by
  intro J K
  obtain ⟨i,hi⟩ := (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction
    m k R hR H b hb).1
  have hb' := K.legality b hb
  have htime := K.same_time b hb
  have himage : onAncestry J.skeleton (K.point b).1 (J.skeleton.terminal (K.spin i)) := by
    have ht : legalAddress H.skeleton (H.skeleton.terminal i,1) := Or.inl (H.skeleton.ends i).symm
    have he := K.ancestry b (H.skeleton.terminal i,1) hb ht
    rw [keep_terminal_address K, meet_to_terminal_of_path H.skeleton _ _ hi, ← htime] at he
    exact path_of_meet_to_terminal J.skeleton _ _ (J.skeleton.ends _) hb' he
  rw [sourceAddressField_eq_descendingV4 R J _ hb' _ himage z,
    sourceAddressField_eq_descendingV4 R H b hb i hi, htime]
  change fieldAlong R H.original.level (finiteCascadeVertexGraft (H.nativeCursor v))
    ((appendTerminal H.original (H.nativeCursor v)).labels i.castSucc) 0 z.2 b.2 = _
  rw [appendTerminal_old]
  exact fieldAlong_projectOld R H.original.level (H.nativeCursor v) _ 0 z.2 b.2

end SKUpper.Marked
