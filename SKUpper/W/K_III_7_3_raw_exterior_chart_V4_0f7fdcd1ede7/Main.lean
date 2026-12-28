module
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.SingleForkRawParityV4
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
public import SKUpper.Marked.RankedSchedule
public import SKUpper.Marked.ScheduledRecords
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Joint.ContractedMeets
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.Marked.NativePromotion
import all SKUpper.Marked.SubdivisionContraction
import all SKUpper.Marked.SubdivisionSkeleton
import all SKUpper.Marked.SubdivisionOrigins
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.Marked.GenealogyRankMarks
import all SKUpper.Marked.Reuse
import all SKUpper.Assemblies.VI.ReservedClassTermTransportV6
import SKUpper.Marked.PromotionAppend
import all SKUpper.Marked.GenealogyAttach
import all SKUpper.Marked.GenealogyContraction
import SKUpper.Marked.ComparisonJetMass
import SKUpper.W.K_S_OriginalMarginalStatement_2_39d5b9e83c62.Main
import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3

noncomputable section

set_option maxHeartbeats 500000
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper Function
open scoped Classical BigOperators ENNReal
open SKUpper.Marked SKUpper.SourceConstruction

namespace SKUpper.SourceConstruction

namespace Promotion
variable {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices} (P : Promotion H a)

def imageChoice (D : Trial) : AddressChoice H.vertices → AddressChoice P.after.vertices
  | .inl i => .inl (P.keep.vertex i)
  | .inr (i,w) => .inr ((P.keep.point (i,freeQuantile D w)).1,w)

theorem imageChoice_address (D : Trial) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    choiceAddress D P.after.skeleton (P.imageChoice D b) = P.keep.point (choiceAddress D H.skeleton b) := by
  cases b with
  | inl i => exact (P.keep.keep_vertex i).symm
  | inr b =>
    obtain ⟨i,w⟩ := b
    exact Prod.ext rfl (P.keep.same_time _ hb.2).symm

theorem imageChoice_legal (D : Trial) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    legalChoice D P.after.skeleton (P.imageChoice D b) := by
  cases b with
  | inl i => trivial
  | inr b =>
    obtain ⟨i,w⟩ := b
    refine ⟨hb.1,?_⟩
    have h := P.keep.legality (choiceAddress D H.skeleton (.inr (i,w))) hb.2
    rw [← P.imageChoice_address D _ hb] at h
    exact h

theorem imageChoice_mark (D : Trial) {u : ℕ} (b : AddressChoice H.vertices) (n : ℕ) (v : Fin (u+1)) :
    newChoiceMark n v (P.imageChoice D b) = newChoiceMark n v b := by
  cases b <;> rfl

theorem separate_of_after (D : Trial) (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (ha : a ∈ [choiceAddress D H.skeleton b, choiceAddress D H.skeleton c])
    {B : AddressedAppend P.after}
    (h : SeparateGeometry D P.after (P.imageChoice D b) (P.imageChoice D c) B) :
    SeparateGeometry D H b c (P.append B) := by
  obtain ⟨v,w,hv,hw,ef,es,ds,ho,hm⟩ := h
  have eb := P.imageChoice_address D b hb
  have ec := P.imageChoice_address D c hc
  refine ⟨v,w,(congrArg B.keep.point eb.symm).trans hv,(congrArg B.keep.point ec.symm).trans hw,
    P.freshExit B ef,P.freshExit B es,ds,P.only B ha ?_,P.appendMarks B ?_⟩
  · simpa only [List.map_cons,List.map_nil, ← eb, ← ec, Promotion.append] using ho
  · rw [P.nextMark, P.imageChoice_mark, P.imageChoice_mark] at hm
    exact hm
end Promotion

end SKUpper.SourceConstruction

namespace SKUpper
open TaggedEarlierV3

private theorem forkScheduleAnti (q : Level) : Antitone (singleForkSchedule q) := by
  intro i j h
  match i, j with
  | 0, 0 => rfl
  | 0, 1 => exact q.property.2
  | 0, j + 2 => exact zero_le_one
  | 1, 0 => omega
  | 1, 1 => rfl
  | 1, j + 2 => exact q.property.1
  | i + 2, 0 => omega
  | i + 2, 1 => omega
  | i + 2, j + 2 => rfl

private def forkTree (q : Level) : OriginalTree 2 :=
  ⟨2, singleForkTree, singleForkSchedule q, ⟨forkScheduleAnti q, rfl, rfl⟩, singleForkLabels⟩

open FieldStep in
private abbrev forkPath (i : Fin 6) : List FieldStep :=
  ![[], [advance], [advance,left], [advance,left,advance],
    [advance,right], [advance,right,advance]] i

private abbrev forkDepth (i : Fin 6) : Fin 3 := ![2,1,1,0,1,0] i

private theorem forkDepth_eq (i : Fin 6) :
    fieldNodeDepth singleForkTree (forkPath i) = some (forkDepth i).val := by
  fin_cases i <;> rfl

private theorem forkPath_complete {p : List FieldStep} {d : ℕ}
    (h : fieldNodeDepth singleForkTree p = some d) :
    ∃ i : Fin 6, p = forkPath i ∧ d = (forkDepth i).val := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp
    ((ProtectedGenealogy.mem_fieldPaths singleForkTree p).mpr ⟨d, h⟩)
  let j : Fin 6 := ⟨i.val, i.isLt⟩
  have hj : forkPath j = p := by
    have he : ∀ i : Fin 6, forkPath i = (ProtectedGenealogy.fieldPaths singleForkTree)[i.val]'i.isLt := by
      intro a
      fin_cases a <;> rfl
    exact (he j).trans hi
  exact ⟨j, hj.symm, Option.some.inj (h.symm.trans (hj ▸ forkDepth_eq j))⟩

private abbrev forkVertex (i : Fin 6) : Fin 4 := ![0,1,1,2,1,3] i
private abbrev forkHeight (q : Level) : Fin 4 → Level := ![0,q,1,1]
private abbrev forkParent : Fin 4 → Fin 4 := ![0,0,1,1]
private abbrev forkTerminal : Fin 2 → Fin 4 := ![2,3]

private theorem forkHeight_node (q : Level) (i : Fin 6) :
    forkHeight q (forkVertex i) = singleForkSchedule q (forkDepth i).val := by
  fin_cases i <;> rfl

private def forkSkeleton (q : physicalInterior) : MarkedSkeleton 3 2 where
  level := forkHeight q
  parent := forkParent
  terminal := forkTerminal
  rootLevel := rfl
  rootParent := rfl
  parentEarlier := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨by decide, q.property.1⟩
    · exact ⟨by decide, q.property.2⟩
    · exact ⟨by decide, q.property.2⟩
  ends := by intro i; fin_cases i <;> rfl
  continues := by
    intro i hi
    fin_cases i
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact (lt_irrefl _ hi).elim
    · exact (lt_irrefl _ hi).elim
  occupied := by
    intro i hi
    fin_cases i
    · exact (zero_ne_one hi).elim
    · exact ((show (q : Level) < 1 from q.property.2).ne hi).elim
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

open FieldStep in
private def forkPoint (q : Level) (p : List FieldStep) : TreeAddress 3 :=
  if p = [] then (0,0) else if p = [advance,left,advance] then (2,1)
    else if p = [advance,right,advance] then (3,1) else (1,q)

private theorem forkPoint_node (q : Level) (i : Fin 6) :
    forkPoint q (forkPath i) = (forkVertex i, forkHeight q (forkVertex i)) := by
  fin_cases i <;> rfl

private theorem forkEdge_cases (i j : Fin 6) (s : FieldStep)
    (h : forkPath j = forkPath i ++ [s]) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨
      (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) := by
  revert i j
  cases s <;> decide

private theorem forkCommon_cases (i j : Fin 6) (h : forkVertex i = forkVertex j) :
    ∃ l : Fin 6, forkPath l <+: forkPath i ∧ forkPath l <+: forkPath j ∧
      forkDepth l = forkDepth i ∧ forkDepth l = forkDepth j := by
  revert i j
  decide

private def forkContraction (q : physicalInterior) :
    FieldContraction (forkSkeleton q) (forkTree q) where
  point := forkPoint q
  root := rfl
  location := by
    intro p d hp
    obtain ⟨i, rfl, rfl⟩ := forkPath_complete hp
    rw [forkPoint_node]
    exact ⟨Or.inl rfl, forkHeight_node _ _⟩
  onto := by
    intro i
    fin_cases i
    · exact ⟨_, _, forkDepth_eq 0, forkPoint_node _ 0⟩
    · exact ⟨_, _, forkDepth_eq 1, forkPoint_node _ 1⟩
    · exact ⟨_, _, forkDepth_eq 3, forkPoint_node _ 3⟩
    · exact ⟨_, _, forkDepth_eq 5, forkPoint_node _ 5⟩
  edge := by
    intro p s d e hp he
    obtain ⟨i, hi, hdi⟩ := forkPath_complete hp
    obtain ⟨j, hj, hej⟩ := forkPath_complete he
    have h : forkPath j = forkPath i ++ [s] := by rw [← hj, ← hi]
    rw [hj, hi, hdi, hej, forkPoint_node, forkPoint_node]
    rcases forkEdge_cases i j s h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change if (0 : Level) = q then _ else _
      rw [ite_eq_right (show (0 : Level) < q from q.property.1).ne]
      exact ⟨q.property.1, Or.inr ⟨rfl, by change (1 : Fin 4) ≠ 0; decide, rfl⟩⟩
    · change if (q : Level) = q then _ else _
      rw [ite_eq_left rfl]
      rfl
    · change if (q : Level) = q then _ else _
      rw [ite_eq_left rfl]
      rfl
    · change if (q : Level) = 1 then _ else _
      rw [ite_eq_right (show (q : Level) < 1 from q.property.2).ne]
      exact ⟨q.property.2, Or.inr ⟨rfl, by change (2 : Fin 4) ≠ 0; decide, rfl⟩⟩
    · change if (q : Level) = 1 then _ else _
      rw [ite_eq_right (show (q : Level) < 1 from q.property.2).ne]
      exact ⟨q.property.2, Or.inr ⟨rfl, by change (3 : Fin 4) ≠ 0; decide, rfl⟩⟩
  zeroOnly := by
    intro p r d e hp hr hs
    obtain ⟨i, rfl, rfl⟩ := forkPath_complete hp
    obtain ⟨j, rfl, rfl⟩ := forkPath_complete hr
    rw [forkPoint_node, forkPoint_node] at hs
    obtain ⟨l, ⟨a, ha⟩, ⟨b, hb⟩, hdi, hdj⟩ := forkCommon_cases i j (congrArg Prod.fst hs)
    exact ⟨forkPath l, a, b, (forkDepth l).val, ha.symm, hb.symm, forkDepth_eq l,
      congrArg (fun s : Fin 3 => singleForkSchedule (q : Level) s.val) hdi,
      congrArg (fun s : Fin 3 => singleForkSchedule (q : Level) s.val) hdj⟩
  terminals := by intro i; fin_cases i <;> rfl

private def forkHistory (q : physicalInterior) : HistoryTree 2 where
  original := forkTree q
  vertices := 3
  skeleton := forkSkeleton q
  contraction := forkContraction q
  vertexKey := Fin.val
  vertexKeyInjective := Fin.val_injective
  nextMark := 1
  marks := [⟨0,none,1⟩]
  marksNodup := by simp
  marksBelow := by intro m hm; rcases List.mem_singleton.mp hm with rfl; decide
  marksNamed := by
    intro m hm n hn _
    rw [List.mem_singleton.mp hm, List.mem_singleton.mp hn]

private theorem measurable_cover {I B C : Type} [MeasurableSpace I] [MeasurableSpace B]
    [Countable C] {f : I → B} (s : C → Set I) (hs : ∀ c, MeasurableSet (s c))
    (hc : ∀ x, ∃ c, x ∈ s c) (hf : ∀ c, Measurable (fun x : s c => f x)) : Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ c, Subtype.val '' ((fun x : s c => f x) ⁻¹' t) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun hx => let ⟨c, hc⟩ := hc x; ⟨c, hc, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  rw [he]
  exact MeasurableSet.iUnion (fun c => (hs c).subtype_image (hf c ht))

private theorem measurable_fibers {I B C : Type} [MeasurableSpace I] [MeasurableSpace B]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] {f : I → B}
    {g : I → C} (hg : Measurable g) (hf : ∀ c : C, Measurable (fun x : {x | g x = c} => f x)) :
    Measurable f :=
  measurable_cover (fun c => {x | g x = c}) (fun c => hg (measurableSet_singleton c))
    (fun x => ⟨g x, rfl⟩) hf

private theorem measurable_choice_finite {I B : Type} [MeasurableSpace I] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B] {p : I → B → Prop}
    (hp : ∀ i, ∃ b, p i b) (hm : ∀ b, MeasurableSet {i | p i b}) :
    Measurable (fun i => (hp i).choose) := by
  classical
  letI : MeasurableSpace (Set B) := ⊤
  haveI : MeasurableSingletonClass (Set B) := ⟨fun _ => trivial⟩
  have hs : Measurable (fun i => {b | p i b}) := by
    apply measurable_to_countable'
    intro s
    have he : {i | {b | p i b} = s} = ⋂ b : B, {i | p i b ↔ b ∈ s} := by
      ext i
      simp [Set.ext_iff]
    change MeasurableSet {i | {b | p i b} = s}
    rw [he]
    apply MeasurableSet.iInter
    intro b
    by_cases hb : b ∈ s
    · simpa only [hb, iff_true] using hm b
    · simp only [hb, iff_false]
      exact (hm b).compl
  apply measurable_fibers hs
  intro s
  by_cases h : Nonempty {i // {b | p i b} = s}
  · let i := h.some
    have heq : (fun j : {x | {b | p x b} = s} => (hp j).choose) = fun _ => (hp i).choose := by
      funext j
      have hpred : p j = p i := by
        funext b
        exact congrArg (fun u : Set B => b ∈ u) (j.property.trans i.property.symm)
      exact congrArg (fun (t : {f : B → Prop // ∃ b, f b}) => t.2.choose)
        (show (⟨p j, hp j⟩ : {f : B → Prop // ∃ b, f b}) = ⟨p i, hp i⟩ from Subtype.ext hpred)
    rw [heq]
    exact measurable_const
  · letI : IsEmpty {x | {b | p x b} = s} := not_nonempty_iff.mp h
    exact measurable_of_empty _

private inductive TreeCode
  | leaf
  | advance : TreeCode → TreeCode
  | fork : TreeCode → TreeCode → TreeCode
  deriving Countable

private def treeCode {d : ℕ} (T : FiniteTerminalGenealogy d) : TreeCode :=
  match T with
  | .leaf => .leaf
  | .advance U => .advance (treeCode U)
  | .fork U V => .fork (treeCode U) (treeCode V)
termination_by structural T

private def decodeTree : TreeCode → Option (Σ d, FiniteTerminalGenealogy d)
  | .leaf => some ⟨0, .leaf⟩
  | .advance u => (decodeTree u).map (fun ⟨d, U⟩ => ⟨d+1, .advance U⟩)
  | .fork u v => do
    let ⟨d, U⟩ ← decodeTree u
    let ⟨e, V⟩ ← decodeTree v
    if h : e = d then some ⟨d, .fork U (h ▸ V)⟩ else none

private theorem decode_treeCode {d : ℕ} (T : FiniteTerminalGenealogy d) :
    decodeTree (treeCode T) = some ⟨d, T⟩ := by
  induction T with
  | leaf => rfl
  | advance T ih => simp [treeCode, decodeTree, ih]
  | fork T U ihT ihU => simp [treeCode, decodeTree, ihT, ihU]

private instance (d : ℕ) : Countable (FiniteTerminalGenealogy d) := by
  refine Function.Injective.countable (f := treeCode) ?_
  intro u v h
  have he := congrArg decodeTree h
  rw [decode_treeCode, decode_treeCode] at he
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2

private instance {d : ℕ} (T : FiniteTerminalGenealogy d) : Finite (SpinAddress T) := by
  induction T with
  | leaf => exact inferInstanceAs (Finite Unit)
  | advance _ ih => exact ih
  | fork T U ihT ihU => exact inferInstanceAs (Finite (SpinAddress T ⊕ SpinAddress U))

private instance {d : ℕ} (T : FiniteTerminalGenealogy d) : Finite (FiniteCascadeRecordVertex T) := by
  induction T with
  | leaf =>
    refine Finite.of_injective (fun _ => ()) ?_
    intro a b _
    cases a
    cases b
    rfl
  | advance T ih =>
    let f : FiniteCascadeRecordVertex (.advance T) → Option (FiniteCascadeRecordVertex T)
      | .root _ => none
      | .child v => some v
    refine Finite.of_injective f ?_
    intro a b e
    cases a <;> cases b <;> simp_all [f]
  | fork T U ihT ihU =>
    let f : FiniteCascadeRecordVertex (.fork T U) →
        Option (FiniteCascadeRecordVertex T ⊕ FiniteCascadeRecordVertex U)
      | .root _ => none
      | .left v => some (.inl v)
      | .right v => some (.inr v)
    refine Finite.of_injective f ?_
    intro a b e
    cases a <;> cases b <;> simp_all [f]

private abbrev NativeShape (k : ℕ) :=
  Σ d, Σ T : FiniteTerminalGenealogy d, Fin k ≃ SpinAddress T

private instance (k : ℕ) : MeasurableSpace (NativeShape k) := ⊤
private instance (k : ℕ) : MeasurableSingletonClass (NativeShape k) := ⟨fun _ => trivial⟩

private def nativeShape {k : ℕ} (G : OriginalTree k) : NativeShape k :=
  ⟨G.depth, G.tree, G.labels⟩

private theorem native_retime_eq {k : ℕ} (G H : OriginalTree k) (e : nativeShape G = nativeShape H)
    (hs : Antitone G.level ∧ G.level 0 = 1 ∧ G.level H.depth = 0) :
    {H with level := G.level, schedule := hs} = G := by
  cases G
  cases H
  simp only [nativeShape, Sigma.mk.inj_iff, heq_eq_eq] at e
  obtain ⟨rfl, h⟩ := e
  simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

private def vertexIndex {k : ℕ} (H : HistoryTree k) (j : ℕ) : Fin (H.vertices+1) :=
  ⟨min j H.vertices, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem vertexIndex_val {k : ℕ} (H : HistoryTree k) (j : Fin (H.vertices+1)) :
    vertexIndex H j.val = j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))

private def vertexLevel {k : ℕ} (H : HistoryTree k) (j : ℕ) : Level :=
  H.skeleton.level (vertexIndex H j)

private def pointData {k : ℕ} (H : HistoryTree k) (p : List FieldStep) : ℕ × Level :=
  ((H.contraction.point p).1.val, (H.contraction.point p).2)

private structure HistoryChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (H : I → HistoryTree k) : Prop where
  native : Measurable (fun x => nativeShape (H x).original)
  schedule : ∀ j, Measurable (fun x => (H x).original.level j)
  size : Measurable (fun x => (H x).vertices)
  vertex : ∀ j, Measurable (fun x => vertexLevel (H x) j)
  point : ∀ p, Measurable (fun x => pointData (H x) p)

private theorem HistoryChart.comp {I J : Type} [MeasurableSpace I] [MeasurableSpace J] {k : ℕ}
    {H : J → HistoryTree k} (hH : HistoryChart H) {f : I → J} (hf : Measurable f) :
    HistoryChart (H ∘ f) :=
  ⟨hH.native.comp hf, fun j => (hH.schedule j).comp hf, hH.size.comp hf,
    fun j => (hH.vertex j).comp hf, fun p => (hH.point p).comp hf⟩

private theorem measurable_at {I C B : Type} [MeasurableSpace I] [MeasurableSpace C]
    [Countable C] [MeasurableSingletonClass C] [MeasurableSpace B] {a : I → C}
    (ha : Measurable a) {g : C → I → B} (hg : ∀ j, Measurable (g j)) :
    Measurable (fun x => g (a x) x) := by
  apply measurable_fibers ha
  intro c
  have he : (fun x : {x | a x = c} => g (a x) x) = fun x : {x | a x = c} => g c x := by
    funext x
    rw [x.property]
  rw [he]
  exact (hg c).comp measurable_subtype_coe

private theorem HistoryChart.vertex_at {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    Measurable (fun x => (H x).skeleton.level (a x)) := by
  have h := measurable_at ha hH.vertex
  simpa only [vertexLevel, vertexIndex_val] using h

private def codeAddress {v : ℕ} (a : TreeAddress v) : ℕ × Level := (a.1.val, a.2)

private theorem subdivide_point_code {v : ℕ} (i : Fin (v+1)) (q : Level) (b : TreeAddress v) :
    codeAddress (Subdivision.point i q b) =
      (if b.1.val = i.val ∧ b.2 ≤ q then i.val
       else if b.1.val < i.val then b.1.val else b.1.val+1, b.2) := by
  unfold Subdivision.point codeAddress
  by_cases h : b.1.val = i.val ∧ b.2 ≤ q
  · rw [ite_eq_left h, ite_eq_left (show b.1 = i ∧ b.2 ≤ q from ⟨Fin.ext h.1, h.2⟩)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ (b.1 = i ∧ b.2 ≤ q) from
      fun hd => h ⟨congrArg Fin.val hd.1, hd.2⟩)]
    by_cases hl : b.1.castSucc < i.castSucc
    · rw [ite_eq_left (show b.1.val < i.val from hl)]
      apply Prod.ext
      · change (i.castSucc.succAbove b.1).val = b.1.val
        exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt _ _ hl)
      · rfl
    · rw [ite_eq_right (show ¬ b.1.val < i.val from hl)]
      apply Prod.ext
      · change (i.castSucc.succAbove b.1).val = b.1.val+1
        exact congrArg Fin.val (Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hl))
      · rfl

private def divideShape {k : ℕ} (s : NativeShape k) (n : ℕ) : NativeShape k :=
  if hn : n < s.1 then ⟨s.1+1, Subdivision.splitTree s.2.1 ⟨n,hn⟩,
    s.2.2.trans (Subdivision.spinEquiv s.2.1 ⟨n,hn⟩)⟩ else s

private theorem cutWitness {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) :
    ∃ n : Fin H.original.depth, H.original.level (n.val+1) < a.2 ∧ a.2 ≤ H.original.level n.val :=
  Subdivision.exists_cut H.original.level
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact (H.skeleton.level _).property.1.trans_lt lo)

private theorem measurable_cut {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H)
    {a : (x : I) → TreeAddress (H x).vertices} (ha : Measurable (fun x => (a x).2))
    (lo : ∀ x, (H x).skeleton.level ((H x).skeleton.parent (a x).1) < (a x).2) :
    Measurable (fun x => ((cutWitness (H x) (a x) (lo x)).choose).val) := by
  apply measurable_to_countable'
  intro n
  change MeasurableSet {x | ((cutWitness (H x) (a x) (lo x)).choose).val = n}
  have he : {x | ((cutWitness (H x) (a x) (lo x)).choose).val = n} =
      {x | (H x).original.level (n+1) < (a x).2 ∧ (a x).2 ≤ (H x).original.level n} := by
    ext x
    let e := cutWitness (H x) (a x) (lo x)
    change e.choose.val = n ↔ (H x).original.level (n+1) < (a x).2 ∧ (a x).2 ≤ (H x).original.level n
    constructor
    · intro h
      simpa only [h] using e.choose_spec
    · intro h
      rcases lt_trichotomy e.choose.val n with hl | he | hr
      · exact ((h.2.trans ((H x).original.schedule.1 (Nat.succ_le_of_lt hl))).not_gt e.choose_spec.1).elim
      · exact he
      · exact ((e.choose_spec.2.trans ((H x).original.schedule.1 (Nat.succ_le_of_lt hr))).not_gt h.1).elim
  rw [he]
  exact (measurableSet_lt (hH.schedule (n+1)) ha).inter (measurableSet_le (α := Level) ha (hH.schedule n))

private theorem promote_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H)
    {a : (x : I) → TreeAddress (H x).vertices} (ha : Measurable (fun x => (a x).1.val))
    (hq : Measurable (fun x => (a x).2))
    (lo : ∀ x, (H x).skeleton.level ((H x).skeleton.parent (a x).1) < (a x).2)
    (hi : ∀ x, (a x).2 < (H x).skeleton.level (a x).1) :
    HistoryChart (fun x => (Subdivision.nativePromotion (H x) (a x) (lo x) (hi x)).after) := by
  let cut (x : I) := (cutWitness (H x) (a x) (lo x)).choose
  have hcut := measurable_cut hH hq lo
  let E (x : I) := Subdivision.promotion (H x) (a x) (lo x) (hi x)
    (Subdivision.nativeContraction (H x) (a x) (lo x) (hi x) (cut x)
      (cutWitness (H x) (a x) (lo x)).choose_spec.1 (cutWitness (H x) (a x) (lo x)).choose_spec.2)
  change HistoryChart (fun x => (E x).after)
  refine ⟨?_, ?_, (measurable_of_countable Nat.succ).comp hH.size, ?_, ?_⟩
  · have e (x : I) : nativeShape (E x).after.original =
        divideShape (nativeShape (H x).original) (cut x).val := by
      unfold divideShape
      rw [dite_eq_left (show (cut x).val < (nativeShape (H x).original).1 from (cut x).isLt)]
      rfl
    simp_rw [e]
    exact (measurable_of_countable (Function.uncurry divideShape)).comp (hH.native.prodMk hcut)
  · intro j
    change Measurable (fun x => Subdivision.splitSchedule (H x).original.level (cut x).val (a x).2 j)
    apply measurable_fibers hcut
    intro n
    have e : (fun x : {x | (cut x).val = n} =>
        Subdivision.splitSchedule (H x).original.level (cut x).val (a x).2 j) =
        fun x : {x | (cut x).val = n} => Subdivision.splitSchedule (H x).original.level n (a x).2 j := by
      funext x
      rw [x.property]
    rw [e]
    unfold Subdivision.splitSchedule
    split_ifs
    · exact (hH.schedule j).comp measurable_subtype_coe
    · exact hq.comp measurable_subtype_coe
    · exact (hH.schedule (j-1)).comp measurable_subtype_coe
  · intro j
    let get (v i : ℕ) := min j (v+1)
    have hget : Measurable (fun x => get (H x).vertices (a x).1.val) :=
      (measurable_of_countable (Function.uncurry get)).comp (hH.size.prodMk ha)
    have hbranch : MeasurableSet {x | get (H x).vertices (a x).1.val = (a x).1.val} :=
      measurableSet_eq_fun hget ha
    let old (x : I) := if get (H x).vertices (a x).1.val < (a x).1.val
      then get (H x).vertices (a x).1.val else get (H x).vertices (a x).1.val - 1
    have hold : Measurable old :=
      (measurable_of_countable (fun p : ℕ × ℕ => if p.1 < p.2 then p.1 else p.1-1)).comp (hget.prodMk ha)
    have hm : Measurable (fun x =>
        if get (H x).vertices (a x).1.val = (a x).1.val then (a x).2 else vertexLevel (H x) (old x)) :=
      Measurable.ite hbranch hq (measurable_at hold hH.vertex)
    convert hm using 1
    funext x
    let pivot := Subdivision.pivot (a x).1
    let cur : Fin ((H x).vertices+2) := vertexIndex (E x).after j
    change Subdivision.level (H x).skeleton (a x).1 (a x).2 cur =
      if cur.val = (a x).1.val then (a x).2 else vertexLevel (H x) (old x)
    rcases eq_or_ne cur pivot with hc | h
    · rw [hc, ite_eq_left (show pivot.val = (a x).1.val from rfl)]
      exact Subdivision.level_pivot _ _ _
    · obtain ⟨i, ei⟩ := Fin.exists_succAbove_eq h
      have hn : (pivot.succAbove i).val ≠ (a x).1.val :=
        fun e => Fin.ne_succAbove pivot i (Fin.ext e.symm)
      have hi' : old x = i.val := by
        change (if cur.val < (a x).1.val then cur.val else cur.val - 1) = i.val
        rw [← ei]
        by_cases hlt : i.castSucc < pivot
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          change (if i.val < (a x).1.val then i.val else i.val-1) = i.val
          exact ite_eq_left hlt
        · have hnot : ¬ i.succ.val < (a x).1.val :=
            not_lt_of_ge (le_of_lt ((le_of_not_gt hlt).trans_lt Fin.castSucc_lt_succ))
          rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]
          rw [ite_eq_right hnot] <;> exact Nat.add_sub_cancel _ _
      rw [← ei, ite_eq_right hn, hi', vertexLevel, vertexIndex_val]
      exact Subdivision.level_keep _ _ _ _

  · intro p
    let v (x : I) := (H x).original.depth - ((cut x).val+1)
    have hv : Measurable v := (measurable_of_countable (fun p : ℕ × ℕ => p.1-(p.2+1))).comp
      (((measurable_of_countable (Sigma.fst : NativeShape k → ℕ)).comp hH.native).prodMk hcut)
    apply measurable_fibers hv
    intro s
    let b (x : {x | v x = s}) := pointData (H x) (Subdivision.undouble s p)
    have hb : Measurable b := (hH.point (Subdivision.undouble s p)).comp measurable_subtype_coe
    let c (x : {x | v x = s}) := if p.count .advance = s+1 then (b x |>.1, (a x).2) else b x
    have hq' : Measurable (fun x : {x | v x = s} => (a x).2) := hq.comp measurable_subtype_coe
    have hc : Measurable c := by
      by_cases he : p.count .advance = s+1
      · simp only [c, ite_eq_left he]
        exact hb.fst.prodMk hq'
      · simp only [c, ite_eq_right he]
        exact hb
    let t (x : {x | v x = s}) := (a x).1.val
    have ht : Measurable t := ha.comp measurable_subtype_coe
    have flag := (measurableSet_eq_fun hc.fst ht).inter (measurableSet_le (α := Level) hc.snd hq')
    have hr : Measurable (fun x : {x | v x = s} =>
        (if (c x).1 = t x ∧ (c x).2 ≤ (a x).2 then t x
         else if (c x).1 < t x then (c x).1 else (c x).1 + 1, (c x).2)) :=
      (Measurable.ite flag ht ((measurable_of_countable (fun z : ℕ × ℕ =>
        if z.1 < z.2 then z.1 else z.1+1)).comp (hc.fst.prodMk ht))).prodMk hc.snd
    convert hr using 1
    funext x
    have e : Subdivision.skip (cut x) = s := x.property
    unfold pointData
    change codeAddress (Subdivision.contractedPoint (H x) (a x) (cut x) p) = _
    unfold Subdivision.contractedPoint
    rw [e, subdivide_point_code]
    by_cases hf : p.count .advance = s+1 <;> simp only [c, b, t, pointData, hf, ite_true, ite_false]

private instance : Finite FieldStep := by
  refine Finite.of_injective (fun x : FieldStep => (match x with
    | .advance => (0 : Fin 3)
    | .left => 1
    | .right => 2)) ?_
  intro a b e
  cases a <;> cases b <;> first | rfl | contradiction

private instance : MeasurableSpace (List FieldStep) := ⊤
private instance : MeasurableSingletonClass (List FieldStep) := ⟨fun _ => trivial⟩

private theorem nativeCursor_via {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1))
    (s : NativeShape k) (e : nativeShape H.original = s) :
    ∃ v : FiniteCascadeRecordVertex s.2.1,
      pointData H (nativeVertexPath v) = (a.val, H.skeleton.level a) := by
  subst s
  exact ⟨H.nativeCursor a, congrArg codeAddress (H.nativeCursor_point a)⟩

private theorem nativeCursorPath_eq {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1))
    (s : NativeShape k) (e : nativeShape H.original = s) :
    nativeVertexPath (H.nativeCursor a) = nativeVertexPath (nativeCursor_via H a s e).choose := by
  subst s
  unfold HistoryTree.nativeCursor
  apply congrArg nativeVertexPath
  have hpred : (fun v : FiniteCascadeRecordVertex H.original.tree =>
      H.contraction.point (nativeVertexPath v) = (a, H.skeleton.level a)) =
      fun v => pointData H (nativeVertexPath v) = (a.val, H.skeleton.level a) := by
    funext v
    apply propext
    constructor
    · exact congrArg codeAddress
    · intro h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun z : ℕ × Level => z.2) h)
  let P := {p : FiniteCascadeRecordVertex H.original.tree → Prop // ∃ v, p v}
  let lhs : P := ⟨_, H.exists_nativeCursor a⟩
  let rhs : P := ⟨_, nativeCursor_via H a _ rfl⟩
  exact congrArg (fun p : P => p.2.choose) (show lhs = rhs from Subtype.ext hpred)

private theorem measurable_cursorPath {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    Measurable (fun x => nativeVertexPath ((H x).nativeCursor (a x))) := by
  apply measurable_fibers hH.native
  intro s
  let V := FiniteCascadeRecordVertex s.2.1
  letI : Fintype V := Fintype.ofFinite V
  letI : MeasurableSpace V := ⊤
  letI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  let J := {x | nativeShape (H x).original = s}
  let p (x : J) (v : V) := pointData (H x) (nativeVertexPath v) =
    ((a x).val, (H x).skeleton.level (a x))
  have hm (v : V) : MeasurableSet {x : J | p x v} :=
    measurableSet_eq_fun ((hH.point _).comp measurable_subtype_coe)
      ((ha.prodMk (hH.vertex_at ha)).comp measurable_subtype_coe)
  have hs (x : J) : ∃ v, p x v := nativeCursor_via (H x) (a x) s x.property
  have he : (fun x : J => nativeVertexPath ((H x).nativeCursor (a x))) =
      fun x => nativeVertexPath (hs x).choose :=
    funext fun x => nativeCursorPath_eq (H x) (a x) s x.property
  rw [he]
  exact (measurable_of_countable nativeVertexPath).comp (measurable_choice_finite hs hm)

private def cursorFromPath {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) :
    FiniteCascadeRecordVertex T := (nativeVertexAt T p).getD (.root T)

private theorem cursorFromPath_path {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : cursorFromPath T (nativeVertexPath v) = v := by
  rw [cursorFromPath, nativeVertexAt_path]
  rfl

private def growShape {k : ℕ} (s : NativeShape k) (p : List FieldStep) : NativeShape (k+1) :=
  let v := cursorFromPath s.2.1 p
  ⟨s.1, finiteCascadeVertexGraft v,
    ((finSuccEquiv' (Fin.last k)).trans (Equiv.optionCongr s.2.2)).trans (appendEquiv v)⟩

private theorem append_native {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    Measurable (fun x => nativeShape ((H x).appendOriginalAt (a x))) := by
  have he (x : I) : nativeShape ((H x).appendOriginalAt (a x)) =
      growShape (nativeShape (H x).original) (nativeVertexPath ((H x).nativeCursor (a x))) := by
    dsimp only [growShape, nativeShape]
    rw [cursorFromPath_path]
    rfl
  simp_rw [he]
  exact (measurable_of_countable (Function.uncurry growShape)).comp
    (hH.native.prodMk (measurable_cursorPath hH ha))

private theorem attach_keep_val {k v : ℕ} (T : MarkedSkeleton v k) (a i : Fin (v+1)) :
    ((T.attachTerminal a).keep i).val = i.val := by
  let P (A : MarkedSkeleton.TerminalAttachment T a) : Prop := (A.keep i).val = i.val
  change P (T.attachTerminal a)
  unfold MarkedSkeleton.attachTerminal
  by_cases e : T.level a = 1
  · rw [dite_eq_left e]; rfl
  · rw [dite_eq_right e]; rfl

private theorem keep_index_val {k : ℕ} (H : HistoryTree k) (a i : Fin (H.vertices+1)) :
    ((StructuralGraft.keep H a).vertex i).val = i.val :=
  attach_keep_val H.skeleton a i

private theorem fresh_terminal_val {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) :
    ((StructuralGraft.history H a).skeleton.terminal (Fin.last k)).val =
      if H.skeleton.level a = 1 then a.val else H.vertices+1 := by
  let P (A : MarkedSkeleton.TerminalAttachment H.skeleton a) :=
    (A.after.terminal (Fin.last k)).val
  change P (H.skeleton.attachTerminal a) = _
  unfold MarkedSkeleton.attachTerminal
  by_cases e : H.skeleton.level a = 1
  · rw [dite_eq_left e, ite_eq_left e]
    simp [P, MarkedSkeleton.appendGibbs]
  · rw [dite_eq_right e, ite_eq_right e]
    simp only [P, MarkedSkeleton.appendArm, Fin.lastCases_last]
    rfl

private theorem append_size_eq {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) :
    (StructuralGraft.history H a).vertices =
      if H.skeleton.level a = 1 then H.vertices else H.vertices+1 := by
  change (H.skeleton.attachTerminal a).vertices = _
  unfold MarkedSkeleton.attachTerminal
  split <;> simp_all

private theorem append_vertex_eq {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) (j : ℕ) :
    vertexLevel (StructuralGraft.history H a) j =
      if H.skeleton.level a = 1 ∨ j ≤ H.vertices then vertexLevel H j else 1 := by
  by_cases e : H.skeleton.level a = 1
  · rw [ite_eq_left (Or.inl e)]
    let P (A : MarkedSkeleton.TerminalAttachment H.skeleton a) :=
      A.after.level ⟨min j A.vertices, Nat.lt_succ_of_le (min_le_right _ _)⟩
    change P (H.skeleton.attachTerminal a) = _
    unfold MarkedSkeleton.attachTerminal
    rw [dite_eq_left e]
    rfl
  · have el : H.skeleton.level a < 1 := lt_of_le_of_ne (H.skeleton.level a).property.2 e
    by_cases h : j ≤ H.vertices
    · rw [ite_eq_left (Or.inr h)]
      let w : Fin (H.vertices+1) := ⟨j, Nat.lt_succ_of_le h⟩
      have hi : vertexIndex (StructuralGraft.history H a) j = (StructuralGraft.keep H a).vertex w := by
        apply Fin.ext
        simp only [vertexIndex, append_size_eq, ite_eq_right e, keep_index_val, w,
          min_eq_left (h.trans (Nat.le_succ _))]
      rw [vertexLevel, hi]
      exact (H.skeleton.attachTerminal a).keepLevel w |>.trans
        (congrArg H.skeleton.level (Fin.ext (min_eq_left h).symm))
    · rw [ite_eq_right (fun hd => hd.elim e h)]
      have hi : vertexIndex (StructuralGraft.history H a) j =
          (StructuralGraft.history H a).skeleton.terminal (Fin.last k) := by
        apply Fin.ext
        simp only [vertexIndex, append_size_eq, fresh_terminal_val, ite_eq_right e,
          min_eq_right (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))]
      rw [vertexLevel, hi]
      exact (StructuralGraft.history H a).skeleton.ends _

private instance : MeasurableSpace (Option (List FieldStep)) := ⊤
private instance : MeasurableSingletonClass (Option (List FieldStep)) := ⟨fun _ => trivial⟩

private instance : MeasurableSpace (ℕ ⊕ Option (List FieldStep)) := ⊤
private instance : MeasurableSingletonClass (ℕ ⊕ Option (List FieldStep)) := ⟨fun _ => trivial⟩

private def growPointCode {k : ℕ} (s : NativeShape k) (p r : List FieldStep) :
    ℕ ⊕ (Option (List FieldStep)) :=
  let v := cursorFromPath s.2.1 p
  if h : ∃ n, r = graftFreshPath v n then .inl (v.depth-h.choose)
  else if r = p then .inr none
  else .inr (some (if h : ∃ u, r = graftOldPath v u then h.choose else []))

private theorem append_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    HistoryChart (fun x => StructuralGraft.history (H x) (a x)) := by
  have hlevel := hH.vertex_at ha
  have hOne := measurableSet_eq_fun hlevel (measurable_const (a := (1 : Level)))
  refine ⟨append_native hH ha, hH.schedule, ?_, ?_, ?_⟩
  · simp_rw [append_size_eq]
    exact Measurable.ite hOne hH.size ((measurable_of_countable Nat.succ).comp hH.size)
  · intro j
    simp_rw [append_vertex_eq]
    have hj : MeasurableSet {x | j ≤ (H x).vertices} := measurableSet_le measurable_const hH.size
    exact Measurable.ite (hOne.union hj) (hH.vertex j) measurable_const
  · intro r
    let code (x : I) := growPointCode (nativeShape (H x).original)
      (nativeVertexPath ((H x).nativeCursor (a x))) r
    have hcode : Measurable code := (measurable_of_countable (fun z : NativeShape k × List FieldStep =>
      growPointCode z.1 z.2 r)).comp (hH.native.prodMk (measurable_cursorPath hH ha))
    let J (x : I) := StructuralGraft.history (H x) (a x)
    have hterminal : Measurable (fun x => ((J x).skeleton.terminal (Fin.last k)).val) := by
      simp_rw [J, fresh_terminal_val]
      exact Measurable.ite hOne ha ((measurable_of_countable Nat.succ).comp hH.size)
    let φ : (ℕ ⊕ Option (List FieldStep)) → I → ℕ × Level
      | .inl n => fun x =>
        (if (H x).original.level n = (H x).skeleton.level (a x) then (a x).val
          else ((J x).skeleton.terminal (Fin.last k)).val, (H x).original.level n)
      | .inr none => fun x => ((a x).val, (H x).skeleton.level (a x))
      | .inr (some p) => fun x => pointData (H x) p
    have hφ (c) : Measurable (φ c) := by
      rcases c with n | (_ | p)
      · exact (Measurable.ite (measurableSet_eq_fun (hH.schedule n) hlevel) ha hterminal).prodMk
          (hH.schedule n)
      · exact ha.prodMk hlevel
      · exact hH.point p
    have he : (fun x => pointData (J x) r) = fun x => φ (code x) x := by
      funext x
      change codeAddress (StructuralGraft.point (H x) (a x) r) = _
      dsimp only [code, growPointCode, nativeShape]
      rw [cursorFromPath_path]
      dsimp only [StructuralGraft.point]
      by_cases hf : ∃ n, r = graftFreshPath ((H x).nativeCursor (a x)) n
      · rw [dite_eq_left hf, dite_eq_left hf]
        dsimp only [φ, MarkedSkeleton.attachTerminalFreshPoint]
        split <;> simp_all only [codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val] <;> rfl
      · rw [dite_eq_right hf, dite_eq_right hf]
        by_cases hs : r = nativeVertexPath ((H x).nativeCursor (a x))
        · simp only [ite_eq_left hs, φ, codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val]
        · rw [ite_eq_right hs, ite_eq_right hs]
          by_cases ho : ∃ u, r = graftOldPath ((H x).nativeCursor (a x)) u
          · simp only [dite_eq_left ho, φ, codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val,
              pointData]
          · simp only [dite_eq_right ho, φ, codeAddress, MarkedSkeleton.attachTerminalOldPoint, attach_keep_val,
              pointData]
    rw [he]
    exact measurable_at hcode hφ

private theorem legal_point {D : Trial} {k : ℕ} {H : HistoryTree k}
    {b : AddressChoice H.vertices} (h : legalChoice D H.skeleton b) :
    legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
  cases b with
  | inl _ => exact Or.inl rfl
  | inr _ => exact h.2

private def promoteAt {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (h : legalAddress H.skeleton a) (hn : a.2 ≠ H.skeleton.level a.1) : Promotion H a :=
  Subdivision.nativePromotion H a (h.resolve_left hn).1 (h.resolve_left hn).2

private theorem promoted_address_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} {a b : (x : I) → TreeAddress (H x).vertices}
    (ha : Measurable (fun x => codeAddress (a x))) (hb : Measurable (fun x => codeAddress (b x)))
    (h : ∀ x, legalAddress (H x).skeleton (a x))
    (hn : ∀ x, (a x).2 ≠ (H x).skeleton.level (a x).1) :
    Measurable (fun x => codeAddress ((promoteAt (H x) (a x) (h x) (hn x)).keep.point (b x))) := by
  let f (z : ℕ × ℕ) := if z.2 < z.1 then z.2 else z.2+1
  have hlt : Measurable (fun x => f ((a x).1.val, (b x).1.val)) :=
    (measurable_of_countable f).comp (ha.fst.prodMk hb.fst)
  have hs := (measurableSet_eq_fun hb.fst ha.fst).inter (measurableSet_le hb.snd ha.snd)
  have e (x : I) : codeAddress ((promoteAt (H x) (a x) (h x) (hn x)).keep.point (b x)) =
      (if (b x).1.val = (a x).1.val ∧ (b x).2 ≤ (a x).2 then (a x).1.val
        else f ((a x).1.val, (b x).1.val), (b x).2) := by
    change codeAddress (Subdivision.point (a x).1 (a x).2 (b x)) = _
    exact subdivide_point_code (a x).1 (a x).2 (b x)
  simp_rw [e]
  exact (Measurable.ite hs ha.fst hlt).prodMk hb.snd

private theorem promoteAt_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → TreeAddress (H x).vertices}
    (ha : Measurable (fun x => codeAddress (a x)))
    (h : ∀ x, legalAddress (H x).skeleton (a x))
    (hn : ∀ x, (a x).2 ≠ (H x).skeleton.level (a x).1) :
    HistoryChart (fun x => (promoteAt (H x) (a x) (h x) (hn x)).after) :=
  promote_chart hH ha.fst ha.snd (fun x => ((h x).resolve_left (hn x)).1)
    (fun x => ((h x).resolve_left (hn x)).2)

private theorem measurable_atVertex {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → TreeAddress (H x).vertices}
    (ha : Measurable (fun x => codeAddress (a x))) :
    MeasurableSet {x | (a x).2 = (H x).skeleton.level (a x).1} :=
  measurableSet_eq_fun ha.snd (hH.vertex_at ha.fst)

private theorem measurable_rankmark_image {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} {b c : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (hc : ∀ x, legalChoice D (H x).skeleton (c x))
    (hn : ∀ x, let a := choiceAddress D (H x).skeleton (b x)
      a.2 ≠ (H x).skeleton.level a.1)
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x))))
    (hC : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (c x)))) :
    let p (x : I) := promoteAt (H x) (choiceAddress D (H x).skeleton (b x)) (legal_point (hb x)) (hn x)
    Measurable (fun x => codeAddress (choiceAddress D (p x).after.skeleton ((p x).imageChoice D (c x)))) := by
  dsimp only
  simp_rw [Promotion.imageChoice_address _ _ _ (hc _)]
  exact promoted_address_chart hB hC (fun x => legal_point (hb x)) hn

private def oldFreshOn {k : ℕ} (D : Trial) (H : HistoryTree k) (i : Fin k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact StructuralGraft.oldFreshAtVertex H a.1 i b
  · let p := promoteAt H a (legal_point hb) ha
    exact p.append (StructuralGraft.oldFreshAtVertex p.after p.inserted i (choiceAt p.inserted b))

private theorem oldFreshOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k) (i : Fin k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    OldFreshGeometry D H i b (oldFreshOn D H i b hb) := by
  classical
  let a := choiceAddress D H.skeleton b
  dsimp only [oldFreshOn]
  split
  next ha =>
    exact StructuralGraft.oldFreshAtVertex_geometry H a.1 D i b (Prod.ext rfl ha)
  next ha =>
    let p := promoteAt H a (legal_point hb) ha
    let b' := choiceAt p.inserted b
    have eqp := promoted_choice D H b p hb
    let B := StructuralGraft.oldFreshAtVertex p.after p.inserted i b'
    obtain ⟨v,hv,hfirst,exit,only,marks⟩ := StructuralGraft.oldFreshAtVertex_geometry
      p.after p.inserted D i b' (eqp.trans p.position)
    refine ⟨v,(congrArg B.keep.point eqp.symm).trans hv,?_,p.freshExit B exit,?_,?_⟩
    · change B.first = B.keep.spin (p.keep.spin i)
      rw [p.spin i]
      exact hfirst
    · apply p.only B (List.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil]
      change OnlyAppendVertices B [p.keep.point (choiceAddress D H.skeleton b)] _
      rw [← eqp]
      exact only
    · apply p.appendMarks B
      simpa only [b',p.nextMark,choiceAt_mark, Promotion.append, B] using marks

private def sameOn {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact StructuralGraft.sameAtVertex H a.1 b
  · let p := promoteAt H a (legal_point hb) ha
    exact p.append (StructuralGraft.sameAtVertex p.after p.inserted (choiceAt p.inserted b))

private theorem sameOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    SameGeometry D H b (sameOn D H b hb) := by
  classical
  let a := choiceAddress D H.skeleton b
  dsimp only [sameOn]
  split
  next ha => exact StructuralGraft.sameAtVertex_geometry H a.1 D b (Prod.ext rfl ha)
  next ha =>
    let p := promoteAt H a (legal_point hb) ha
    let b' := choiceAt p.inserted b
    have eqp := promoted_choice D H b p hb
    let B := StructuralGraft.sameAtVertex p.after p.inserted b'
    obtain ⟨v,hv,e₁,e₂,distinct,only,marks⟩ := StructuralGraft.sameAtVertex_geometry
      p.after p.inserted D b' (eqp.trans p.position)
    refine ⟨v,(congrArg B.keep.point eqp.symm).trans hv,p.freshExit B e₁,p.freshExit B e₂,distinct,?_,?_⟩
    · apply p.only B (List.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil]
      change OnlyAppendVertices B [p.keep.point (choiceAddress D H.skeleton b)] _
      rw [← eqp]
      exact only
    · apply p.appendMarks B
      simpa only [b',p.nextMark,choiceAt_mark, Promotion.append, B] using marks

private def separateAtFirst {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hc : legalChoice D H.skeleton c) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  let d := choiceAddress D H.skeleton c
  by_cases he : d.2 = H.skeleton.level d.1
  · exact StructuralGraft.separateAtVertices H a.1 d.1 b c
  · let p := promoteAt H d (legal_point hc) he
    exact p.append (StructuralGraft.separateAtVertices p.after (p.imageChoice D b |> choiceAddress D p.after.skeleton |>.1)
      p.inserted (p.imageChoice D b) (p.imageChoice D c))

private theorem separateAtFirst_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (he : (choiceAddress D H.skeleton b).2 = H.skeleton.level (choiceAddress D H.skeleton b).1) :
    SeparateGeometry D H b c (separateAtFirst D H b c hc) := by
  classical
  let a := choiceAddress D H.skeleton b
  let d := choiceAddress D H.skeleton c
  dsimp only [separateAtFirst]
  split
  next h => exact StructuralGraft.separateAtVertices_geometry H a.1 D d.1 b c (Prod.ext rfl he) (Prod.ext rfl h)
  next h =>
    let p := promoteAt H d (legal_point hc) h
    have hea : choiceAddress D H.skeleton b = (a.1,H.skeleton.level a.1) := Prod.ext rfl he
    have ea : choiceAddress D p.after.skeleton (p.imageChoice D b) =
        (p.keep.vertex a.1,p.after.skeleton.level (p.keep.vertex a.1)) :=
      (p.imageChoice_address D b hb).trans ((congrArg p.keep.point hea).trans (p.keep.keep_vertex _))
    let e := choiceAddress D p.after.skeleton (p.imageChoice D b)
    have hvertex : e.2 = p.after.skeleton.level e.1 := by simp only [e,ea]
    exact p.separate_of_after D b c hb hc (by simp [d])
      (StructuralGraft.separateAtVertices_geometry p.after e.1 D p.inserted
        (p.imageChoice D b) (p.imageChoice D c) (Prod.ext rfl hvertex)
        ((p.imageChoice_address D c hc).trans p.position))

private def separateOn {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hc : legalChoice D H.skeleton c) : AddressedAppend H := by
  let a := choiceAddress D H.skeleton b
  by_cases ha : a.2 = H.skeleton.level a.1
  · exact separateAtFirst D H b c hc
  · let p := promoteAt H a (legal_point hb) ha
    exact p.append (separateAtFirst D p.after (p.imageChoice D b) (p.imageChoice D c)
      (p.imageChoice_legal D c hc))

private theorem separateOn_geometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c) :
    SeparateGeometry D H b c (separateOn D H b c hb hc) := by
  classical
  dsimp only [separateOn]
  split
  next h => exact separateAtFirst_geometry D H b c hb hc h
  next h =>
    let p := promoteAt H (choiceAddress D H.skeleton b) (legal_point hb) h
    have e := (p.imageChoice_address D b hb).trans p.position
    have he : (choiceAddress D p.after.skeleton (p.imageChoice D b)).2 =
        p.after.skeleton.level (choiceAddress D p.after.skeleton (p.imageChoice D b)).1 := by rw [e]
    exact p.separate_of_after D b c hb hc (by simp)
      (separateAtFirst_geometry D p.after _ _ (p.imageChoice_legal D b hb) (p.imageChoice_legal D c hc) he)

private theorem measurable_cdf (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe

private theorem measurable_freeQuantile (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private def castChoice {v w : ℕ} (e : v = w) (b : AddressChoice w) : AddressChoice v :=
  e.symm ▸ b

private theorem cast_choiceAddress {v k : ℕ} (D : Trial) (H : HistoryTree k)
    (e : H.vertices = v) (b : AddressChoice v) :
    codeAddress (choiceAddress D H.skeleton (castChoice e b)) =
      codeAddress (choiceAddress D (e ▸ H.skeleton) b) := by
  cases e
  rfl

private theorem cast_legalChoice {v k : ℕ} (D : Trial) (H : HistoryTree k)
    (e : H.vertices = v) (b : AddressChoice v) :
    legalChoice D H.skeleton (castChoice e b) ↔ legalChoice D (e ▸ H.skeleton) b := by
  cases e
  rfl

private theorem measurable_address_from {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j)) :
    Measurable (fun p : I × AddressChoice v => codeAddress (choiceAddress D (T p.1) p.2)) := by

  let g (p : (I × Fin (v+1)) ⊕ (I × (Fin (v+1) × ℝ))) :=
    Sum.elim (fun z : I × Fin (v+1) => (z.2.val,(T z.1).level z.2))
      (fun z : I × (Fin (v+1) × ℝ) => (z.2.1.val,freeQuantile D z.2.2)) p
  have hg : Measurable g := by
    apply measurable_fun_sum
    · exact ((measurable_of_countable Fin.val).comp measurable_snd).prodMk
        (measurable_at measurable_snd (fun j => (hT j).comp measurable_fst))
    · exact ((measurable_of_countable Fin.val).comp measurable_snd.fst).prodMk
        ((measurable_freeQuantile D).comp measurable_snd.snd)
  let E := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  have he : (fun p : I × AddressChoice v => codeAddress (choiceAddress D (T p.1) p.2)) = g ∘ E := by
    funext z
    obtain ⟨x,b⟩ := z
    cases b <;> rfl
  rw [he]
  exact hg.comp E.measurable

private theorem measurable_legal_from {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j))
    (hP : ∀ j, Measurable (fun x => (T x).parent j)) :
    MeasurableSet {p : I × AddressChoice v | legalChoice D (T p.1) p.2} := by
  let E := MeasurableEquiv.prodSumDistrib I (Fin (v+1)) (Fin (v+1) × ℝ)
  let S : Set ((I × Fin (v+1)) ⊕ (I × (Fin (v+1) × ℝ))) :=
    {z | Sum.elim (fun _ => True) (fun p : I × (Fin (v+1) × ℝ) =>
      p.2.2 ∈ Ioo 0 (1-D.s) ∧ legalAddress (T p.1) (p.2.1,freeQuantile D p.2.2)) z}
  have hS : MeasurableSet S := by
    rw [measurableSet_sum_iff]
    refine ⟨MeasurableSet.univ,?_⟩
    let V := I × (Fin (v+1) × ℝ)
    have hn : Measurable (fun p : V => (T p.1).parent p.2.1) :=
      measurable_at measurable_snd.fst (fun j => (hP j).comp measurable_fst)
    have lo : Measurable (fun p : V => (T p.1).level ((T p.1).parent p.2.1)) :=
      measurable_at hn (fun j => (hT j).comp measurable_fst)
    have hi : Measurable (fun p : V => (T p.1).level p.2.1) :=
      measurable_at measurable_snd.fst (fun j => (hT j).comp measurable_fst)
    have hq : Measurable (fun p : V => freeQuantile D p.2.2) :=
      (measurable_freeQuantile D).comp measurable_snd.snd
    exact (measurable_snd.snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun hq hi).union ((measurableSet_lt (α := Level) lo hq).inter (measurableSet_lt (α := Level) hq hi)))
  have he : {p : I × AddressChoice v | legalChoice D (T p.1) p.2} = E ⁻¹' S := by
    ext ⟨x,b⟩
    cases b <;> rfl
  rw [he]
  exact E.measurable hS

private theorem rankKernel {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hT : ∀ j, Measurable (fun x => (T x).level j))
    (hP : ∀ j, Measurable (fun x => (T x).parent j))
    (hO : ∀ j, Measurable (fun x => outgoingCount (T x) j)) :
    ∃ K : Kernel I (AddressChoice v), IsSFiniteKernel K ∧ ∀ x, K x = addressRankMeasure D (T x) := by
  have hFin := freeRanks_finite D
  let emb (j : Fin (v+1)) (w : ℝ) : AddressChoice v := Sum.inr (j,w)
  have hEmb (j : Fin (v+1)) : Measurable (emb j) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  let weight (j : Fin (v+1)) (x : I) : ℝ≥0∞ :=
    ENNReal.ofReal (((outgoingCount (T x) j : ℝ)-1) * cdf D ((T x).level j))
  have hw (j : Fin (v+1)) : Measurable (weight j) :=
    (((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hO j)).sub measurable_const)).mul
      ((measurable_cdf D).comp (hT j))).ennreal_ofReal
  let atVertex (j : Fin (v+1)) := (Kernel.const I (Measure.dirac (Sum.inl j : AddressChoice v))).withDensity
    (fun x _ => weight j x)
  haveI (j : Fin (v+1)) : IsSFiniteKernel (atVertex j) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)
  let L (j : Fin (v+1)) (x : I) : Set ℝ := {w | legalAddress (T x) (j,freeQuantile D w)}
  let density (j : Fin (v+1)) (x : I) (w : ℝ) : ℝ≥0∞ := (L j x).indicator (fun _ => 1) w
  have hden (j : Fin (v+1)) : Measurable (Function.uncurry (density j)) := by
    let U := I × ℝ
    have lo : Measurable (fun z : U => (T z.1).level ((T z.1).parent j)) :=
      measurable_at ((hP j).comp measurable_fst) (fun i => (hT i).comp measurable_fst)
    have hi : Measurable (fun z : U => (T z.1).level j) := (hT j).comp measurable_fst
    have hq : Measurable (fun z : U => freeQuantile D z.2) := (measurable_freeQuantile D).comp measurable_snd
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator
      ((measurableSet_eq_fun hq hi).union ((measurableSet_lt (α := Level) lo hq).inter (measurableSet_lt (α := Level) hq hi)))
  let ranks (j : Fin (v+1)) := (Kernel.const I (freeRanks D.s)).withDensity (density j)
  haveI (j : Fin (v+1)) : IsSFiniteKernel (ranks j) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun x w => by
      by_cases h : w ∈ L j x <;> simp [density, h])
  let μ (j : Fin (v+1)) := atVertex j + (ranks j).map (emb j)
  let K := Kernel.sum μ
  haveI (j : Fin (v+1)) : IsSFiniteKernel (μ j) := by dsimp only [μ]; infer_instance
  refine ⟨K, inferInstance, fun x => ?_⟩
  change Kernel.sum μ x = _
  rw [Kernel.sum_apply, Measure.sum_fintype, addressRankMeasure]
  apply Finset.sum_congr rfl
  intro j _
  have hm (x : I) : MeasurableSet (L j x) :=
    (measurable_freeQuantile D) (show MeasurableSet
      ({(T x).level j} ∪ Ioo ((T x).level ((T x).parent j)) ((T x).level j)) from
      (measurableSet_singleton _).union measurableSet_Ioo)
  dsimp only [μ, atVertex, ranks, density]
  have hWh : Measurable (Function.uncurry (fun (x : I) (_ : AddressChoice v) => weight j x)) :=
    (hw j).comp measurable_fst
  have hr : (freeRanks D.s).withDensity (density j x) = (freeRanks D.s).restrict (L j x) := by
    change (freeRanks D.s).withDensity ((L j x).indicator (1 : ℝ → ℝ≥0∞)) = _
    exact withDensity_indicator_one (hm x)
  rw [add_apply, Kernel.map_apply _ (hEmb j),
    Kernel.withDensity_apply _ hWh, Kernel.const_apply, withDensity_const,
    Kernel.withDensity_apply _ (hden j), Kernel.const_apply, hr]

private theorem forkHistory_chart : HistoryChart forkHistory := by
  have hq : Measurable (fun q : physicalInterior => (q : Level)) := measurable_subtype_coe
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun _ : physicalInterior => nativeShape (forkTree 0))
    exact measurable_const
  · intro j
    match j with
    | 0 => exact measurable_const
    | 1 => exact hq
    | j + 2 => exact measurable_const
  · change Measurable (fun _ : physicalInterior => (3 : ℕ))
    exact measurable_const
  · intro j
    change Measurable (fun q : physicalInterior => forkHeight q ⟨min j 3, by omega⟩)
    generalize hj : (⟨min j 3, by omega⟩ : Fin 4) = i
    fin_cases i <;> first | exact measurable_const | exact hq
  · intro p
    unfold pointData
    change Measurable (fun q : physicalInterior => ((forkPoint q p).1.val, (forkPoint q p).2))
    unfold forkPoint
    split_ifs <;> first | exact measurable_const | exact measurable_const.prodMk hq

private structure AppendChart {I : Type} [MeasurableSpace I] {k l : ℕ}
    {H : I → HistoryTree k} (B : (x : I) → AddressedAppend (H x))
    (old : Fin k → Fin l) (pair : Fin l × Fin l) : Prop where
  arity : ∀ x, (B x).arity = l
  history : HistoryChart (fun x => arity x ▸ (B x).after)
  keep : ∀ x i, Fin.cast (arity x) ((B x).keep.spin i) = old i
  first : ∀ x, Fin.cast (arity x) (B x).first = pair.1
  second : ∀ x, Fin.cast (arity x) (B x).second = pair.2

private theorem AppendChart.restrictCases {I : Type} [MeasurableSpace I] {k l : ℕ}
    {H : I → HistoryTree k} {B : (x : I) → AddressedAppend (H x)}
    {old : Fin k → Fin l} {pair : Fin l × Fin l}
    {s : Set I} (hs : MeasurableSet s)
    (ha : AppendChart (fun x : s => B x) old pair)
    (hb : AppendChart (fun x : (sᶜ : Set I) => B x) old pair) :
    AppendChart B old pair := by
  have arity (x : I) : (B x).arity = l := by
    by_cases hx : x ∈ s
    · exact ha.arity ⟨x,hx⟩
    · exact hb.arity ⟨x,hx⟩
  refine ⟨arity, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact measurable_of_restrict_of_restrict_compl hs ha.history.native hb.history.native
  · intro j
    exact measurable_of_restrict_of_restrict_compl hs (ha.history.schedule j) (hb.history.schedule j)
  · exact measurable_of_restrict_of_restrict_compl hs ha.history.size hb.history.size
  · intro j
    exact measurable_of_restrict_of_restrict_compl hs (ha.history.vertex j) (hb.history.vertex j)
  · intro p
    exact measurable_of_restrict_of_restrict_compl hs (ha.history.point p) (hb.history.point p)
  · intro x j
    by_cases hx : x ∈ s
    · exact ha.keep ⟨x,hx⟩ j
    · exact hb.keep ⟨x,hx⟩ j
  · intro x
    by_cases hx : x ∈ s
    · exact ha.first ⟨x,hx⟩
    · exact hb.first ⟨x,hx⟩
  · intro x
    by_cases hx : x ∈ s
    · exact ha.second ⟨x,hx⟩
    · exact hb.second ⟨x,hx⟩

private theorem AppendChart.promote {I : Type} [MeasurableSpace I] {k l : ℕ}
    {H : I → HistoryTree k} {a : (x : I) → TreeAddress (H x).vertices}
    (P : (x : I) → Promotion (H x) (a x))
    {B : (x : I) → AddressedAppend (P x).after} {old : Fin k → Fin l}
    {pair : Fin l × Fin l} (h : AppendChart B old pair) :
    AppendChart (fun x => (P x).append (B x)) old pair := by
  refine ⟨h.arity,h.history,fun x j => ?_,h.first,h.second⟩
  change Fin.cast (h.arity x) ((B x).keep.spin ((P x).keep.spin j)) = _
  rw [(P x).spin]
  exact h.keep x j

private theorem oldFreshAtVertex_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) (i : Fin k)
    (b : (x : I) → AddressChoice (H x).vertices) :
    AppendChart (fun x => StructuralGraft.oldFreshAtVertex (H x) (a x) i (b x))
      Fin.castSucc (i.castSucc, Fin.last k) :=
  let h := append_chart hH ha
  ⟨fun _ => rfl, ⟨h.native,h.schedule,h.size,h.vertex,h.point⟩,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem separate_history_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a c : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) (hc : Measurable (fun x => (c x).val)) :
    HistoryChart (fun x => (StructuralGraft.separate (H x) (a x) (c x)).after) := by
  have h : Measurable (fun x => ((StructuralGraft.keep (H x) (a x)).vertex (c x)).val) := by
    simp_rw [keep_index_val]
    exact hc
  let Q := append_chart (append_chart hH ha) h
  exact ⟨Q.native,Q.schedule,Q.size,Q.vertex,Q.point⟩

private theorem separateAtVertices_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a c : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) (hc : Measurable (fun x => (c x).val))
    (b d : (x : I) → AddressChoice (H x).vertices) :
    AppendChart (fun x => StructuralGraft.separateAtVertices (H x) (a x) (c x) (b x) (d x))
      (Fin.castSucc ∘ Fin.castSucc) ((Fin.last k).castSucc, Fin.last (k+1)) :=
  let h := separate_history_chart hH ha hc
  ⟨fun _ => rfl, ⟨h.native,h.schedule,h.size,h.vertex,h.point⟩,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem sameAtVertex_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) (b : (x : I) → AddressChoice (H x).vertices) :
    AppendChart (fun x => StructuralGraft.sameAtVertex (H x) (a x) (b x))
      (Fin.castSucc ∘ Fin.castSucc) ((Fin.last k).castSucc, Fin.last (k+1)) :=
  let h := separate_history_chart hH ha ha
  ⟨fun _ => rfl, ⟨h.native,h.schedule,h.size,h.vertex,h.point⟩,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem oldFreshOn_appendChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H) (i : Fin k)
    {b : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x)))) :
    AppendChart (fun x => oldFreshOn D (H x) i (b x) (hb x)) Fin.castSucc (i.castSucc, Fin.last k) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  apply AppendChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have e (x : s) : oldFreshOn D (H x) i (b x) (hb x) =
        StructuralGraft.oldFreshAtVertex (H x) (a x).1 i (b x) := by
      unfold oldFreshOn
      exact dite_eq_left x.property
    simp_rw [e]
    exact oldFreshAtVertex_chart (hH.comp measurable_subtype_coe)
      (hB.fst.comp measurable_subtype_coe) i (fun x : s => b x)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have e (x : t) : oldFreshOn D (H x) i (b x) (hb x) =
        (p x).append (StructuralGraft.oldFreshAtVertex (p x).after (p x).inserted i (choiceAt (p x).inserted (b x))) := by
      unfold oldFreshOn
      exact dite_eq_right x.property
    simp_rw [e]
    exact AppendChart.promote p (oldFreshAtVertex_chart
      (promoteAt_chart (hH.comp measurable_subtype_coe) (a := fun x : t => a x)
        (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (hB.fst.comp measurable_subtype_coe) i _)

private theorem sameOn_appendChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x)))) :
    AppendChart (fun x => sameOn D (H x) (b x) (hb x))
      (Fin.castSucc ∘ Fin.castSucc) ((Fin.last k).castSucc, Fin.last (k+1)) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  apply AppendChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have e (x : s) : sameOn D (H x) (b x) (hb x) =
        StructuralGraft.sameAtVertex (H x) (a x).1 (b x) := by
      unfold sameOn
      exact dite_eq_left x.property
    simp_rw [e]
    exact sameAtVertex_chart (hH.comp measurable_subtype_coe)
      (hB.fst.comp measurable_subtype_coe) (fun x : s => b x)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have e (x : t) : sameOn D (H x) (b x) (hb x) =
        (p x).append (StructuralGraft.sameAtVertex (p x).after (p x).inserted (choiceAt (p x).inserted (b x))) := by
      unfold sameOn
      exact dite_eq_right x.property
    simp_rw [e]
    exact AppendChart.promote p (sameAtVertex_chart
      (promoteAt_chart (hH.comp measurable_subtype_coe) (a := fun x : t => a x)
        (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (hB.fst.comp measurable_subtype_coe) _)

private theorem separateAtFirst_appendChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b c : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x)) (hc : ∀ x, legalChoice D (H x).skeleton (c x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x))))
    (hC : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (c x)))) :
    AppendChart (fun x => separateAtFirst D (H x) (b x) (c x) (hc x))
      (Fin.castSucc ∘ Fin.castSucc) ((Fin.last k).castSucc, Fin.last (k+1)) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let d (x : I) := choiceAddress D (H x).skeleton (c x)
  let s : Set I := {x | (d x).2 = (H x).skeleton.level (d x).1}
  apply AppendChart.restrictCases (s := s) (measurable_atVertex hH hC)
  · have e (x : s) : separateAtFirst D (H x) (b x) (c x) (hc x) =
        StructuralGraft.separateAtVertices (H x) (a x).1 (d x).1 (b x) (c x) := by
      unfold separateAtFirst
      exact dite_eq_left x.property
    simp_rw [e]
    exact separateAtVertices_chart (hH.comp measurable_subtype_coe)
      (hB.fst.comp measurable_subtype_coe) (hC.fst.comp measurable_subtype_coe)
      (fun x : s => b x) (fun x : s => c x)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (d x) (legal_point (hc x)) x.property
    let u (x : t) := (choiceAddress D (p x).after.skeleton ((p x).imageChoice D (b x))).1
    have e (x : t) : separateAtFirst D (H x) (b x) (c x) (hc x) =
        (p x).append (StructuralGraft.separateAtVertices (p x).after (u x) (p x).inserted
          ((p x).imageChoice D (b x)) ((p x).imageChoice D (c x))) := by
      unfold separateAtFirst
      exact dite_eq_right x.property
    simp_rw [e]
    have hu : Measurable (fun x : t => (u x).val) :=
      (measurable_rankmark_image D (fun x : t => hc x) (fun x : t => hb x) (fun x => x.property)
        (hC.comp measurable_subtype_coe) (hB.comp measurable_subtype_coe)).fst
    exact AppendChart.promote p (separateAtVertices_chart
      (promoteAt_chart (hH.comp measurable_subtype_coe) (a := fun x : t => d x)
        (hC.comp measurable_subtype_coe) (fun x : t => legal_point (hc x)) (fun x => x.property))
      hu (hC.fst.comp measurable_subtype_coe) _ _)

private theorem separateOn_appendChart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) {H : I → HistoryTree k} (hH : HistoryChart H)
    {b c : (x : I) → AddressChoice (H x).vertices}
    (hb : ∀ x, legalChoice D (H x).skeleton (b x)) (hc : ∀ x, legalChoice D (H x).skeleton (c x))
    (hB : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (b x))))
    (hC : Measurable (fun x => codeAddress (choiceAddress D (H x).skeleton (c x)))) :
    AppendChart (fun x => separateOn D (H x) (b x) (c x) (hb x) (hc x))
      (Fin.castSucc ∘ Fin.castSucc) ((Fin.last k).castSucc, Fin.last (k+1)) := by
  let a (x : I) := choiceAddress D (H x).skeleton (b x)
  let s : Set I := {x | (a x).2 = (H x).skeleton.level (a x).1}
  apply AppendChart.restrictCases (s := s) (measurable_atVertex hH hB)
  · have e (x : s) : separateOn D (H x) (b x) (c x) (hb x) (hc x) =
        separateAtFirst D (H x) (b x) (c x) (hc x) := by
      unfold separateOn
      exact dite_eq_left x.property
    simp_rw [e]
    exact separateAtFirst_appendChart D (hH.comp measurable_subtype_coe)
      (fun x : s => hb x) (fun x : s => hc x)
      (hB.comp measurable_subtype_coe) (hC.comp measurable_subtype_coe)
  · let t := (sᶜ : Set I)
    let p (x : t) := promoteAt (H x) (a x) (legal_point (hb x)) x.property
    have e (x : t) : separateOn D (H x) (b x) (c x) (hb x) (hc x) =
        (p x).append (separateAtFirst D (p x).after ((p x).imageChoice D (b x)) ((p x).imageChoice D (c x))
          ((p x).imageChoice_legal D (c x) (hc x))) := by
      unfold separateOn
      exact dite_eq_right x.property
    simp_rw [e]
    exact AppendChart.promote p (separateAtFirst_appendChart D
      (promoteAt_chart (hH.comp measurable_subtype_coe) (a := fun x : t => a x)
        (hB.comp measurable_subtype_coe) (fun x : t => legal_point (hb x)) (fun x => x.property))
      (fun x => (p x).imageChoice_legal D (b x) (hb x)) (fun x => (p x).imageChoice_legal D (c x) (hc x))
      (measurable_rankmark_image D (fun x : t => hb x) (fun x : t => hb x) (fun x => x.property)
        (hB.comp measurable_subtype_coe) (hB.comp measurable_subtype_coe))
      (measurable_rankmark_image D (fun x : t => hb x) (fun x : t => hc x) (fun x => x.property)
        (hB.comp measurable_subtype_coe) (hC.comp measurable_subtype_coe)))

private theorem vertex_entered {k : ℕ} (H : HistoryTree k) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some d)
    (hne : (H.contraction.point p).1 ≠ 0) :
    ∃ r s j, fieldNodeDepth H.original.tree (r ++ [s]) = some j ∧
      (H.contraction.point (r ++ [s])).1 = (H.contraction.point p).1 ∧
      (H.contraction.point r).1 ≠ (H.contraction.point p).1 := by
  induction p using List.reverseRecOn generalizing d with
  | nil => exact (hne (congrArg Prod.fst H.contraction.root)).elim
  | append_singleton p s ih =>
    by_cases he : (H.contraction.point (p ++ [s])).1 = (H.contraction.point p).1
    · obtain ⟨e, he', _⟩ := Marked.fieldNodeDepth_prefix H.original.tree p [s] hp
      rw [he] at hne ⊢
      exact ih he' hne
    · exact ⟨p,s,d,hp,rfl,Ne.symm he⟩

private theorem HistoryChart.parent_at {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H)
    {i : (x : I) → Fin ((H x).vertices+1)} (hi : Measurable (fun x => (i x).val)) :
    Measurable (fun x => ((H x).skeleton.parent (i x)).val) := by
  apply measurable_to_countable'
  intro j
  let E (p : List FieldStep) (s : FieldStep) :=
    {x : I | (fieldNodeDepth (H x).original.tree (p ++ [s])).isSome = true ∧
      (pointData (H x) (p ++ [s])).1 = (i x).val ∧
      (pointData (H x) p).1 = j ∧ (i x).val ≠ j}
  have hm (p : List FieldStep) (s : FieldStep) : MeasurableSet (E p s) :=
    (measurableSet_eq_fun
      ((measurable_of_countable (fun t : NativeShape k =>
        (fieldNodeDepth t.2.1 (p ++ [s])).isSome)).comp hH.native) measurable_const).inter
      ((measurableSet_eq_fun (hH.point _).fst hi).inter
        ((measurableSet_eq_fun (hH.point _).fst measurable_const).inter
          (measurableSet_eq_fun hi measurable_const).compl))
  have he : {x | ((H x).skeleton.parent (i x)).val = j} =
      ({x | (i x).val = 0 ∧ j = 0} ∪ ⋃ p, ⋃ s, E p s) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · intro hj
      by_cases hz : i x = 0
      · have hj' := hj
        rw [hz, (H x).skeleton.rootParent] at hj'
        exact Or.inl ⟨congrArg Fin.val hz, hj'.symm⟩
      · obtain ⟨p,d,hp,hpoint⟩ := (H x).contraction.onto (i x)
        have hit := congrArg Prod.fst hpoint
        obtain ⟨r,s,e,he,hs,hn⟩ := vertex_entered (H x) p hp (hit ▸ hz)
        rw [hit] at hs hn
        obtain ⟨a,ha,_⟩ := Marked.fieldNodeDepth_prefix (H x).original.tree r [s] he
        have parent := (contractionIndexStep (H x).contraction r s ha he
          (fun hh => hn (hh.symm.trans hs))).2
        rw [hs] at parent
        exact Or.inr ⟨r,s,by rw [he]; rfl, congrArg Fin.val hs,
          (congrArg Fin.val parent).symm.trans hj, fun h => hn (Fin.ext ((congrArg Fin.val parent).symm.trans (hj.trans h.symm)))⟩
    · rintro (⟨hz,rfl⟩ | ⟨p,s,hvalid,he,hj,hn⟩)
      · rw [show i x = 0 from Fin.ext hz, (H x).skeleton.rootParent]
        rfl
      · obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp hvalid
        obtain ⟨a,ha,_⟩ := Marked.fieldNodeDepth_prefix (H x).original.tree p [s] hd
        have parent := (contractionIndexStep (H x).contraction p s ha hd
          (fun hh => hn (he.symm.trans ((congrArg Fin.val hh).trans hj)))).2
        rw [Fin.ext he] at parent
        exact (congrArg Fin.val parent).trans hj
  change MeasurableSet {x | ((H x).skeleton.parent (i x)).val = j}
  rw [he]
  exact ((measurableSet_eq_fun hi measurable_const).inter
    ((show Measurable (fun _ : I => j) from measurable_const) (measurableSet_singleton 0))).union
    (MeasurableSet.iUnion fun p =>
      MeasurableSet.iUnion fun s => hm p s)

private theorem HistoryChart.terminal_at {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) (i : Fin k) :
    Measurable (fun x => ((H x).skeleton.terminal i).val) := by
  let p (t : NativeShape k) := terminalNode t.2.1 (t.2.2 i)
  have hp := (measurable_of_countable p).comp hH.native
  have hm := measurable_at (g := fun p x => (pointData (H x) p).1) hp (fun p => (hH.point p).fst)
  have he (x : I) : (pointData (H x) (p (nativeShape (H x).original))).1 =
      ((H x).skeleton.terminal i).val := congrArg (fun a => a.1.val) ((H x).contraction.terminals i)
  simpa only [Function.comp_apply, he] using hm

private theorem measurable_fin_val {I : Type} [MeasurableSpace I] {n : ℕ} {f : I → Fin n}
    (h : Measurable (fun x => (f x).val)) : Measurable f := by
  apply measurable_to_countable'
  intro j
  exact measurableSet_eq_fun h (measurable_const (a := j.val)) |>.congr (by
    ext x
    exact Fin.ext_iff.symm)

private def carryNames {k l : ℕ} (e : Fin k → Fin l) :
    List (Fin k × Fin k) → List (Fin l × Fin l) :=
  List.map (Prod.map e e)

private abbrev Readout := (k : ℕ) → HistoryTree k → List (Fin k × Fin k) → ℝ

private def Charted (F : Readout) : Prop :=
  ∀ {I : Type} [MeasurableSpace I] {k : ℕ} {H : I → HistoryTree k},
    HistoryChart H → ∀ ps, Measurable (fun x => F k (H x) ps)

private def appendReadout (F : Readout) {k : ℕ} {H : HistoryTree k}
    (ps : List (Fin k × Fin k)) (B : AddressedAppend H) : ℝ :=
  F B.arity B.after (carryNames B.keep.spin ps ++ [(B.first,B.second)])

private theorem AppendChart.readout {I : Type} [MeasurableSpace I] {k l : ℕ}
    {H : I → HistoryTree k} {B : (x : I) → AddressedAppend (H x)}
    {old : Fin k → Fin l} {pair : Fin l × Fin l} (h : AppendChart B old pair)
    {F : Readout} (hF : Charted F) (ps : List (Fin k × Fin k)) :
    Measurable (fun x => appendReadout F ps (B x)) := by
  have he (x : I) : appendReadout F ps (B x) =
      F l (h.arity x ▸ (B x).after) (carryNames old ps ++ [pair]) := by
    generalize he : h.arity x = eq
    have ho := h.keep x
    have hf := h.first x
    have hs := h.second x
    rw [he] at ho hf hs
    cases eq
    unfold appendReadout
    simp only [Fin.cast_refl,id_eq] at ho hf hs
    rw [funext ho, hf, hs, Prod.eta]
  simp_rw [he]
  exact hF h.history _

private def chartSource {D : Trial} (S : SourceChoices D) : SourceChoices D :=
  fun k H =>
  { S k H with
    oldPair := reusePair H
    oldFresh := fun i b => if h : legalChoice D H.skeleton b then oldFreshOn D H i b h else (S k H).oldFresh i b
    same := fun b => if h : legalChoice D H.skeleton b then sameOn D H b h else (S k H).same b
    separate := fun b c => if h : legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c then
      separateOn D H b c h.1 h.2 else (S k H).separate b c }

private theorem chartSource_geometry {D : Trial} {S : SourceChoices D}
    (hS : RealizedSourceChoices D S) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    CanonicalAppendGeometry (chartSource S k H) := by
  have base := (hS k H hk).1
  refine ⟨reusePair_geometry H, ?_, ?_, ?_, base.2.2.2.2⟩
  · intro i b hb
    change OldFreshGeometry D H i b ((chartSource S k H).oldFresh i b)
    simpa only [chartSource, dite_eq_left hb] using oldFreshOn_geometry D H i b hb
  · intro b c hb hc
    change SeparateGeometry D H b c ((chartSource S k H).separate b c)
    simpa only [chartSource, dite_eq_left (And.intro hb hc)] using separateOn_geometry D H b c hb hc
  · intro b hb
    change SameGeometry D H b ((chartSource S k H).same b)
    simpa only [chartSource, dite_eq_left hb] using sameOn_geometry D H b hb

private def currentStep {D : Trial} (S : SourceChoices D) (F : Readout) : Readout :=
  fun k H ps => oldAndCurrentIntegral (D := D) H
    (fun u => appendReadout F ps (u.apply (S k H)))

private theorem history_nonempty {k : ℕ} (H : HistoryTree k) : 0 < k := by
  have leaf {d : ℕ} (T : FiniteTerminalGenealogy d) : Nonempty (SpinAddress T) := by
    induction T with
    | leaf => exact ⟨()⟩
    | fork _ _ h _ => exact h.map Sum.inl
    | advance _ h => exact h
  exact Nat.zero_lt_of_lt (H.original.labels.symm (leaf H.original.tree).some).isLt

private theorem measurable_zero_off {I : Type} [MeasurableSpace I]
    {s : Set I} (hs : MeasurableSet s) (f : I → ℝ)
    (hf : Measurable (fun x : s => f x)) :
    Measurable (fun x => if x ∈ s then f x else 0) := by
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · change Measurable (fun x : s => if ↑x ∈ s then f x else 0)
    have h : (fun x : s => if ↑x ∈ s then f x else 0) = fun x : s => f x :=
      funext fun x => ite_eq_left x.property
    rw [h]
    exact hf
  · have he : (fun x : (sᶜ : Set I) => if ↑x ∈ s then f x else 0) = fun _ => 0 :=
      funext fun x => ite_eq_right x.property
    change Measurable (fun x : (sᶜ : Set I) => if ↑x ∈ s then f x else 0)
    rw [he]
    exact measurable_const

private theorem currentStep_chart {D : Trial} (S : SourceChoices D) {F : Readout}
    (hF : Charted F) : Charted (currentStep (chartSource S) F) := by
  intro I _ k H hH ps
  apply measurable_fibers hH.size
  intro v
  let J := {x : I | (H x).vertices = v}
  let U (x : J) := H x
  have hU : HistoryChart U := hH.comp measurable_subtype_coe
  let T (x : J) : MarkedSkeleton v k := x.property ▸ (U x).skeleton
  have hT (j : Fin (v+1)) : Measurable (fun x => (T x).level j) := by
    have aux {v : ℕ} (H : HistoryTree k) (e : H.vertices = v) (j : Fin (v+1)) :
        (e ▸ H.skeleton : MarkedSkeleton v k).level j = vertexLevel H j.val := by
      subst v
      rw [vertexLevel, vertexIndex_val]
    simp_rw [T, aux]
    exact hU.vertex j.val
  have hP (j : Fin (v+1)) : Measurable (fun x => (T x).parent j) := by
    apply measurable_fin_val
    have aux {v : ℕ} (H : HistoryTree k) (e : H.vertices = v) (j : Fin (v+1)) :
        ((e ▸ H.skeleton : MarkedSkeleton v k).parent j).val =
          (H.skeleton.parent (vertexIndex H j.val)).val := by
      subst v
      rw [vertexIndex_val]
    simp_rw [T, aux]
    exact hU.parent_at ((measurable_of_countable (fun n : ℕ => min j.val n)).comp hU.size)
  have hL (i : Fin k) : Measurable (fun x => (T x).terminal i) := by
    apply measurable_fin_val
    have aux {v : ℕ} (H : HistoryTree k) (e : H.vertices = v) :
        ((e ▸ H.skeleton : MarkedSkeleton v k).terminal i).val = (H.skeleton.terminal i).val := by
      subst v
      rfl
    simp_rw [T, aux]
    exact hU.terminal_at i
  have hO (j : Fin (v+1)) : Measurable (fun x => outgoingCount (T x) j) := by
    let g (p : (Fin (v+1) → Fin (v+1)) × (Fin k → Fin (v+1))) :=
      (Finset.univ.filter (fun i => i ≠ 0 ∧ p.1 i = j)).card +
        (Finset.univ.filter (fun i => p.2 i = j)).card
    exact (measurable_of_countable g).comp
      ((Measurable.of_eval hP).prodMk (Measurable.of_eval hL))
  obtain ⟨K, hK, eK⟩ := rankKernel D T hT hP hO
  let A (x : J) := chartSource S k (U x)
  let b (x : J) := castChoice x.property
  let V := J × AddressChoice v
  let W := J × AddressChoice v × AddressChoice v
  let Z (x : J) (u : WithinMove (U x).vertices k) :=
    appendReadout F ps (u.apply (A x))
  let fa (i : Fin k) (z : V) :=
    if legalChoice D (T z.1) z.2 then Z z.1 (.oldFresh i (b z.1 z.2)) else 0
  let fs (z : V) :=
    if legalChoice D (T z.1) z.2 then Z z.1 (.same (b z.1 z.2)) else 0
  let fd (z : W) :=
    if legalChoice D (T z.1) z.2.1 ∧ legalChoice D (T z.1) z.2.2 then
      Z z.1 (.separate (b z.1 z.2.1) (b z.1 z.2.2)) else 0
  have haddr : Measurable (fun z : V =>
      codeAddress (choiceAddress D (U z.1).skeleton (b z.1 z.2))) := by
    simp_rw [b, cast_choiceAddress]
    exact measurable_address_from D T hT
  let s : Set V := {z | legalChoice D (T z.1) z.2}
  have hs : MeasurableSet s := measurable_legal_from D T hT hP
  have ha (i : Fin k) : Measurable (fa i) := by
    apply measurable_zero_off hs
    have hb (z : s) : legalChoice D (U z.val.1).skeleton (b z.val.1 z.val.2) :=
      (cast_legalChoice D _ z.val.1.property z.val.2).2 z.property
    have he (z : s) : Z z.val.1 (.oldFresh i (b z.val.1 z.val.2)) =
        appendReadout F ps (oldFreshOn D (U z.val.1) i (b z.val.1 z.val.2) (hb z)) := by
      simp only [Z, A, WithinMove.apply, chartSource, dite_eq_left (hb z)]
    simp_rw [he]
    exact (oldFreshOn_appendChart D (hU.comp (measurable_fst.comp measurable_subtype_coe)) i
      hb (haddr.comp measurable_subtype_coe)).readout hF ps
  have hsame : Measurable fs := by
    apply measurable_zero_off hs
    have hb (z : s) : legalChoice D (U z.val.1).skeleton (b z.val.1 z.val.2) :=
      (cast_legalChoice D _ z.val.1.property z.val.2).2 z.property
    have he (z : s) : Z z.val.1 (.same (b z.val.1 z.val.2)) =
        appendReadout F ps (sameOn D (U z.val.1) (b z.val.1 z.val.2) (hb z)) := by
      simp only [Z, A, WithinMove.apply, chartSource, dite_eq_left (hb z)]
    simp_rw [he]
    exact (sameOn_appendChart D (hU.comp (measurable_fst.comp measurable_subtype_coe))
      hb (haddr.comp measurable_subtype_coe)).readout hF ps
  let d : Set W := {z | legalChoice D (T z.1) z.2.1 ∧ legalChoice D (T z.1) z.2.2}
  let pr₁ (z : W) : V := (z.1,z.2.1)
  let pr₂ (z : W) : V := (z.1,z.2.2)
  have hp₁ : Measurable pr₁ := measurable_fst.prodMk measurable_snd.fst
  have hp₂ : Measurable pr₂ := measurable_fst.prodMk measurable_snd.snd
  have hd : MeasurableSet d := (hp₁ hs).inter (hp₂ hs)
  have hsep : Measurable fd := by
    let f (z : W) := Z z.1 (.separate (b z.1 z.2.1) (b z.1 z.2.2))
    have eq : fd = fun z => @ite ℝ (z ∈ d) (Classical.propDecidable _) (f z) 0 := by
      funext z
      by_cases h : z ∈ d
      · exact (ite_eq_left (show legalChoice D (T z.1) z.2.1 ∧ legalChoice D (T z.1) z.2.2 from h)).trans
          (ite_eq_left h).symm
      · exact (ite_eq_right (show ¬(legalChoice D (T z.1) z.2.1 ∧ legalChoice D (T z.1) z.2.2) from h)).trans
          (ite_eq_right h).symm
    rw [eq]
    refine measurable_zero_off hd f ?_
    change Measurable (fun z : d => Z z.val.1 (.separate (b z.val.1 z.val.2.1) (b z.val.1 z.val.2.2)))
    have hb (z : d) : legalChoice D (U z.val.1).skeleton (b z.val.1 z.val.2.1) :=
      (cast_legalChoice D _ z.val.1.property z.val.2.1).2 z.property.1
    have hc (z : d) : legalChoice D (U z.val.1).skeleton (b z.val.1 z.val.2.2) :=
      (cast_legalChoice D _ z.val.1.property z.val.2.2).2 z.property.2
    have he (z : d) : Z z.val.1 (.separate (b z.val.1 z.val.2.1) (b z.val.1 z.val.2.2)) =
        appendReadout F ps (separateOn D (U z.val.1) (b z.val.1 z.val.2.1)
          (b z.val.1 z.val.2.2) (hb z) (hc z)) := by
      simp only [Z, A, WithinMove.apply, chartSource, dite_eq_left (And.intro (hb z) (hc z))]
    simp_rw [he]
    exact (separateOn_appendChart D (hU.comp (measurable_fst.comp measurable_subtype_coe))
      hb hc ((haddr.comp hp₁).comp measurable_subtype_coe)
      ((haddr.comp hp₂).comp measurable_subtype_coe)).readout hF ps
  let pairSum (x : J) := ∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then Z x (.oldPair i j h) else 0
  have hpair : Measurable pairSum := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    split_ifs with h
    · let B (x : J) := (reusePair (U x) i j h).after
      have hB : HistoryChart B := ⟨hU.native,hU.schedule,hU.size,hU.vertex,hU.point⟩
      change Measurable (fun x => F k (B x) (carryNames id ps ++ [(i,j)]))
      exact hF hB _
    · exact measurable_const
  let L : Kernel V (AddressChoice v) := K.comap (Prod.fst : V → J) measurable_fst
  have hfa (i : Fin k) : Measurable (fun x => ∫ a, fa i (x,a) ∂K x) :=
    ((ha i).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hb : Measurable (fun z : V => ∫ c, fd (z.1,z.2,c) ∂L z) :=
    ((hsep.comp (show Measurable (fun z : (J × AddressChoice v) × AddressChoice v =>
      (z.1.1,z.1.2,z.2)) from measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable.integral_kernel_prod_right'
          (κ := L)).measurable
  have hfd : Measurable (fun x => ∫ a, ∫ c, fd (x,a,c) ∂K x ∂K x) :=
    hb.stronglyMeasurable.integral_kernel_prod_right' (κ := K) |>.measurable
  have hfs : Measurable (fun x => ∫ a,
      cdf D (choiceAddress D (U x).skeleton (b x a)).2 * fs (x,a) ∂K x) :=
    (((measurable_cdf D).comp haddr.snd).mul hsame).stronglyMeasurable.integral_kernel_prod_right'
      (κ := K) |>.measurable
  have hsum := (((hpair.sub ((Finset.measurable_sum Finset.univ (fun i _ => hfa i)).const_mul 2)).add hfd).add hfs)
  have he (x : J) : currentStep (chartSource S) F k (U x) ps =
      pairSum x - 2 * (∑ i, ∫ a, fa i (x,a) ∂K x) + (∫ a, ∫ c, fd (x,a,c) ∂K x ∂K x) +
        (∫ a, cdf D (choiceAddress D (U x).skeleton (b x a)).2 * fs (x,a) ∂K x) := by
    rw [eK]
    have hm : oldAndCurrentIntegral (D := D) (U x) (Z x) =
        oldAndCurrentIntegral (D := D) (U x) (fun u =>
          if currentMoveLegal (D := D) (U x) u then Z x u else 0) := by
      apply oldAndCurrentIntegral_congr _ (history_nonempty (U x))
      intro u hu
      exact (ite_eq_left hu).symm
    change oldAndCurrentIntegral (D := D) (U x) (Z x) = _
    rw [hm]
    have aux {v : ℕ} (H : HistoryTree k) (e : H.vertices = v)
        (z : WithinMove H.vertices k → ℝ) :
        let T : MarkedSkeleton v k := e ▸ H.skeleton
        let μ := addressRankMeasure D T
        oldAndCurrentIntegral (D := D) H (fun u =>
          if currentMoveLegal (D := D) H u then z u else 0) =
          (∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then z (.oldPair i j h) else 0) -
          2 * (∑ i, ∫ a, if legalChoice D T a then z (.oldFresh i (castChoice e a)) else 0 ∂μ) +
          (∫ a, ∫ c, if legalChoice D T a ∧ legalChoice D T c then
            z (.separate (castChoice e a) (castChoice e c)) else 0 ∂μ ∂μ) +
          (∫ a, cdf D (choiceAddress D H.skeleton (castChoice e a)).2 *
            (if legalChoice D T a then z (.same (castChoice e a)) else 0) ∂μ) := by
      subst v
      simp only [oldAndCurrentIntegral, castChoice, currentMoveLegal]
      congr 3
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i ≠ j
        · simp only [dite_eq_left h]
          exact ite_eq_left True.intro
        · simp only [dite_eq_right h]
      · funext a
        apply integral_congr_ae
        exact .of_forall (fun c => by
          by_cases h : legalChoice D H.skeleton a ∧ legalChoice D H.skeleton c
          · exact (ite_eq_left h).trans (ite_eq_left h).symm
          · exact (ite_eq_right h).trans (ite_eq_right h).symm)
    exact aux (U x) x.property (Z x)
  change Measurable (fun x : J => currentStep (chartSource S) F k (U x) ps)
  simp_rw [he]
  exact hsum

private def pairSlot {k : ℕ} (p a b : Fin k × Fin k) : Fin 3 → Fin k × Fin k
  | 0 => p
  | 1 => a
  | _ => b

private def spinRead {m k : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (f : (Fin k → Configuration m) → ℝ) : ℝ :=
  ∫ z : Marked.RawSample m G.tree, f (fun i => spinAt (G.labels i) z.2) ∂rawLaw R G.level G.tree

private theorem measurable_spinRead_map {m k : ℕ} (G : OriginalTree k) :
    Measurable (fun (z : Marked.RawSample m G.tree) i => spinAt (G.labels i) z.2) :=
  Measurable.of_eval (fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)

private theorem spinRead_congr {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (hk : 0 < k) (G : OriginalTree k) (J : OriginalTree l) (e : Fin k ≃ Fin l)
    (h : ∀ i j, pairMeet G (i,j) = pairMeet J (e i,e j))
    (f : (Fin k → Configuration m) → ℝ) (g : (Fin l → Configuration m) → ℝ)
    (hfg : ∀ σ, f (σ ∘ e) = g σ) :
    spinRead R G f = spinRead R J g := by
  let K : OriginalTree k := ⟨J.depth,J.tree,J.level,J.schedule,e.trans J.labels⟩
  have law := matchLabelledAncestorLevels_of_deps m k R hR hk G K h
  have integ (J : OriginalTree k) :
      (∫ σ, f σ ∂(rawLaw R J.level J.tree).map
        (fun z i => spinAt (E := VectorBrownianSample m) (J.labels i) z.2)) = spinRead R J f :=
    integral_map (measurable_spinRead_map (m := m) J).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable
  rw [← integ G, law, integ K]
  apply integral_congr_ae
  filter_upwards [] with z
  let σ (i : Fin l) := spinAt (E := VectorBrownianSample m) (J.labels i) z.2
  exact hfg σ

private def scalarRead (D : Trial) {k : ℕ} (G : OriginalTree k)
    (p a b : Fin k × Fin k) : ℝ :=
  reservedScalarCumulantOnScheduleV5 D G.tree G.level
    (fun i => (G.labels (pairSlot p a b i).1,G.labels (pairSlot p a b i).2))

private def physicalRead (D : Trial) {k : ℕ} (G : OriginalTree k) (a b : Fin k × Fin k) : ℝ :=
  spinRead (physicalRow D) G (fun σ => physicalRawPair D G a σ * physicalRawPair D G b σ)

private theorem physicalSourceMoment_raw {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (i j : Fin k) :
    physicalSourceMoment D X i j (fun _ => 1) = physicalRead D X.history.original X.first X.second := by
  let G := X.history.original
  let path : Fin 3 → Fin X.arity := fun a =>
    if a = 0 then X.original i else if a = 1 then X.first.1 else X.second.1
  let level : Fin 3 → Level := fun a => if a = 0 then pairMeet G (X.original i,X.original j)
    else if a = 1 then pairMeet G X.first else pairMeet G X.second
  let read (y : Marked.RawSample D.N G.tree) : ObservedTreeSample D.N X.arity 3 :=
    (y.1, (fun a => spinAt (G.labels a) y.2),
      (fun a => fieldAlong (physicalRow D) G.level G.tree (G.labels (path a)) 0 y.2 (level a)))
  have hr : Measurable read := measurable_fst.prodMk ((measurable_spinRead_map G).prodMk
    (Measurable.of_eval fun a => (measurable_fieldAlong _ _ _ _ _).comp
      (measurable_const.prodMk measurable_snd)))
  let f (σ : Fin X.arity → Configuration D.N) :=
    physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
  change (∫ y, 1 * physicalRawPair D G X.first y.2.1 * physicalRawPair D G X.second y.2.1
    ∂(rawLaw (physicalRow D) G.level G.tree).map read) = _
  simp only [one_mul]
  exact integral_map hr.aemeasurable
    ((measurable_of_finite f).comp measurable_snd.fst).aestronglyMeasurable

private theorem physicalRead_chart {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (row : RowKernelStatement) (G : OriginalTree k) (a b : Fin k × Fin k)
    (q : I → ℕ → Level) (hq : ∀ j, Measurable (fun x => q x j))
    (ok : ∀ x, Antitone (q x) ∧ q x 0 = 1 ∧ q x G.depth = 0) :
    Measurable (fun x => physicalRead D {G with level := q x, schedule := ok x} a b) := by
  let R := physicalRow D
  have hR := physicalSourceRow_admissible D
  let K : Kernel I (Marked.RawSample D.N G.tree) := ⟨_, scheduledRawLaw R hR q hq G.tree⟩
  have hK : IsMarkovKernel K := ⟨fun x =>
    (row D.N R hR).2.2.2.2.2.2.2 G.depth _ G.tree (ok x).2.1 (ok x).1 (ok x).2.2⟩
  let P (x : I) : OriginalTree k := {G with level := q x, schedule := ok x}
  let Z (z : I × Marked.RawSample D.N G.tree) (ab : Fin k × Fin k) :=
    physicalRawPair D (P z.1) ab (fun i => spinAt (G.labels i) z.2.2)
  have hO : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable
  have hZ (ab : Fin k × Fin k) : Measurable (fun z => Z z ab) := by
    let meet := observationCommonLevel G.tree (G.labels ab.1) (G.labels ab.2)
    let o (σ : Fin k → Configuration D.N) := overlap D.N (σ ab.1) (σ ab.2)
    exact ((measurable_of_finite o).comp ((measurable_spinRead_map G).comp measurable_snd)).sub
      (hO.comp ((hq meet).comp measurable_fst))
  exact ((hZ a).mul (hZ b)).stronglyMeasurable.integral_kernel_prod_right' (κ := K) |>.measurable

private def taggedReadout (D : Trial) : Readout
  | _, H, [p,a,b] =>
    if H.testedVertex a = H.testedVertex p ∧ H.testedVertex b = H.testedVertex p then
      scalarRead D H.original p a b * physicalRead D H.original a b else 0
  | _, _, _ => 0

private theorem HistoryChart.tested_at {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (hH : HistoryChart H) (a : Fin k × Fin k) :
    Measurable (fun x => ((H x).testedVertex a).val) := by
  let cp (s : NativeShape k) := commonFieldPath s.2.1 (s.2.2 a.1) (s.2.2 a.2)
  exact measurable_at ((measurable_of_countable cp).comp hH.native) (fun p => (hH.point p).fst)

private theorem taggedReadout_chart (D : Trial) (hrow : RowKernelStatement)
    (hS : AdmissibleRow (responseScalarRow D)) (hv : Measurable (varianceMap D)) :
    Charted (taggedReadout D) := by
  intro I _ k H hH ps
  rcases ps with _ | ⟨p, _ | ⟨a, _ | ⟨b, _ | ⟨d,ds⟩⟩⟩⟩
  any_goals exact measurable_const
  apply Measurable.ite
    ((measurableSet_eq_fun (hH.tested_at a) (hH.tested_at p)).inter
      (measurableSet_eq_fun (hH.tested_at b) (hH.tested_at p)) |>.congr (by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, Fin.val_inj]))
    _ measurable_const
  apply measurable_fibers hH.native
  intro s
  let J := {x : I | nativeShape (H x).original = s}
  by_cases he : Nonempty J
  · let x₀ := he.some
    let G := (H x₀).original
    have hs (x : J) : nativeShape (H x).original = nativeShape G :=
      x.property.trans x₀.property.symm
    let ok (x : J) : Antitone (H x).original.level ∧ (H x).original.level 0 = 1 ∧
        (H x).original.level G.depth = 0 :=
      ⟨(H x).original.schedule.1, (H x).original.schedule.2.1,
        by rw [← show (H x).original.depth = G.depth from congrArg Sigma.fst (hs x)]
           exact (H x).original.schedule.2.2⟩
    let JG (x : J) : OriginalTree k := {G with level := (H x).original.level, schedule := ok x}
    have hG (x : J) : JG x = (H x).original := native_retime_eq (H x).original G (hs x) (ok x)
    change Measurable (fun x : J => scalarRead D (H x).original p a b * physicalRead D (H x).original a b)
    let q (x : J) := (H x).original.level
    have hq (j : ℕ) : Measurable (fun x : J => q x j) :=
      (hH.schedule j).comp measurable_subtype_coe
    let pair (i : Fin 3) : SpinAddress G.tree × SpinAddress G.tree :=
      (G.labels (pairSlot p a b i).1,G.labels (pairSlot p a b i).2)
    have hsc : Measurable (fun x : J => scalarRead D (JG x) p a b) := by
      change Measurable (fun x : J => reservedScalarCumulantOnScheduleV5 D G.tree (q x) pair)
      exact measurable_reservedScalarCumulantOnScheduleV5 D hS hv G.tree q hq pair
    have hph : Measurable (fun x : J => physicalRead D (JG x) a b) :=
      physicalRead_chart D hrow G a b q hq ok
    have h : (fun x : J => scalarRead D (JG x) p a b * physicalRead D (JG x) a b) =
        fun x : J => scalarRead D (H x).original p a b * physicalRead D (H x).original a b := by
      funext x
      rw [hG x]
    exact h ▸ hsc.mul hph
  · let _ : IsEmpty J := not_nonempty_iff.mp he
    exact measurable_of_empty _

private theorem pairMeet_relabel {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (i j : Fin k) :
    pairMeet H.original (i,j) = pairMeet J.original (R.spin i,R.spin j) := by
  rw [pairMeet, pairMeet, sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩,
    sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩]
  have eq := R.addressMeet_eq (H.skeleton.terminal i,1) (H.skeleton.terminal j,1)
  change addressMeet J.skeleton (R.vertex (H.skeleton.terminal i),1)
    (R.vertex (H.skeleton.terminal j),1) = _ at eq
  rw [R.terminal, R.terminal] at eq
  exact eq.symm

private def InvariantReadout (F : Readout) : Prop :=
  ∀ {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (ps : List (Fin k × Fin k)),
    F k H ps = F l J (carryNames R.spin ps)

private theorem taggedReadout_invariant (D : Trial) (clock : VarianceClockGeometry D)
    (hS : AdmissibleRow (responseScalarRow D)) : InvariantReadout (taggedReadout D) := by
  intro k l H J R ps
  rcases ps with _ | ⟨p, _ | ⟨a, _ | ⟨b, _ | ⟨d,ds⟩⟩⟩⟩
  any_goals rfl
  let e := R.spin
  let mapPair := Prod.map e e
  have hmask (s t : Fin k × Fin k) : H.testedVertex s = H.testedVertex t ↔
      J.testedVertex (mapPair s) = J.testedVertex (mapPair t) := by
    rw [← R.vertex.apply_eq_iff_eq]
    rcases s with ⟨i,j⟩
    rcases t with ⟨k,l⟩
    exact (R.testedVertex_eq i j).symm ▸ (R.testedVertex_eq k l).symm ▸ Iff.rfl
  change (if H.testedVertex a = H.testedVertex p ∧ H.testedVertex b = H.testedVertex p
    then scalarRead D H.original p a b * physicalRead D H.original a b else 0) =
    if J.testedVertex (mapPair a) = J.testedVertex (mapPair p) ∧
      J.testedVertex (mapPair b) = J.testedVertex (mapPair p)
    then scalarRead D J.original (mapPair p) (mapPair a) (mapPair b) *
      physicalRead D J.original (mapPair a) (mapPair b) else 0
  have mask := and_congr (hmask a p) (hmask b p)
  by_cases ht : H.testedVertex a = H.testedVertex p ∧ H.testedVertex b = H.testedVertex p
  swap
  · rw [ite_eq_right ht, ite_eq_right (fun h => ht (mask.mpr h))]
  rw [ite_eq_left ht, ite_eq_left (mask.mp ht)]
  apply congrArg₂ (· * ·)
  · let G := ReservedClassTermRelabelV6.imageOriginal D H.original clock
    let L := ReservedClassTermRelabelV6.imageOriginal D J.original clock
    have hm (i j : Fin k) : pairMeet G (i,j) = pairMeet L (e i,e j) :=
      congrArg (varianceMap D) (pairMeet_relabel R i j)
    have slots (n : Fin 3) : mapPair (pairSlot p a b n) =
        pairSlot (mapPair p) (mapPair a) (mapPair b) n := by fin_cases n <;> rfl
    have block (B : Finset (Fin 3)) :
        reservedScalarMomentOnScheduleV5 D H.original.tree H.original.level
          (fun i => (H.original.labels (pairSlot p a b i).1,H.original.labels (pairSlot p a b i).2)) B =
        reservedScalarMomentOnScheduleV5 D J.original.tree J.original.level
          (fun i => (J.original.labels (pairSlot (mapPair p) (mapPair a) (mapPair b) i).1,
            J.original.labels (pairSlot (mapPair p) (mapPair a) (mapPair b) i).2)) B := by
      let f (σ : Fin k → Configuration 1) :=
        ∏ i ∈ B, Paper.spinSign (σ (pairSlot p a b i).1 0) *
          Paper.spinSign (σ (pairSlot p a b i).2 0)
      let g (σ : Fin l → Configuration 1) :=
        ∏ i ∈ B, Paper.spinSign (σ (pairSlot (mapPair p) (mapPair a) (mapPair b) i).1 0) *
          Paper.spinSign (σ (pairSlot (mapPair p) (mapPair a) (mapPair b) i).2 0)
      change spinRead (responseScalarRow D) G f = spinRead (responseScalarRow D) L g
      refine spinRead_congr (responseScalarRow D) hS (history_nonempty H) G L e hm f g ?_
      intro σ
      dsimp only [f,g]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← slots]
      rfl
    simp only [scalarRead, reservedScalarCumulantOnScheduleV5, block]
  · apply spinRead_congr _ (physicalSourceRow_admissible D) (history_nonempty H)
      H.original J.original e (pairMeet_relabel R)
    intro σ
    have hm (s : Fin k × Fin k) : pairMeet H.original s = pairMeet J.original (mapPair s) :=
      pairMeet_relabel R s.1 s.2
    simp only [physicalRawPair, hm, Function.comp_apply, mapPair, Prod.map_fst, Prod.map_snd]

private theorem currentIntegral_relabel {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : WithinMove H.vertices k → ℝ) (G : WithinMove J.vertices l → ℝ)
    (h : ∀ u, currentMoveLegal (D := D) H u → F u = G (u.mapNamesV6 R.spin R.rankEquiv)) :
    oldAndCurrentIntegral (D := D) H F = oldAndCurrentIntegral (D := D) J G := by
  rw [oldAndCurrentIntegral_congr H (history_nonempty H) h]
  let μ := addressRankMeasure D H.skeleton
  let ν := addressRankMeasure D J.skeleton
  let e : AddressChoice H.vertices ≃ᵐ AddressChoice J.vertices :=
    ⟨R.rankEquiv,R.measurable_rankEquiv,
      (measurable_inl.comp (measurable_of_finite R.vertex.symm)).sumElim
        (measurable_inr.comp (((measurable_of_finite R.vertex.symm).comp measurable_fst).prodMk measurable_snd))⟩
  have integ (f : AddressChoice J.vertices → ℝ) : (∫ a, f (R.rankEquiv a) ∂μ) = ∫ b, f b ∂ν :=
    MeasurePreserving.integral_comp' (f := e) ⟨e.measurable, R.addressRankMeasure_map D⟩ f
  have pair (i j : Fin k) :
      (if ne : i ≠ j then G ((WithinMove.oldPair i j ne).mapNamesV6 R.spin R.rankEquiv) else 0) =
      if ne : R.spin i ≠ R.spin j then G (.oldPair (R.spin i) (R.spin j) ne) else 0 := by
    by_cases ne : i = j
    · simp [ne]
    · simp [ne, R.spin.injective.ne ne, WithinMove.mapNamesV6]
  let P (i j : Fin l) := if ne : i ≠ j then G (.oldPair i j ne) else 0
  have hp : (∑ i : Fin k, ∑ j : Fin k, if ne : i ≠ j then
      G ((WithinMove.oldPair i j ne).mapNamesV6 R.spin R.rankEquiv) else 0) =
      ∑ i : Fin l, ∑ j : Fin l, P i j := by
    simp only [pair]
    change (∑ i : Fin k, ∑ j : Fin k, P (R.spin i) (R.spin j)) = _
    calc
      _ = ∑ i : Fin k, ∑ j : Fin l, P (R.spin i) j :=
        Finset.sum_congr rfl (fun i _ => Equiv.sum_comp R.spin (P (R.spin i)))
      _ = _ := Equiv.sum_comp R.spin (fun i => ∑ j, P i j)
  have hf : (∑ i : Fin k, ∫ a, G (.oldFresh (R.spin i) (R.rankEquiv a)) ∂μ) =
      ∑ i : Fin l, ∫ a, G (.oldFresh i a) ∂ν := by
    calc
      _ = ∑ i : Fin k, ∫ a, G (.oldFresh (R.spin i) a) ∂ν :=
        Finset.sum_congr rfl (fun i _ => integ (fun a => G (.oldFresh (R.spin i) a)))
      _ = _ := Equiv.sum_comp R.spin (fun i => ∫ a, G (.oldFresh i a) ∂ν)
  have hs : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same (R.rankEquiv a)) ∂μ) =
      ∫ a, cdf D (choiceAddress D J.skeleton a).2 * G (.same a) ∂ν := by
    simp only [R.rankLevel D]
    exact integ (fun a => cdf D (choiceAddress D J.skeleton a).2 * G (.same a))
  have hd : (∫ a, ∫ b, G (.separate (R.rankEquiv a) (R.rankEquiv b)) ∂μ ∂μ) =
      ∫ a, ∫ b, G (.separate a b) ∂ν ∂ν := by
    calc
      _ = ∫ a, ∫ b, G (.separate (R.rankEquiv a) b) ∂ν ∂μ := by
        apply integral_congr_ae
        exact .of_forall (fun a => integ (fun b => G (.separate (R.rankEquiv a) b)))
      _ = _ := integ (fun a => ∫ b, G (.separate a b) ∂ν)
  unfold oldAndCurrentIntegral
  rw [hp]
  simp only [WithinMove.mapNamesV6]
  rw [show addressRankMeasure D H.skeleton = μ from rfl,
    show addressRankMeasure D J.skeleton = ν from rfl, hf, hd, hs]

private theorem currentStep_invariant {D : Trial} {S T : SourceChoices D}
    (hS : ∀ k H, 0 < k → CanonicalAppendGeometry (S k H))
    (hT : ∀ k H, 0 < k → CanonicalAppendGeometry (T k H))
    {F G : Readout}
    (hF : ∀ {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
      (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (ps : List (Fin k × Fin k)),
      F k H ps = G l J (carryNames R.spin ps)) :
    ∀ {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
      (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (ps : List (Fin k × Fin k)),
      currentStep S F k H ps = currentStep T G l J (carryNames R.spin ps) := by
  intro k l H J R ps
  apply currentIntegral_relabel R
  intro u hu
  have hlegal : ReservedMoveLegalV4 D H u := by
    cases u <;> first | exact hu | exact hu.elim
  let U := u.apply (S k H)
  let V := (u.mapNamesV6 R.spin R.rankEquiv).apply (T l J)
  let E := reservedCanonicalMoveRelabelV9 R (S k H) (T l J)
    (hS k H (history_nonempty H)) (hT l J (history_nonempty J)) u hlegal
  change appendReadout F ps U = appendReadout G (carryNames R.spin ps) V
  rw [appendReadout, appendReadout, hF E.geometry]
  have kept (i : Fin k) : E.geometry.spin (U.keep.spin i) = V.keep.spin (R.spin i) := E.keepSpin i
  have p₁ : E.geometry.spin U.first = V.first := E.first
  have p₂ : E.geometry.spin U.second = V.second := E.second
  have same : (Prod.map E.geometry.spin E.geometry.spin ∘ Prod.map U.keep.spin U.keep.spin) =
      (Prod.map V.keep.spin V.keep.spin ∘ Prod.map R.spin R.spin) := by
    funext a
    exact Prod.ext (kept a.1) (kept a.2)
  simp only [carryNames, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Prod.map_apply, p₁, p₂, same]
  rfl

private theorem forkRelabel (q : physicalInterior) (H : HistoryTree 2)
    (orig : IsSingleForkOriginal q H.original) (mark : NamedOriginalFork H 0 [.advance]) :
    ∃ R : ReservedSkeletonRelabelV7 H.skeleton (forkHistory q).skeleton, ∀ i, R.spin i = i := by
  obtain ⟨_, hG⟩ := orig
  obtain ⟨M, _, _, _, hM⟩ := mark
  let f : Fin 4 → Fin (H.vertices+1) := ![0,M.vertex,H.skeleton.terminal 0,H.skeleton.terminal 1]
  have nd (i : Fin 6) : fieldNodeDepth H.original.tree (forkPath i) = some (forkDepth i).val := by
    rw [hG]
    exact forkDepth_eq i
  have hsplit : H.skeleton.level M.vertex = q := by
    have h := (H.contraction.location _ _ (nd 1)).2
    change (H.contraction.point [.advance]).2 = H.original.level 1 at h
    rw [hM, hG] at h
    exact h
  have hlev (j : Fin 4) : H.skeleton.level (f j) = forkHeight q j := by
    fin_cases j
    · exact H.skeleton.rootLevel
    · exact hsplit
    · exact H.skeleton.ends 0
    · exact H.skeleton.ends 1
  have pc (s : FieldStep) (i : Fin 6) (hs : forkPath 1 ++ [s] = forkPath i)
      (hd : (forkDepth i).val = 1) :
      H.contraction.point (forkPath i) = (f 1, forkHeight q 1) := by
    have h := H.contraction.edge (forkPath 1) s 1 1 (nd 1) (by rw [hs, ← hd]; exact nd i)
    rw [ite_eq_left rfl, hs] at h
    change H.contraction.point (forkPath i) = H.contraction.point [.advance] at h
    rw [h, hM]
    exact Prod.ext rfl hsplit
  have pts (i : Fin 6) :
      H.contraction.point (forkPath i) = (f (forkVertex i), forkHeight q (forkVertex i)) := by
    fin_cases i
    · exact H.contraction.root
    · exact hM.trans (Prod.ext rfl hsplit)
    · exact pc .left 2 rfl rfl
    · have he : forkPath 3 = terminalNode H.original.tree (H.original.labels 0) := by rw [hG]; rfl
      change H.contraction.point (forkPath 3) = (H.skeleton.terminal 0,1)
      rw [he, H.contraction.terminals]
    · exact pc .right 4 rfl rfl
    · have he : forkPath 5 = terminalNode H.original.tree (H.original.labels 1) := by rw [hG]; rfl
      change H.contraction.point (forkPath 5) = (H.skeleton.terminal 1,1)
      rw [he, H.contraction.terminals]
  have edge (i j : Fin 6) (s : FieldStep) (hs : forkPath i ++ [s] = forkPath j)
      (hn : f (forkVertex j) ≠ f (forkVertex i)) :
      H.skeleton.parent (f (forkVertex j)) = f (forkVertex i) := by
    have h := (contractionIndexStep H.contraction (forkPath i) s (nd i)
      (hs.symm ▸ nd j) (by rw [hs, pts, pts]; exact hn)).2
    rwa [hs, pts, pts] at h
  have hp (j : Fin 4) : H.skeleton.parent (f j) = f (forkParent j) := by
    have hne (a b : Fin 4) (hn : forkHeight q a ≠ forkHeight q b) : f a ≠ f b :=
      fun h => hn ((hlev a).symm.trans ((congrArg H.skeleton.level h).trans (hlev b)))
    fin_cases j
    · exact H.skeleton.rootParent
    · exact edge 0 1 .advance rfl (hne 1 0 (show (0 : Level) < q from q.property.1).ne')
    · exact edge 2 3 .advance rfl (hne 2 1 (show (q : Level) < 1 from q.property.2).ne')
    · exact edge 4 5 .advance rfl (hne 3 1 (show (q : Level) < 1 from q.property.2).ne')
  have hterm : H.skeleton.terminal 0 ≠ H.skeleton.terminal 1 := by
    intro e
    have ht := sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ 0 1
    rw [e] at ht
    have eq : meetLevel H.original.level (H.original.labels 0) (H.original.labels 1) = q := by
      rw [hG]
      rfl
    rw [eq, show addressMeet H.skeleton (H.skeleton.terminal 1,1)
      (H.skeleton.terminal 1,1) = 1 from by simp [addressMeet]] at ht
    exact (show (q : Level) < 1 from q.property.2).ne ht
  have inj : Injective f := by
    intro i j h
    have he := (hlev i).symm.trans ((congrArg H.skeleton.level h).trans (hlev j))
    have hq0 : (0 : Level) ≠ q := (show (0 : Level) < q from q.property.1).ne
    have hq1 : (q : Level) ≠ 1 := (show (q : Level) < 1 from q.property.2).ne
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hq0 he).elim | exact (hq0 he.symm).elim |
      exact (hq1 he).elim | exact (hq1 he.symm).elim |
      exact (zero_ne_one he).elim | exact (zero_ne_one he.symm).elim |
      exact (hterm h).elim | exact (hterm h.symm).elim
  have surj : Surjective f := by
    intro i
    obtain ⟨p,d,hp,hpi⟩ := H.contraction.onto i
    rw [hG] at hp
    obtain ⟨j,rfl,_⟩ := forkPath_complete hp
    exact ⟨forkVertex j, congrArg Prod.fst ((pts j).symm.trans hpi)⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  have root : e.symm 0 = 0 := e.symm_apply_eq.mpr rfl
  refine ⟨⟨e.symm,Equiv.refl _,root,?_,?_,?_⟩, fun _ => rfl⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    change e.symm (H.skeleton.parent (e j)) = forkParent (e.symm (e j))
    have eq : H.skeleton.parent (e j) = e (forkParent j) := hp j
    rw [eq, e.symm_apply_apply, e.symm_apply_apply]
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    change H.skeleton.level (e j) = forkHeight q (e.symm (e j))
    rw [e.symm_apply_apply]
    exact hlev j
  · intro i
    have he : e (forkTerminal i) = H.skeleton.terminal i := by fin_cases i <;> rfl
    change e.symm (H.skeleton.terminal i) = forkTerminal i
    rw [← he,e.symm_apply_apply]

private def HasTag {k : ℕ} (H : HistoryTree k) (p : Fin k × Fin k) (q : Level) : Prop :=
  atOriginalTag H p q ∧
    ∀ m ∈ H.marks, m.rank = none → m.vertex = H.testedVertex p

private theorem tag_iff_testedVertex {k : ℕ} {H : HistoryTree k} {p : Fin k × Fin k}
    {q : Level} (hp : HasTag H p q) (a : Fin k × Fin k) :
    atOriginalTag H a q ↔ H.testedVertex a = H.testedVertex p := by
  rcases a with ⟨i,j⟩
  rcases p with ⟨u,v⟩
  have href := (atOriginalTag_iff H u v q).1 hp.1
  rw [atOriginalTag_iff]
  constructor
  · rintro ⟨_,m,hm,hr⟩
    have hdec : decide (m.vertex = H.testedVertex (i,j)) = true :=
      List.find?_some (p := fun n : HistoryMark H.vertices => decide (n.vertex = H.testedVertex (i,j))) hm
    exact (of_decide_eq_true hdec).symm.trans (hp.2 _ (List.mem_of_find?_eq_some hm) hr)
  · intro h
    refine ⟨?_, by simpa only [h] using href.2⟩
    rw [← testedVertex_hasLevelV11, h, testedVertex_hasLevelV11]
    exact href.1

private theorem tag_append {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    {q : Level} {p : Fin k × Fin k} (hp : HasTag H p q) (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : currentMoveLegal (D := D) H u) :
    HasTag (u.apply A).after (Prod.map (u.apply A).keep.spin (u.apply A).keep.spin p) q := by
  rcases p with ⟨i,j⟩
  obtain ⟨extra, hM, hx⟩ := legalMoveAppendMarks hA u hu
  let B := u.apply A
  change HasTag B.after (B.keep.spin i,B.keep.spin j) q
  refine ⟨(keepOriginalTag B hM hx i j q).2 hp.1, ?_⟩
  intro m hm hr
  rw [hM.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    rw [keepTestedVertex B i j]
    exact congrArg B.keep.vertex (hp.2 n hn hr)
  · exact (hx _ hm hr).elim

private theorem fork_hasTag (q : Level) (H : HistoryTree 2) (orig : IsSingleForkOriginal q H.original)
    (named : NamedOriginalFork H 0 [.advance]) (next : H.nextMark = 1) :
    HasTag H (0,1) q := by
  obtain ⟨_,hG⟩ := orig
  obtain ⟨m,hm,hname,hr,hv⟩ := named
  have all (n : HistoryMark H.vertices) (hn : n ∈ H.marks) : n = m := by
    apply H.marksNamed _ hn _ hm
    have hlt := H.marksBelow _ hn
    omega
  have hpath : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) = [.advance] := by
    rw [hG]
    rfl
  have hid : H.testedVertex (0,1) = m.vertex := by
    unfold HistoryTree.testedVertex
    rw [hpath, hv]
  refine ⟨(atOriginalTag_iff H 0 1 q).2 ⟨?_,?_⟩, ?_⟩
  · rw [pairMeet,hG]
    rfl
  · rw [hid]
    let f := fun n : HistoryMark H.vertices => decide (n.vertex = m.vertex)
    have hex : ∃ a, H.marks.find? f = some a := by
      cases h : H.marks.find? f with
      | none =>
        have hn := List.find?_eq_none.mp h m hm
        simp [f] at hn
      | some a => exact ⟨a,rfl⟩
    obtain ⟨n,hn⟩ := hex
    have en := all n (List.mem_of_find?_eq_some hn)
    exact ⟨m,hn.trans (congrArg some en),hr⟩
  · intro n hn _
    rw [all n hn, hid]

private theorem bothOriginal_current {D : Trial} (S : SingleForkRealizedSourceV4 D)
    (q : Level) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ q) :
    S.bothOriginal q = sourcePrefactor D false *
      currentStep S.choices (currentStep S.choices (taggedReadout D)) 2 (S.appends q).base [(0,1)] := by
  let A := S.appends q
  let F (u : A.FirstChoice) (v : A.SecondChoice u) :=
    if singleForkTaggedV4 q (A.summand u v) then singleForkRawTestV4 (D := D) (A.summand u v) else 0
  change sourcePrefactor D false * A.integral F = _
  congr 1
  unfold ConnectedAppends.integral
  rw [dropStrictFuture A.base (by decide)]
  · apply oldAndCurrentIntegral_congr A.base (by decide)
    intro u hu
    let U := u.apply A.first
    change withinMoveIntegral (D := D) U.after (F u) =
      oldAndCurrentIntegral (D := D) U.after (fun v => appendReadout (taggedReadout D)
        (carryNames U.keep.spin [(0,1)] ++ [(U.first,U.second)]) (v.apply (A.second u)))
    rw [dropStrictFuture U.after (history_nonempty U.after)]
    · apply oldAndCurrentIntegral_congr _ (history_nonempty U.after)
      intro v hv
      let V := v.apply (A.second u)
      have base := (Marked.singleForkRealizedAppendsV4 q S.choices S.realized).property
      have h₀ : HasTag A.base (0,1) q := fork_hasTag q _ base.1 base.2.1 base.2.2
      have h₁ := tag_append h₀ A.firstGeometry u hu
      have h₂ := tag_append h₁ (A.secondGeometry u) v hv
      let X := A.summand u v
      let p := (X.original 0,X.original 1)
      have hp : HasTag X.history p q := h₂
      let test := X.history.testedVertex X.first = X.history.testedVertex p ∧
        X.history.testedVertex X.second = X.history.testedVertex p
      have ht : singleForkTaggedV4 q X ↔ test :=
        and_congr (tag_iff_testedVertex hp X.first) (tag_iff_testedVertex hp X.second)
      have rh : appendReadout (taggedReadout D) (carryNames U.keep.spin [(0,1)] ++ [(U.first,U.second)]) V =
          if test then scalarRead D X.history.original p X.first X.second *
            physicalRead D X.history.original X.first X.second else 0 := rfl
      change (if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0) =
        appendReadout (taggedReadout D) (carryNames U.keep.spin [(0,1)] ++ [(U.first,U.second)]) V
      rw [rh]
      by_cases h : test
      · rw [ite_eq_left h, ite_eq_left (ht.mpr h)]
        simp only [singleForkRawTestV4, physicalSourceMoment_raw, scalarSourceCumulant_eq_scheduleV5]
        rfl
      · rw [ite_eq_right h, ite_eq_right (fun hh => h (ht.mp hh))]
    · intro a ha
      filter_upwards [hatom] with w hw hr hl
      have meet := strictFuturePairMeet (A.secondGeometry u) ha hr hl
      apply ite_eq_right
      intro ht
      exact hw (meet.symm.trans ht.2.1)
  · intro a ha
    filter_upwards [hatom] with w hw hr hl
    let u : A.FirstChoice := .branch a w
    let U := u.apply A.first
    have he (v : A.SecondChoice u) : F u v = 0 := by
      let V := v.apply (A.second u)
      have meet := (keptPairMeet V U.first U.second).trans (strictFuturePairMeet A.firstGeometry ha hr hl)
      apply ite_eq_right
      intro ht
      exact hw (meet.symm.trans ht.1.1)
    change withinMoveIntegral (D := D) U.after (F u) = 0
    rw [funext he, withinMoveIntegral_zero]

end SKUpper

public theorem SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.main :
    SKUpper.RowKernelStatement → SKUpper.SingleForkRawExteriorV4Statement := by
  intro row D K tag htag hD S
  obtain ⟨clock,mass⟩ : SKUpper.VarianceClockGeometry D ∧ SKUpper.VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  have hS := SKUpper.scalar_row_admissible D clock mass
  have hVar : Measurable (SKUpper.varianceMap D) := clock.2.2.2.2.1.monotone.measurable
  have atom (q : SKUpper.Level) : ∀ᵐ w ∂SKUpper.freeRanks D.s, SKUpper.freeQuantile D w ≠ q := by
    rw [ae_iff]
    have hm := SKUpper.free_measure_atom_zero D clock mass q
    rw [SKUpper.freeMeasure, ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map] at hm
    change ((SKUpper.freeRanks D.s).map (SKUpper.freeQuantile D)) {q} = 0 at hm
    rw [Measure.map_apply (SKUpper.measurable_freeQuantile D) (measurableSet_singleton q)] at hm
    have e : {w | ¬ SKUpper.freeQuantile D w ≠ q} = SKUpper.freeQuantile D ⁻¹' {q} := by
      ext w
      simp
    rwa [e]
  let C := SKUpper.chartSource S.choices
  let P := SKUpper.taggedReadout D
  let F (q : SKUpper.physicalInterior) :=
    SKUpper.sourcePrefactor D false *
      SKUpper.currentStep C (SKUpper.currentStep C P) 2 (SKUpper.forkHistory q) [(0,1)]
  have hm : Measurable F :=
    ((SKUpper.currentStep_chart S.choices (SKUpper.currentStep_chart S.choices
      (SKUpper.taggedReadout_chart D row hS hVar))) SKUpper.forkHistory_chart [(0,1)]).const_mul _
  have he (q : SKUpper.physicalInterior) : S.bothOriginal q = F q := by
    have data := (Marked.singleForkRealizedAppendsV4 q S.choices S.realized).property
    obtain ⟨R,names⟩ := SKUpper.forkRelabel q (S.appends q).base data.1 data.2.1
    have original (k : ℕ) (H : SKUpper.HistoryTree k) (hk : 0 < k) :
        SKUpper.CanonicalAppendGeometry (S.choices k H) := (S.realized k H hk).1
    have chart (k : ℕ) (H : SKUpper.HistoryTree k) (hk : 0 < k) :
        SKUpper.CanonicalAppendGeometry (C k H) := SKUpper.chartSource_geometry S.realized H hk
    have eq := SKUpper.currentStep_invariant original chart (SKUpper.currentStep_invariant original chart
      (SKUpper.taggedReadout_invariant D clock hS)) R [(0,1)]
    have eq' : SKUpper.carryNames R.spin [(0,1)] = [(0,1)] := by
      simp [SKUpper.carryNames, names]
    rw [eq'] at eq
    rw [SKUpper.bothOriginal_current S q (atom q), eq]
  have hI : MeasurableSet SKUpper.physicalInterior :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  let g (q : SKUpper.Level) := if h : q ∈ SKUpper.physicalInterior then F ⟨q,h⟩ else 0
  have hg : Measurable g := by
    apply measurable_of_restrict_of_restrict_compl hI
    · change Measurable (fun q : SKUpper.physicalInterior => g q)
      have e : (fun q : SKUpper.physicalInterior => g q) = F :=
        funext fun q => dite_eq_left q.property
      rw [e]
      exact hm
    · change Measurable (fun q : (SKUpper.physicalInteriorᶜ : Set SKUpper.Level) => g q)
      have e (q : (SKUpper.physicalInteriorᶜ : Set SKUpper.Level)) : g q = 0 := dite_eq_right q.property
      simp_rw [e]
      exact measurable_const
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := SKUpper.freeMeasure D) hI] with q hq
  change g q = S.bothOriginal q
  exact (dite_eq_left hq).trans (he ⟨q,hq⟩).symm
