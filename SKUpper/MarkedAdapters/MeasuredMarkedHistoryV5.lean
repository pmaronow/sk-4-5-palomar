module
public import SKUpper.MarkedAdapters.ChosenSourceChartsIntakeV4
import all SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6.Main
import all SKUpper.Marked.GenealogyHistoryAppend
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked
open private HistoryChart append_chart promote_chart keep_index_val from SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6.Main

abbrev HistoryMarkCodeV5 := ℕ × ℕ × ℝ × ℕ

def historyMarkCodeV5 {v : ℕ} (M : HistoryMark v) : HistoryMarkCodeV5 :=
  (M.name, if M.rank.isSome then 1 else 0, M.rank.getD 0, M.vertex.val)

theorem historyMarkCode_injectiveV5 {v : ℕ} : Function.Injective (@historyMarkCodeV5 v) := by
  rintro ⟨i,r,u⟩ ⟨j,s,w⟩ h
  cases r <;> cases s <;> simp_all [historyMarkCodeV5,Fin.ext_iff]

structure MeasuredListV5 {I α : Type} [MeasurableSpace I] [MeasurableSpace α] [Inhabited α]
    (L : I → List α) : Prop where
  length : Measurable (fun x => (L x).length)
  entry : ∀ n : ℕ, Measurable (fun x => ((L x)[n]?).getD default)

theorem MeasuredListV5.comp {I J α : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace α]
    [Inhabited α] {L : J → List α} (h : MeasuredListV5 L) {f : I → J} (hf : Measurable f) :
    MeasuredListV5 (L ∘ f) := ⟨h.length.comp hf, fun n => (h.entry n).comp hf⟩

open private measurable_at from SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6.Main

theorem MeasuredListV5.append {I α : Type} [MeasurableSpace I] [MeasurableSpace α] [Inhabited α]
    {A B : I → List α} (ha : MeasuredListV5 A) (hb : MeasuredListV5 B) :
    MeasuredListV5 (fun x => A x ++ B x) := by
  refine ⟨?_,fun n => ?_⟩
  · simp only [List.length_append]
    exact ha.length.add hb.length
  · have hn : Measurable (fun x => n - (A x).length) :=
      (measurable_of_countable (fun u : ℕ => n-u)).comp ha.length
    have e (x) : ((A x ++ B x)[n]?).getD default =
        if n < (A x).length then ((A x)[n]?).getD default else ((B x)[n-(A x).length]?).getD default := by
      by_cases h : n < (A x).length
      · simp [h,List.getElem?_append_left h]
      · simp [h,List.getElem?_append_right (Nat.le_of_not_gt h)]
    simp_rw [e]
    exact Measurable.ite (measurableSet_lt measurable_const ha.length) (ha.entry n) (measurable_at hn hb.entry)

def markedListV5 {k : ℕ} (H : HistoryTree k) : List HistoryMarkCodeV5 := H.marks.map historyMarkCodeV5

abbrev LabelledShapeV5 (k : ℕ) := Σ d, Σ T : FiniteTerminalGenealogy d, Fin k ≃ SpinAddress T

def labelledShapeV5 {k : ℕ} (G : OriginalTree k) : LabelledShapeV5 k := ⟨G.depth,G.tree,G.labels⟩

def chartVertexIndexV5 {k : ℕ} (H : HistoryTree k) (n : ℕ) : Fin (H.vertices+1) :=
  ⟨min n H.vertices,Nat.lt_succ_of_le (min_le_right _ _)⟩

structure PhysicalHistoryReadoutsV5 {I : Type} [MeasurableSpace I] {k : ℕ} (H : I → HistoryTree k) : Prop where
  shape : @Measurable I (LabelledShapeV5 k) _ ⊤ (fun x => labelledShapeV5 (H x).original)
  schedule : ∀ n, Measurable (fun x => (H x).original.level n)
  size : Measurable (fun x => (H x).vertices)
  vertex : ∀ n, Measurable (fun x => (H x).skeleton.level (chartVertexIndexV5 (H x) n))
  point : ∀ p : List FieldStep, Measurable (fun x => (((H x).contraction.point p).1.val, ((H x).contraction.point p).2))

private theorem physical_iff {I : Type} [MeasurableSpace I] {k : ℕ} {H : I → HistoryTree k} :
    PhysicalHistoryReadoutsV5 H ↔ HistoryChart H :=
  ⟨fun h => ⟨h.shape,h.schedule,h.size,h.vertex,h.point⟩,fun h => ⟨h.native,h.schedule,h.size,h.vertex,h.point⟩⟩

structure MeasuredMarkedHistoryV5 {I : Type} [MeasurableSpace I] {k : ℕ} (H : I → HistoryTree k) : Prop where
  physical : PhysicalHistoryReadoutsV5 H
  next : Measurable (fun x => (H x).nextMark)
  marks : MeasuredListV5 (markedListV5 ∘ H)

theorem MeasuredMarkedHistoryV5.const {I : Type} [MeasurableSpace I] {k : ℕ} (H : HistoryTree k) :
    MeasuredMarkedHistoryV5 (fun _ : I => H) :=
  ⟨physical_iff.mpr (HistoryChart.const H),measurable_const,(by
    change Measurable (fun _ : I => (markedListV5 H).length)
    exact measurable_const),fun n => by
    change Measurable (fun _ : I => ((markedListV5 H)[n]?).getD default)
    exact measurable_const⟩

theorem MeasuredMarkedHistoryV5.comp {I J : Type} [MeasurableSpace I] [MeasurableSpace J] {k : ℕ}
    {H : J → HistoryTree k} (h : MeasuredMarkedHistoryV5 H) {f : I → J} (hf : Measurable f) :
    MeasuredMarkedHistoryV5 (H ∘ f) := ⟨physical_iff.mpr ((physical_iff.mp h.physical).comp hf),h.next.comp hf,h.marks.comp hf⟩

private theorem structural_markList {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) :
    markedListV5 (StructuralGraft.history H a) = markedListV5 H := by
  change (H.marks.map _).map historyMarkCodeV5 = H.marks.map historyMarkCodeV5
  rw [List.map_map]
  apply List.map_congr_left
  intro m _
  exact congrArg (fun j : ℕ => (m.name,if m.rank.isSome then 1 else 0,m.rank.getD 0,j))
    (keep_index_val H a m.vertex)

theorem MeasuredMarkedHistoryV5.structural {I : Type} [MeasurableSpace I] {k : ℕ}
    {H : I → HistoryTree k} (h : MeasuredMarkedHistoryV5 H) {a : (x : I) → Fin ((H x).vertices+1)}
    (ha : Measurable (fun x => (a x).val)) :
    MeasuredMarkedHistoryV5 (fun x => StructuralGraft.history (H x) (a x)) := by
  refine ⟨physical_iff.mpr (append_chart (physical_iff.mp h.physical) ha),h.next.add measurable_const,?_⟩
  change MeasuredListV5 (fun x => markedListV5 (StructuralGraft.history (H x) (a x)))
  simp_rw [structural_markList]
  exact h.marks

end SKUpper.Marked
