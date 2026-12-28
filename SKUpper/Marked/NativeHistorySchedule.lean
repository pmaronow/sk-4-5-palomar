module
public import SKUpper.Marked.NativeMoveSchedule
public import SKUpper.Marked.ScheduledRecords

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule
namespace HistoryFamily

variable {I : Type} [MeasurableSpace I] {k : ℕ} (F : HistoryFamily I k)

def scheduledSkeleton : Route.ScheduledSkeleton I F.ref.vertices k where
  skeleton x := (F.history x).skeleton
  parent := F.ref.skeleton.parent
  terminal := F.ref.skeleton.terminal
  parent_eq _ := rfl
  terminal_eq _ := rfl
  measured j := F.measurable_relevel (F.ref.skeleton.level j)

theorem measuredHistory : MeasuredMarkedHistoryV5 F.history := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · change @Measurable I (LabelledShapeV5 k) _ ⊤ (fun _ => labelledShapeV5 F.ref.original)
    exact measurable_const
  · intro n
    exact F.measurable_relevel (F.ref.original.level n)
  · exact measurable_const
  · intro n
    exact F.measurable_relevel (F.ref.skeleton.level (chartVertexIndexV5 F.ref n))
  · intro p
    change Measurable (fun x : I => ((F.ref.contraction.point p).1.val,
      F.relevel x (F.ref.contraction.point p).2))
    exact measurable_const.prodMk (F.measurable_relevel (F.ref.contraction.point p).2)
  · exact measurable_const
  · change Measurable (fun x : I => ((F.ref.marks.map (shiftMark (F.ranks x))).map historyMarkCodeV5).length)
    simp only [List.length_map]
    exact measurable_const
  · intro n
    change Measurable (fun x : I =>
      (((F.ref.marks.map (shiftMark (F.ranks x))).map historyMarkCodeV5)[n]?).getD default)
    simp only [List.getElem?_map]
    cases h : F.ref.marks[n]? with
    | none => exact measurable_const
    | some entry =>
      rcases entry with ⟨i, w, j⟩
      cases w with
      | none =>
        change Measurable (fun _ : I => ((i, 0, 0, j.val) : HistoryMarkCodeV5))
        exact measurable_const
      | some w =>
        change Measurable (fun x : I => ((i, 1, F.ranks x i, j.val) : HistoryMarkCodeV5))
        exact measurable_const.prodMk (measurable_const.prodMk
          ((F.measurable_ranks i).prodMk measurable_const))

def recordKernel {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Kernel I (RawSample m F.ref.original.tree) :=
  ⟨fun x => rawLaw R (F.history x).original.level F.ref.original.tree,
    scheduledRawLaw R hR _ (fun j => F.measurable_relevel (F.ref.original.level j)) _⟩

theorem recordKernel_apply {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (x : I) :
    F.recordKernel R hR x = rawLaw R (F.history x).original.level (F.history x).original.tree := rfl

end HistoryFamily
end SKUpper.Marked.NativeSchedule
