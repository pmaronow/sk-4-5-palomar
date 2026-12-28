module
public import SKUpper.Marked.ScheduledMoveRows
public import SKUpper.Assemblies.III.PairedExteriorChartsV5
public import SKUpper.Assemblies.VI.ReservedRankedCoefficientV7

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper.Route

def ofReservedSchedule {I : Type} [MeasurableSpace I] {v k : ℕ}
    (T : ReservedReducedScheduleV7 I v k) : ScheduledSkeleton I v k where
  skeleton := T.skeleton
  parent := T.parent
  terminal := T.terminal
  parent_eq := T.parent_eq
  terminal_eq := T.terminal_eq
  measured := T.measured

def ScheduledAppends.ofConnected {D : Trial} {I : Type} {k : ℕ}
    (A : I → ConnectedAppends D k) : ScheduledAppends D I k where
  base x := (A x).base
  first x := (A x).first
  firstGeometry x := (A x).firstGeometry
  second x := (A x).second
  secondGeometry x := (A x).secondGeometry

theorem nativeValue_eq_connected {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (A : I → ConnectedAppends D k) (f : ScheduledMoveRows.Readout (.ofConnected A)) (x : I) :
    ScheduledMoveRows.nativeValue (.ofConnected A) f x = (A x).integral (f x) := rfl

def ScheduledMoveRows.Supports.exteriorChart {D : Trial} {k : ℕ}
    {A : Level × Level → ConnectedAppends D k} {R : ScheduledMoveRows D (.ofConnected A)}
    {f : ScheduledMoveRows.Readout (.ofConnected A)} (h : R.Supports f) :
    PairedAppendExteriorChartV5 D (fun x => (A x).integral (f x)) where
  cellCount := R.rowCount
  firstSlots i := (R.cell i).firstUsage
  secondSlots i := (R.cell i).secondUsage
  density := R.density f
  measurableDensity := h.measurableDensity
  expand := h.expands

theorem ScheduledMoveRows.Supports.integral_connected {D : Trial} {I : Type}
    [MeasurableSpace I] {k : ℕ} {A : I → ConnectedAppends D k}
    {R : ScheduledMoveRows D (.ofConnected A)}
    {f : ScheduledMoveRows.Readout (.ofConnected A)} (h : R.Supports f)
    (π : Measure I) [IsFiniteMeasure π] :
    (∫ x, (A x).integral (f x) ∂π) =
      ∑ i, ∫ z, R.density f i z
        ∂((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod
          (rankPairLaw D (R.cell i).secondUsage)) :=
  h.integral_native π

theorem ScheduledMoveRows.Supports.weighted_integral_connected {D : Trial} {I : Type}
    [MeasurableSpace I] {k : ℕ} {A : I → ConnectedAppends D k}
    {R : ScheduledMoveRows D (.ofConnected A)}
    {f : ScheduledMoveRows.Readout (.ofConnected A)} (h : R.Supports f)
    (π : Measure I) [IsFiniteMeasure π] {g : I → ℝ} (hg : Measurable g)
    (B : ℝ) (bound : ∀ x, |g x| ≤ B) :
    (∫ x, g x * (A x).integral (f x) ∂π) =
      ∑ i, ∫ z, g z.1.1 * R.density f i z
        ∂((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod
          (rankPairLaw D (R.cell i).secondUsage)) := by
  have jint (i : Fin R.rowCount) : Integrable
      (fun z => g z.1.1 * R.density f i z)
      ((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod
        (rankPairLaw D (R.cell i).secondUsage)) := by
    obtain ⟨M,hM⟩ := h.bounded i
    apply Integrable.of_bound
      (((hg.comp (measurable_fst.comp measurable_fst)).mul (h.measurableDensity i)).aestronglyMeasurable)
      (B * M)
    apply Filter.Eventually.of_forall
    intro z
    change ‖g z.1.1 * R.density f i z‖ ≤ B * M
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul (bound z.1.1) (hM z) (abs_nonneg _) ((abs_nonneg _).trans (bound z.1.1))
  have point (x : I) : g x * (A x).integral (f x) =
      ∑ i, ∫ w, ∫ v, g x * R.density f i ((x,w),v) ∂rankPairLaw D (R.cell i).secondUsage
        ∂rankPairLaw D (R.cell i).firstUsage := by
    rw [← nativeValue_eq_connected A f, h.expands]
    simp only [ScheduledMoveRows.evaluate, Finset.mul_sum, integral_const_mul]
  simp_rw [point]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_prod _ (jint i), integral_prod _ (jint i).integral_prod_left]
  · intro i _
    exact (jint i).integral_prod_left.integral_prod_left

end SKUpper.Route
