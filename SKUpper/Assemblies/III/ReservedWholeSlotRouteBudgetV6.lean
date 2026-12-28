module
public import SKUpper.Assemblies.III.PairedReservedReplayV5
public import SKUpper.Assemblies.III.ReservedWholeSlotReceiptsV6
import all SKUpper.Assemblies.III.ReservedClassSevenNative

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SKUpper.ReservedClassSeven

deriving instance DecidableEq for ReservedActualRoute

instance : Fintype ReservedActualRoute :=
  Fintype.ofList [.onStem, .fixedJoint, .fixed, .forward, .reverse, .unusedThermal, .jointThermal, .tiny]
    (by intro x; cases x <;> simp)

abbrev CenteredRowsV6 (D : Trial) (π : Measure (Level × Level)) (a : ℝ)
    (i precision : ℕ) (C V : ℝ) :=
  List (ReservedActualRow D π a false i precision C V)

def rowPieceRouteV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V) (j : RowPiece rows) :
    ReservedActualRoute :=
  ((rows.get j.1).piece j.2).route

abbrev RoutePiecesV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (route : ReservedActualRoute) :=
  {j : RowPiece rows // rowPieceRouteV6 rows j = route}

structure SelectedWholeRowsOnV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (selection : ProtectedReuseSelectionV2 D)
    (rows : CenteredRowsV6 D π a i precision C V) : Prop where
  boundToSelection : ∀ R ∈ rows, R.OnSelectionV5 selection
  phases : ∀ᵐ z ∂π, ∀ tied : Bool,
    reservedPairedReplacementPhaseV5 selection a false tied z =
      ((rows.filter (fun R => R.term.tied == tied)).map (fun R =>
        ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum

def WholeSlotChargeOnV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (j : RowPiece rows) (charge : ℝ) : Prop :=
  let R := rows.get j.1
  let P := R.piece j.2
  charge = (R.term.variation π (R.partition.piece j.2)).real univ ∨
    ∃ depth level, charge = (P.variation depth level).real univ ∨
      charge = (P.parent depth level).real univ

def WholeSlotRouteBudgetOnV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (route : ReservedActualRoute) (bound error : ℝ) : Prop :=
  ∃ L : PieceNormLedger (RoutePiecesV6 rows route) (fun j => rowPieceIntegral rows j.1)
      (C^2 * signedBand D i) bound error,
    ∀ j, WholeSlotChargeOnV6 rows j.1 (L.charge j)

def WholeSlotWeightedReadoutOnV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V) : Prop :=
  ∀ R ∈ rows, ∀ j : Fin R.count,
    (R.piece j).route = .unusedThermal ∨ (R.piece j).route = .tiny →
    ∀ᵐ z ∂Marked.creationMeasure π D.s R.r (R.partition.piece j),
      ∀ h : z ∈ R.term.occupied,
        AEMeasurable (R.term.readout ⟨z,h⟩)
          (physicalSummandLaw D (R.term.summand ⟨z,h⟩) 2 3)

def WholeSlotRoutePriceOnV6 {D : Trial} {π : Measure (Level × Level)} {a C V : ℝ}
    {i precision : ℕ} (rows : CenteredRowsV6 D π a i precision C V)
    (route : ReservedActualRoute) (bound error : ℝ) : Prop :=
  |∑ j : RoutePiecesV6 rows route, rowPieceIntegral rows j.1| ≤ bound + error

theorem wholeSlotRoutePriceV6_of_budget {D : Trial} {π : Measure (Level × Level)}
    {a C V bound error : ℝ} {i precision : ℕ} {rows : CenteredRowsV6 D π a i precision C V}
    {route : ReservedActualRoute} (mass : 0 < C^2 * signedBand D i) (hbound : 0 ≤ bound)
    (budget : WholeSlotRouteBudgetOnV6 rows route bound error) :
    WholeSlotRoutePriceOnV6 rows route bound error := by
  obtain ⟨L, _⟩ := budget
  exact L.abs_sum_le mass hbound

theorem selectedWholeRowsOnV6_of_replay {D : Trial} {i precision : ℕ}
    {X : IndexedTest} {a C V : ℝ} {selection : ProtectedReuseSelectionV2 D}
    (replay : ReservedPairedActualMeetReplayV5 D selection X i C V a)
    (hp : 0 < precision) :
    ∃ rows : CenteredRowsV6 D (orderedTest X) a i precision C V, SelectedWholeRowsOnV6 selection rows := by
  obtain ⟨rows, bound, phases, _⟩ := replay.rows false precision hp
  exact ⟨rows, bound, phases.mono (fun _ hz phase => (hz phase).2)⟩

def selectedWholeSlotIntegralV6 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) (a : ℝ) : ℝ :=
  ∫ z, reservedPairedReplacementPhaseV5 selection a false true z +
    reservedPairedReplacementPhaseV5 selection a false false z ∂π

theorem selectedWholeSlotIntegral_eq_rowsV6 {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {a C V : ℝ} {i precision : ℕ} {selection : ProtectedReuseSelectionV2 D}
    {rows : CenteredRowsV6 D π a i precision C V} (h : SelectedWholeRowsOnV6 selection rows) :
    selectedWholeSlotIntegralV6 selection π a = ∑ j : RowPiece rows, rowPieceIntegral rows j := by
  have : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  rw [rowPiece_sum]
  unfold selectedWholeSlotIntegralV6
  calc
    _ = ∫ z, (rows.map (fun R =>
        ∫ w, R.term.integrand (z,w) ∂Measure.pi (fun _ : Fin R.r => freeRanks D.s))).sum ∂π := by
      apply integral_congr_ae
      filter_upwards [h.phases] with z hz
      rw [hz true, hz false]
      apply sum_phases
    _ = _ := by
      rw [integral_list_sum]
      · congr 1
        apply List.map_congr_left
        intro R _
        rw [row_integral_fubini]
        exact R.partition.pieces_integral
          (π.prod (Measure.pi (fun _ : Fin R.r => freeRanks D.s))) R.term.integrand R.integrable
      · intro R _
        exact (row_integrable_full R).integral_prod_left

theorem selectedWholeSlotBoundV6_of_routePrice {D : Trial} {π : Measure (Level × Level)}
    [IsFiniteMeasure π] {a C V bound error : ℝ} {i precision : ℕ}
    {selection : ProtectedReuseSelectionV2 D} {rows : CenteredRowsV6 D π a i precision C V}
    (cover : SelectedWholeRowsOnV6 selection rows)
    (h : ∀ route, WholeSlotRoutePriceOnV6 rows route bound error) :
    |selectedWholeSlotIntegralV6 selection π a| ≤
      (Fintype.card ReservedActualRoute : ℝ) * (bound + error) := by
  classical
  rw [selectedWholeSlotIntegral_eq_rowsV6 cover]
  let e : (Σ r : ReservedActualRoute, RoutePiecesV6 rows r) ≃ RowPiece rows :=
    { toFun := fun t => t.2.1
      invFun := fun j => ⟨rowPieceRouteV6 rows j, j, rfl⟩
      left_inv := by rintro ⟨r, j, hr⟩; subst r; rfl
      right_inv := fun _ => rfl }
  rw [← (Fintype.sum_equiv e (fun j => rowPieceIntegral rows j.2.1)
    (rowPieceIntegral rows) (fun _ => rfl)), Fintype.sum_sigma]
  calc
    _ ≤ ∑ r : ReservedActualRoute,
      |∑ j : RoutePiecesV6 rows r, rowPieceIntegral rows j.1| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ReservedActualRoute, (bound + error) :=
      Finset.sum_le_sum (fun r _ => h r)
    _ = _ := by simp [nsmul_eq_mul, mul_add]

theorem legacyWholeSlotBoundV6_of_replayed_routePrice {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {X : IndexedTest} {a C G V bound error : ℝ} {i precision : ℕ}
    {selection : ProtectedReuseSelectionV2 D}
    {rows : CenteredRowsV6 D (orderedTest X) a i precision C V}
    (domain : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G)
    (replay : ReservedPairedActualMeetReplayV5 D selection X i C V a)
    (cover : SelectedWholeRowsOnV6 selection rows)
    (h : ∀ route, WholeSlotRoutePriceOnV6 rows route bound error) :
    |reservedReplacementIntegral D (orderedTest X) a false| ≤
      (Fintype.card ReservedActualRoute : ℝ) * (bound + error) := by
  let π := orderedTest X
  have : IsFiniteMeasure π := domain.2.2.2.2.2.2.1 6 (by decide) |>.1
  have he : reservedReplacementIntegral D π a false = selectedWholeSlotIntegralV6 selection π a := by
    rw [replacement_eq_phase_integral D π a false (ordered_of_domain domain)]
    apply integral_congr_ae
    filter_upwards [replay.replacementPhases false] with z hz
    rw [hz true, hz false]
  rw [he]
  exact selectedWholeSlotBoundV6_of_routePrice cover h

end SKUpper.ReservedClassSeven
