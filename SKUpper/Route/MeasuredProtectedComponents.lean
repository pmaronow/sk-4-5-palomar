module
public import SKUpper.Route.ThermalPhaseSchedule
public import SKUpper.Assemblies.III.PairedRecoveryExteriorChartsV5
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Assemblies.III.PairedOriginalThermalV6
import SKUpper.Assemblies.VI.ReservedClassReadoutV5
import SKUpper.Assemblies.VI.ReservedSourceBoundsV4

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route

open ThermalPhaseSchedule (Exterior phaseFamily phaseAppends selection readout readoutBound)
open Marked.NativeSchedule (AllGeometry scheduledRows)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private SKUpper.Route.ThermalPhaseSchedule.section_five_pos from SKUpper.Route.ThermalPhaseSchedule
open private SKUpper.pairedSigned_eq_sub from SKUpper.Assemblies.III.PairedOriginalThermalV6

private theorem sourceGeometry (D : Trial) {k : ℕ} (H : HistoryTree k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A :=
  SourceConstruction.sourceGeometryNative D H
    (Nat.zero_lt_of_lt (H.original.labels.symm (SKUpper.firstLeaf H.original.tree)).isLt)

private def nativeChoices (D : Trial) : SourceChoices D :=
  fun _ H => (sourceGeometry D H).choose

private theorem nativeGeometry (D : Trial) : AllGeometry (nativeChoices D) :=
  fun _ H => (sourceGeometry D H).choose_spec

namespace ScheduledMoveRows

abbrev RankBlock := ℝ × ℝ
abbrev ExteriorRanks := ((Level × Level) × RankBlock) × RankBlock

def extendDensity (f : (Exterior × RankBlock) × RankBlock → ℝ)
    (z : ExteriorRanks) : ℝ :=
  if hz : z.1.1 ∈ reservedClassExteriorV5 then f ((⟨z.1.1,hz⟩,z.1.2),z.2) else 0

theorem extendDensity_measurable
    {f : (Exterior × RankBlock) × RankBlock → ℝ} (hf : Measurable f) :
    Measurable (extendDensity f) := by
  let U : Set ExteriorRanks := {z | z.1.1 ∈ reservedClassExteriorV5}
  have hU : MeasurableSet U :=
    measurableSet_reservedClassExteriorV5.preimage (measurable_fst.comp measurable_fst)
  have hEx : Measurable (fun z : U => (⟨z.val.1.1,z.property⟩ : Exterior)) :=
    ((measurable_fst.comp measurable_fst).comp measurable_subtype_coe).subtype_mk
  have hRank1 : Measurable (fun z : U => z.val.1.2) :=
    (measurable_snd.comp measurable_fst).comp measurable_subtype_coe
  have hRank2 : Measurable (fun z : U => z.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  exact (hf.comp ((hEx.prodMk hRank1).prodMk hRank2)).dite measurable_const hU

theorem extendDensity_abs_le
    {f : (Exterior × RankBlock) × RankBlock → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ z, |f z| ≤ M) (z : ExteriorRanks) : |extendDensity f z| ≤ M := by
  unfold extendDensity
  split
  · exact hf _
  · simpa only [abs_zero] using hM

end ScheduledMoveRows

open ScheduledMoveRows (ExteriorRanks extendDensity extendDensity_measurable extendDensity_abs_le)

def scheduledMoveRowsExteriorChart {D : Trial} {k : ℕ}
    {F : ScheduledAppends D Exterior k} (R : ScheduledMoveRows D F)
    (f : ScheduledMoveRows.Readout F) (value : Level × Level → ℝ)
    (hm : ∀ i, Measurable (R.density f i))
    (hin : ∀ z : Exterior, value z.val = R.evaluate f z)
    (hout : ∀ x ∉ reservedClassExteriorV5, value x = 0) :
    PairedAppendExteriorChartV5 D value := by
  refine ⟨R.rowCount, fun i => (R.cell i).firstUsage, fun i => (R.cell i).secondUsage,
    fun i => extendDensity (R.density f i), fun i => extendDensity_measurable (hm i), ?_⟩
  intro x
  by_cases hx : x ∈ reservedClassExteriorV5
  · rw [hin ⟨x,hx⟩]
    simp only [ScheduledMoveRows.evaluate, extendDensity, dite_eq_left hx]
    rfl
  · simp [hout x hx, extendDensity, hx]

theorem scheduledMoveRowsExteriorChart_abs_le {D : Trial} {k : ℕ}
    {F : ScheduledAppends D Exterior k} (R : ScheduledMoveRows D F)
    (f : ScheduledMoveRows.Readout F) (value : Level × Level → ℝ)
    (hm : ∀ i, Measurable (R.density f i))
    (hin : ∀ z : Exterior, value z.val = R.evaluate f z)
    (hout : ∀ x ∉ reservedClassExteriorV5, value x = 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i z, |R.density f i z| ≤ M)
    (i : Fin (scheduledMoveRowsExteriorChart R f value hm hin hout).cellCount) (z : ExteriorRanks) :
    |(scheduledMoveRowsExteriorChart R f value hm hin hout).density i z| ≤ M :=
  extendDensity_abs_le hM (hb i) z

theorem protectedComponent_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (A : ProtectedReuseSelectionV2 D)
    (strict : Bool) (c : Fin 13) (x : Level × Level) :
    |pairedComponentClassValueV2 A strict c x| ≤ 73 * 157 * readoutBound D := by
  let choices := nativeChoices D
  let g := nativeGeometry D
  rw [protectedComponent_eq_of_selection domain A (selection choices g) strict c]
  have hM : 0 ≤ readoutBound D := by unfold readoutBound; positivity
  by_cases hx : x ∈ reservedClassExteriorV5
  · let z : Exterior := ⟨x,hx⟩
    let F := phaseAppends choices g strict
    let C := ThermalPhaseSchedule.connected F z
    let f := readout F strict c z
    rw [ThermalPhaseSchedule.selected_eq_native choices g strict c z]
    change |C.integral f| ≤ _
    have sc := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
      Marked.trialVarianceTransportV4 domain
    exact reservedConnectedIntegral_abs_leV4 C false f hM
      (fun u _ v _ => ThermalPhaseSchedule.readout_abs_le (F := F) sc strict c z u v)
  · have h : ¬ (0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1) := hx
    simpa [pairedComponentClassValueV2, protectedReuseOnV2, h] using
      (show 0 ≤ 73 * 157 * readoutBound D by positivity)

theorem protectedComponentCharts_of_nativeExpansion {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (expand : ThermalPhaseSchedule.NativeExpansion)
    (domain : SectionFive D K tag) (A : ProtectedReuseSelectionV2 D) (strict : Bool) (c : Fin 13) :
    ∃ chart : PairedAppendExteriorChartV5 D (pairedComponentClassValueV2 A strict c),
      ∀ cell z, |chart.density cell z| ≤ 576 * readoutBound D := by
  let choices := nativeChoices D
  let g := nativeGeometry D
  rw [protectedComponent_eq_of_selection domain A (selection choices g) strict c]
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
    Marked.trialVarianceTransportV4 domain
  have hρ := ThermalPhaseSchedule.section_five_pos domain
  let F := phaseAppends choices g strict
  let R := scheduledRows choices g (phaseFamily strict)
  let f := readout F strict c
  let value := pairedComponentClassValueV2 (selection choices g) strict c
  have hm : ∀ i, Measurable (R.density f i) :=
    ThermalPhaseSchedule.scheduledDensity_measurable g (phaseFamily strict) hρ scalar.admissible
      scalar.monotone.measurable strict c
  have hb := ThermalPhaseSchedule.density_abs_le R scalar strict c
  have hin (z : Exterior) : value z.val = R.evaluate f z :=
    (ThermalPhaseSchedule.selected_eq_native choices g strict c z).trans
      (expand D choices g (phaseFamily strict) f hm (fun i => ⟨_, hb i⟩) z)
  have hout (x : Level × Level) (hx : x ∉ reservedClassExteriorV5) : value x = 0 := by
    have h : ¬ (0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1) := hx
    simp [value, pairedComponentClassValueV2, protectedReuseOnV2, h]
  exact ⟨scheduledMoveRowsExteriorChart R f value hm hin hout,
    scheduledMoveRowsExteriorChart_abs_le R f value hm hin hout
      (by unfold readoutBound; positivity) hb⟩

theorem protectedComponents_measurable_bounded_of_nativeExpansion
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (expand : ThermalPhaseSchedule.NativeExpansion) (domain : SectionFive D K tag)
    (A : ProtectedReuseSelectionV2 D) (strict : Bool) (c : Fin 13) :
    Measurable (pairedComponentClassValueV2 A strict c) ∧
      ∀ x, |pairedComponentClassValueV2 A strict c x| ≤ 73 * 157 * readoutBound D := by
  obtain ⟨chart, _⟩ := protectedComponentCharts_of_nativeExpansion expand domain A strict c
  exact ⟨chart.measurable, protectedComponent_abs_le domain A strict c⟩

private def subChart {D : Trial} {a b : Level × Level → ℝ}
    (A : PairedAppendExteriorChartV5 D a) (B : PairedAppendExteriorChartV5 D b) :
    PairedAppendExteriorChartV5 D (fun x => a x - b x) where
  cellCount := A.cellCount + B.cellCount
  firstSlots := Fin.addCases A.firstSlots B.firstSlots
  secondSlots := Fin.addCases A.secondSlots B.secondSlots
  density := Fin.addCases A.density (fun i x => -B.density i x)
  measurableDensity := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using A.measurableDensity i
    | right i => simpa only [Fin.addCases_right, Function.comp_def] using (measurable_neg.comp (B.measurableDensity i))
  expand := by
    intro x
    rw [Fin.sum_univ_add, A.expand x, B.expand x]
    simp only [Fin.addCases_left, Fin.addCases_right, integral_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg]

private theorem subChart_abs_le {D : Trial} {a b : Level × Level → ℝ}
    (A : PairedAppendExteriorChartV5 D a) (B : PairedAppendExteriorChartV5 D b) {M : ℝ}
    (hA : ∀ i z, |A.density i z| ≤ M) (hB : ∀ i z, |B.density i z| ≤ M) :
    ∀ i z, |(subChart A B).density i z| ≤ M := by
  intro i z
  induction i using Fin.addCases with
  | left i => simpa only [subChart, Fin.addCases_left] using hA i z
  | right i => simpa only [subChart, Fin.addCases_right, abs_neg] using hB i z

theorem reservedExteriorCharts_of_nativeExpansion {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (expand : ThermalPhaseSchedule.NativeExpansion)
    (domain : SectionFive D K tag) (A : ProtectedReuseSelectionV2 D) :
    ∀ c : Fin 13, c = 3 ∨ c = 6 →
      ∃ chart : PairedAppendExteriorChartV5 D (pairedSignedClassV2 A c),
        ∀ cell, ∃ B : ℝ, ∀ r, |chart.density cell r| ≤ B := by
  intro c hc
  have h11 : c ≠ 11 := by rcases hc with rfl | rfl <;> decide
  have h12 : c ≠ 12 := by rcases hc with rfl | rfl <;> decide
  rw [funext (pairedSigned_eq_sub A c h11 h12)]
  obtain ⟨tied, htied⟩ := protectedComponentCharts_of_nativeExpansion expand domain A false c
  obtain ⟨strict, hstrict⟩ := protectedComponentCharts_of_nativeExpansion expand domain A true c
  exact ⟨subChart tied strict, fun cell =>
    ⟨576 * readoutBound D, subChart_abs_le tied strict htied hstrict cell⟩⟩

end SKUpper.Route
