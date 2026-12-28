module
public import SKUpper.Marked.CanonicalScheduledCells
public import SKUpper.Route.FusionUnitRankExpansion
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route
open Marked.NativeSchedule
set_option backward.isDefEq.respectTransparency false

variable {I Y : Type} [MeasurableSpace I] [MeasurableSpace Y] {k : ℕ} {D : Trial}
    (F : HistoryFamily I k) {f : Y → I} (hf : Measurable f)

private theorem outside_measurable {p q t : Y → Level}
    (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) :
    MeasurableSet {y | t y ∉ Icc (q y) (p y)} :=
  ((measurableSet_le (measurable_subtype_coe.comp hq) (measurable_subtype_coe.comp ht)).inter
    (measurableSet_le (measurable_subtype_coe.comp ht) (measurable_subtype_coe.comp hp))).compl

theorem AddressSlot.measurableSet_offStripChoice (a : AddressSlot F.ref.vertices)
    {p q : Y → Level} (hp : Measurable p) (hq : Measurable q) {w : Y → ℝ} (hw : Measurable w) :
    MeasurableSet {y | OffStripChoice (p := p y) (q := q y) (H := F.history (f y)) D (a.sample (w y))} := by
  cases a with
  | structural i => exact MeasurableSet.univ
  | free i => exact outside_measurable hp hq ((QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw)

include hf in
theorem MoveSlot.measurableSet_offStripMove (s : MoveSlot F.ref.vertices k) {p q : Y → Level}
    (hp : Measurable p) (hq : Measurable q) {w : Y → ℝ × ℝ} (hw : Measurable w) :
    MeasurableSet {y | OffStripMove (p := p y) (q := q y) D (F.history (f y)) (s.sample (w y))} := by
  cases s with
  | oldPair => exact MeasurableSet.univ
  | oldFresh _ a | same a =>
    exact (a.measurableSet_legal D F hf hw.fst).inter (a.measurableSet_offStripChoice F hp hq hw.fst)
  | separate a b =>
    exact (a.measurableSet_legal D F hf hw.fst).inter ((b.measurableSet_legal D F hf hw.snd).inter
      ((a.measurableSet_offStripChoice F hp hq hw.fst).inter (b.measurableSet_offStripChoice F hp hq hw.snd)))
  | branch a =>
    have hqf := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hw.snd
    have hlt := measurableSet_lt (measurable_subtype_coe.comp (a.measurable_point D F hf hw.fst))
      (measurable_subtype_coe.comp hqf)
    exact (a.measurableSet_legal D F hf hw.fst).inter ((a.measurableSet_offStripChoice F hp hq hw.fst).inter
      ((hw.snd measurableSet_Ioo).inter (hlt.inter (outside_measurable hp hq hqf))))

include hf in
theorem AddressSlot.measurable_unitWeight (a : AddressSlot F.ref.vertices)
    {w : Y → ℝ} (hw : Measurable w) :
    Measurable (fun y => fusionUnitAddressWeight D (F.history (f y)).skeleton (a.sample (w y))) := by
  cases a with
  | structural i =>
    have eq (y : Y) : fusionUnitAddressWeight D (F.history (f y)).skeleton ((AddressSlot.structural i).sample (w y)) =
        (if 2 ≤ outgoingCount F.ref.skeleton i then (1:ℝ) else 0) := by
      unfold fusionUnitAddressWeight
      congr 1
    simp_rw [eq]
    exact measurable_const
  | free i =>
    exact measurable_const.ite (AddressSlot.measurableSet_legal D F (.free i) hf hw) measurable_const

include hf in
theorem MoveSlot.measurable_unitCoefficient (s : MoveSlot F.ref.vertices k)
    {w : Y → ℝ × ℝ} (hw : Measurable w) :
    Measurable (fun y => fusionUnitCoefficient D (F.history (f y)).skeleton (s.sample (w y))) := by
  cases s with
  | oldPair => exact measurable_const
  | oldFresh _ a | same a => exact a.measurable_unitWeight F hf hw.fst
  | separate a b => exact (a.measurable_unitWeight F hf hw.fst).mul (b.measurable_unitWeight F hf hw.snd)
  | branch a =>
    have hqf := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hw.snd
    have hlt := measurableSet_lt (measurable_subtype_coe.comp (a.measurable_point D F hf hw.fst))
      (measurable_subtype_coe.comp hqf)
    exact (a.measurable_unitWeight F hf hw.fst).mul
      (measurable_const.ite ((hw.snd measurableSet_Ioo).inter hlt) measurable_const)

end SKUpper.Route
