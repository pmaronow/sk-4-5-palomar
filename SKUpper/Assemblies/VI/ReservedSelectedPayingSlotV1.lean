module
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace SKUpper.Route

abbrev SelectedPayingBase {c : ℕ} (slot : Fin c) :=
  (Level × Level) × ({j : Fin c // j ≠ slot} → ℝ)

private instance uniquePayingSlot {c : ℕ} (slot : Fin c) :
    Unique {j : Fin c // ¬j ≠ slot} where
  default := ⟨slot, by simp⟩
  uniq j := Subtype.ext (not_not.mp j.property)

private def splitPayingSlot {c : ℕ} (slot : Fin c) :
    (Fin c → ℝ) ≃ᵐ ({j : Fin c // j ≠ slot} → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin c => ℝ) (· ≠ slot)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piUnique (fun _ : {j : Fin c // ¬j ≠ slot} => ℝ)))

def selectedPayingJoin {c : ℕ} (slot : Fin c) :
    SelectedPayingBase slot × ℝ ≃ᵐ Marked.CreationLabels (Level × Level) c :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (splitPayingSlot slot).symm)

@[simp] theorem selectedPayingJoin_exterior {c : ℕ} (slot : Fin c)
    (iw : SelectedPayingBase slot × ℝ) : (selectedPayingJoin slot iw).1 = iw.1.1 := by
  unfold selectedPayingJoin
  rfl

@[simp] theorem selectedPayingJoin_rank {c : ℕ} (slot : Fin c)
    (iw : SelectedPayingBase slot × ℝ) : (selectedPayingJoin slot iw).2 slot = iw.2 := by
  change ((splitPayingSlot slot).symm (iw.1.2, iw.2)) slot = iw.2
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin c => ℝ) (· ≠ slot)).symm
    (iw.1.2, (MeasurableEquiv.piUnique (fun _ : {j : Fin c // ¬j ≠ slot} => ℝ)).symm iw.2)
      slot = iw.2
  simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piUnique_symm_apply]

theorem selectedPayingJoin_other {c : ℕ} (slot : Fin c)
    (iw : SelectedPayingBase slot × ℝ) (j : {j : Fin c // j ≠ slot}) :
    (selectedPayingJoin slot iw).2 j.val = iw.1.2 j := by
  change ((splitPayingSlot slot).symm (iw.1.2, iw.2)) j.val = iw.1.2 j
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin c => ℝ) (· ≠ slot)).symm
    (iw.1.2, (MeasurableEquiv.piUnique (fun _ : {j : Fin c // ¬j ≠ slot} => ℝ)).symm iw.2)
      j.val = iw.1.2 j
  simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, j.property]

theorem selectedPayingJoin_measurePreserving {c : ℕ} (slot : Fin c)
    (π : Measure (Level × Level)) [IsFiniteMeasure π] (s : ℝ) :
    MeasurePreserving (selectedPayingJoin slot)
      ((π.prod (Measure.pi (fun _ : {j : Fin c // j ≠ slot} => freeRanks s))).prod (freeRanks s))
      (π.prod (Measure.pi (fun _ : Fin c => freeRanks s))) := by
  let ν := freeRanks s
  let _ : IsFiniteMeasure ν := by unfold ν freeRanks; infer_instance
  have hSplit : MeasurePreserving (splitPayingSlot slot)
      (Measure.pi (fun _ : Fin c => ν))
      ((Measure.pi (fun _ : {j : Fin c // j ≠ slot} => ν)).prod ν) := by
    exact ((MeasurePreserving.id _).prod (measurePreserving_piUnique
      (fun _ : {j : Fin c // ¬j ≠ slot} => ν))).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin c => ν) (· ≠ slot))
  exact ((MeasurePreserving.id π).prod (hSplit.symm _)).comp
    (measurePreserving_prodAssoc π (Measure.pi (fun _ : {j : Fin c // j ≠ slot} => ν)) ν)

def selectedPayingOrderPiece {c : ℕ} (slot : Fin c) (s : ℝ)
    (occupied : Set (Marked.CreationLabels (Level × Level) c)) : Set (SelectedPayingBase slot × ℝ) :=
  (selectedPayingJoin slot) ⁻¹' occupied ∩ Prod.snd ⁻¹' Ioo 0 (1 - s)

theorem selectedPayingOrderPiece_measurable {c : ℕ} (slot : Fin c) (s : ℝ)
    {occupied : Set (Marked.CreationLabels (Level × Level) c)} (hOccupied : MeasurableSet occupied) :
    MeasurableSet (selectedPayingOrderPiece slot s occupied) :=
  (hOccupied.preimage (selectedPayingJoin slot).measurable).inter (measurableSet_Ioo.preimage measurable_snd)

theorem selectedPayingOrderPiece_map {c : ℕ} (slot : Fin c)
    (π : Measure (Level × Level)) [IsFiniteMeasure π] (s : ℝ)
    {occupied : Set (Marked.CreationLabels (Level × Level) c)} (hOccupied : MeasurableSet occupied) :
    (((π.prod (Measure.pi (fun _ : {j : Fin c // j ≠ slot} => freeRanks s))).prod (freeRanks s)).restrict
      (selectedPayingOrderPiece slot s occupied)).map (selectedPayingJoin slot) =
      Marked.creationMeasure π s c occupied := by
  let ν := freeRanks s
  let _ : IsFiniteMeasure ν := by unfold ν freeRanks; infer_instance
  let μ := (π.prod (Measure.pi (fun _ : {j : Fin c // j ≠ slot} => ν))).prod ν
  have hRange : ∀ᵐ iw ∂μ, iw.2 ∈ Ioo 0 (1 - s) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo :
      ∀ᵐ w ∂ν, w ∈ Ioo 0 (1 - s))
  have hRestrict : μ.restrict (selectedPayingOrderPiece slot s occupied) =
      μ.restrict ((selectedPayingJoin slot) ⁻¹' occupied) := by
    apply Measure.restrict_congr_set
    filter_upwards [hRange] with iw hiw
    simp [selectedPayingOrderPiece, hiw]
  rw [hRestrict]
  exact ((selectedPayingJoin_measurePreserving slot π s).restrict_preimage hOccupied).map_eq

theorem selectedRawSourceChartBound_of_payingSlot
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π] {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} {key : ReservedSourceKeyV2}
    {P : ReservedPairedNativePieceV3 D π a rawError paired key}
    {B Ω : Type} [MeasurableSpace B] [MeasurableSpace Ω]
    (S : ReservedPairedRawSourceV3 P B)
    (A : TwoAppendChart D (SelectedPayingBase P.native.slot) 4)
    (Q : ProbabilityMeasure Ω) (X : ChartObservation A Q (physicalRow D) P.arity 3)
    (Z : Marked.RawChartObservation S.native A Q (selectedPayingJoin P.native.slot))
    (readout : SelectedPayingBase P.native.slot × ℝ → Ω → B × ℝ × ℝ)
    (hBase : A.base = π.prod (Measure.pi (fun _ : {j // j ≠ P.native.slot} => freeRanks D.s)))
    (hOrder : A.orderPiece = selectedPayingOrderPiece P.native.slot D.s P.native.occupied)
    (hOriginal : A.original = Prod.fst)
    (hRankMeasurable : Measurable P.native.paying.rank)
    (hMoves : ∀ iw ∈ A.orderPiece, Marked.chartMoves A iw = P.native.source (selectedPayingJoin P.native.slot iw))
    (hOutside : ∀ iw ∈ A.orderPiece, A.outside iw.1 iw.2 = P.native.outside (selectedPayingJoin P.native.slot iw))
    (hPath : X.path = P.native.path)
    (hDraw : ∀ iw ∈ A.orderPiece, ∀ j,
      (X.draw iw.1 iw.2 j).val = (P.native.draw (selectedPayingJoin P.native.slot iw) j).val)
    (hMark : ∀ iw ∈ A.orderPiece, X.mark iw.1 iw.2 = P.native.mark (selectedPayingJoin P.native.slot iw))
    (hSample : ∀ iw ∈ A.orderPiece, ∀ x,
      X.sample iw x = P.native.finiteRead (selectedPayingJoin P.native.slot iw) (Z.sample iw x))
    (hRead : ∀ iw ∈ A.orderPiece, ∀ x,
      readout iw x = (S.observe (selectedPayingJoin P.native.slot iw) (Z.sample iw x),
        (P.native.test (selectedPayingJoin P.native.slot iw) (X.sample iw x)).2)) :
    Marked.RawSourceChartBound X Z readout := by
  let join := selectedPayingJoin P.native.slot
  have hMem (iw : SelectedPayingBase P.native.slot × ℝ) (hiw : iw ∈ A.orderPiece) :
      join iw ∈ P.native.occupied ∧ iw.2 ∈ Ioo 0 (1 - D.s) := by
    rw [hOrder] at hiw
    exact hiw
  have hExteriorMeasurable : Measurable S.native.paying.exterior := by
    change Measurable (P.native.original ∘ Prod.fst)
    rw [P.original_eq]
    exact measurable_fst
  have hPaying : ((A.base.prod (freeRanks D.s)).restrict A.orderPiece).map join = S.native.paying.law := by
    change _ = Marked.creationMeasure P.native.base D.s key.rankCount P.native.occupied
    rw [hBase, hOrder, P.base_eq]
    exact selectedPayingOrderPiece_map P.native.slot π D.s P.native.occupiedMeasurable
  have hSource : Marked.CarriesSource A P.native.source join P.native.slot.val := by
    intro iw hiw
    refine ⟨hMoves iw hiw, ?_⟩
    rw [P.native.occupiedRanks (join iw) (hMem iw hiw).1, List.getElem?_ofFn,
      dite_eq_left P.native.slot.isLt]
    simp [join]
  refine ⟨join.measurable, P.measurableCoefficient, hExteriorMeasurable, hRankMeasurable,
    hPaying, ?_, hSource, hPath, fun iw hiw => (hMem iw hiw).1, hOutside, hDraw, hMark, hSample, hRead⟩
  filter_upwards [ae_restrict_mem A.orderMeasurable] with iw hiw
  have hm := hMem iw hiw
  refine ⟨?_, ?_, ?_⟩
  · change A.coefficient iw.1 iw.2 = P.native.outside (join iw) * (P.native.source (join iw)).coefficient
    rw [← hMoves iw hiw, ← hOutside iw hiw]
    have hInside : (iw.1, iw.2) ∈ A.orderPiece ∧ iw.2 ∈ Ioo 0 (1 - D.s) := ⟨hiw, hm.2⟩
    simp only [TwoAppendChart.coefficient, ite_eq_left hInside,
      Marked.chartMoves, Marked.SourceMoves.coefficient, mul_assoc]
  · change A.original iw.1 = P.native.original (join iw).1
    rw [hOriginal, P.original_eq]
    exact (selectedPayingJoin_exterior P.native.slot iw).symm
  · change iw.2 = P.native.paying.rank (join iw)
    rw [P.native.toNativeSourcePiece.paying_rank hm.1]
    exact (selectedPayingJoin_rank P.native.slot iw).symm

end SKUpper.Route
