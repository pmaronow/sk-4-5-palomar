module
public import SKUpper.Assemblies.III.RouteSingleForkNativeRankPrices
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule

open private joinedAppend chartFirst chartSecond from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private originCode transportHistory_originCode from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6

private def pairCodes {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) : TestedOrigin × TestedOrigin :=
  (originCode (X.history.testedOrigin X.first),originCode (X.history.testedOrigin X.second))

private theorem pairCodes_of_heq {k : ℕ} {H : HistoryTree k}
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') : pairCodes (joinedAppend A B) = pairCodes (joinedAppend A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

private abbrev chartCodes :=
  (originCode (J.secondCell.template.after.testedOrigin (chartFirst J)),
    originCode (J.secondCell.template.after.testedOrigin (chartSecond J)))

private theorem pairCodes_on_chart (z : J.occupied) :
    let A := (singleForkScheduledChoice choices g z.val.1.1).val
    let u := (J.row g).firstMove z.val.1.1 z.val.1.2
    let v := (J.row g).secondMove z.val.1.1 z.val.1.2 z.val.2
    pairCodes (A.summand u v) = chartCodes J := by
  let p := J.lift z
  have hz := J.flatten_lift z
  have hs := J.lift_support z
  let A (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    (singleForkScheduledChoice choices g y.1.1).val
  let a (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) := (J.row g).firstMove y.1.1 y.1.2
  let b (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) := (J.row g).secondMove y.1.1 y.1.2 y.2
  let shape (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) := pairCodes ((A y).summand (a y) (b y))
  change shape z.val = chartCodes J
  rw [← hz]
  calc
    _ = pairCodes (joinedAppend (J.firstCell.append p.val.1) (J.secondCell.append p)) :=
      pairCodes_of_heq (J.row_firstAppend_flatten g p hs.1)
        (J.row_secondAppend_flatten g p hs.1 hs.2.1)
    _ = _ := by
      let H := J.secondCell.template.after
      let e := J.secondCell.relevel p
      let rank := J.secondCell.output.ranks p
      exact Prod.ext (transportHistory_originCode H e rank (chartFirst J))
        (transportHistory_originCode H e rank (chartSecond J))

private theorem exists_drawn_of_true (o : TestedOrigin) (ho : isDrawn o = true) :
    ∃ a r, o = .drawn a r := by
  cases o <;> simp_all [isDrawn]

private theorem coordinates_of_nonzero (q : SingleForkExterior)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (ht : singleForkScheduledFlatPayoff g J q.val t ≠ 0) :
    let z := shapePoint q J.shapeKey.1 J.shapeKey.2 t
    let A := (singleForkScheduledChoice choices g q).val
    let u := (J.row g).firstMove q z.1.2
    let v := (J.row g).secondMove q z.1.2 z.2
    let X := A.summand u v
    ∃ first second,
      X.history.testedOrigin X.first = .drawn (singleForkRowRankName J first) (t first) ∧
      X.history.testedOrigin X.second = .drawn (singleForkRowRankName J second) (t second) ∧
      (TestedOrigin.drawn (singleForkRowRankName J first) 0,
        TestedOrigin.drawn (singleForkRowRankName J second) 0) = chartCodes J := by
  intro z A u v X
  have hInterior : q.val ∈ physicalInterior := q.property
  have hvalue : singleForkScheduledFlatPayoff g J q.val t = sourcePrefactor D false *
      J.payoff g (singleForkScheduledBothFreshReadout choices g) z := by
    simp only [singleForkScheduledFlatPayoff, dite_eq_left hInterior]
    rfl
  have hz : z ∈ J.occupied := by
    by_contra h
    apply ht
    have hoff : z ∉ (J.row g).occupied := h
    rw [hvalue, RowIndex.payoff, indicator_of_notMem hoff, mul_zero]
  have hdrawn : singleForkDrawnV4 X = true := by
    by_contra h
    apply ht
    have hon : z ∈ (J.row g).occupied := hz
    rw [hvalue, RowIndex.payoff, indicator_of_mem hon]
    change sourcePrefactor D false * ((J.row g).coefficient z *
      (if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0)) = 0
    simp [h]
  have hBoth : isDrawn (X.history.testedOrigin X.first) = true ∧
      isDrawn (X.history.testedOrigin X.second) = true := by
    simpa only [singleForkDrawnV4, Bool.and_eq_true] using hdrawn
  obtain ⟨hf,hs⟩ := hBoth
  obtain ⟨a,r,ha⟩ := exists_drawn_of_true _ hf
  obtain ⟨b,s,hb⟩ := exists_drawn_of_true _ hs
  obtain ⟨i,hi,hir,_⟩ := singleForkScheduledOriginAtRank J g q t hz X.first ha
  obtain ⟨j,hj,hjs,_⟩ := singleForkScheduledOriginAtRank J g q t hz X.second hb
  have h0 : X.history.testedOrigin X.first = .drawn (singleForkRowRankName J i) (t i) := by
    rw [hi,hir,ha]
  have h1 : X.history.testedOrigin X.second = .drawn (singleForkRowRankName J j) (t j) := by
    rw [hj,hjs,hb]
  refine ⟨i,j,h0,h1,?_⟩
  have hc := pairCodes_on_chart g J ⟨z,hz⟩
  change pairCodes X = chartCodes J at hc
  simpa only [pairCodes,h0,h1,originCode] using hc

theorem singleForkNativeFixedRankNames :
    (∀ q w, singleForkScheduledFlatPayoff g J q w = 0) ∨
      ∃ first second, singleForkNativeRankOrigins g J first second := by
  by_cases h : ∀ q w, singleForkScheduledFlatPayoff g J q w = 0
  · exact Or.inl h
  simp only [not_forall] at h
  obtain ⟨q,t,ht⟩ := h
  have hq : q ∈ physicalInterior := by
    by_contra nq
    exact ht (by simp [singleForkScheduledFlatPayoff,nq])
  obtain ⟨i,j,_,_,hc⟩ := coordinates_of_nonzero g J ⟨q,hq⟩ t ht
  refine Or.inr ⟨i,j,?_⟩
  intro p w hp
  obtain ⟨i',j',hi,hj,hc'⟩ := coordinates_of_nonzero g J p w hp
  have he := hc.trans hc'.symm
  have ei : i = i' := singleForkRowRankName_injective J
    (TestedOrigin.drawn.inj (congrArg Prod.fst he)).1
  have ej : j = j' := singleForkRowRankName_injective J
    (TestedOrigin.drawn.inj (congrArg Prod.snd he)).1
  exact ⟨by simpa only [ei] using hi, by simpa only [ej] using hj⟩

end SKUpper.Route
