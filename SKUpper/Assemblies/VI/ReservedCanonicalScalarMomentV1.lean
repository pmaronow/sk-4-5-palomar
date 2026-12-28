module
public import SKUpper.Assemblies.VI.ReservedScalarPaidTreeV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeHistoryV1
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem scalarPairMoment_of_fixedHistory
    (D : Trial) {k : ℕ} {H K : HistoryTree k} (X : ConnectedSummand H) (Y : ConnectedSummand K)
    (d : X.arity = Y.arity) (history : cast (congrArg HistoryTree d) X.history = Y.history)
    (old : Fin.cast d ∘ X.original = Y.original)
    (first : (Fin.cast d X.first.1,Fin.cast d X.first.2) = Y.first)
    (second : (Fin.cast d X.second.1,Fin.cast d X.second.2) = Y.second)
    (l r : Fin k) (B : Finset (Fin 3)) :
    scalarPairMoment D X l r B = scalarPairMoment D Y l r B := by
  rcases X with ⟨nx,hx,ox,fx,sx⟩
  rcases Y with ⟨ny,hy,oy,fy,sy⟩
  dsimp only at d history old first second
  subst ny
  have ho : ox = oy := by
    funext i
    exact congrFun old i
  have hf : fx = fy := by simpa using first
  have hs : sx = sy := by simpa using second
  have hh : hx = hy := history
  subst oy
  subst fy
  subst sy
  subst hy
  rfl

def canonicalRowScalarSummand {D : Trial} {I : Type} [MeasurableSpace I]
    {choices : SourceChoices D} {F : HistoryFamily I 4} (J : RowIndex choices F)
    (z : J.occupied) : ConnectedSummand (F.history z.val.1.1) :=
  ⟨J.secondCell.template.arity, J.secondCell.output.history (J.lift z),
    J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin,
    (J.secondCell.template.keep.spin J.firstCell.template.first,
      J.secondCell.template.keep.spin J.firstCell.template.second),
    (J.secondCell.template.first,J.secondCell.template.second)⟩

theorem canonicalRow_scalarPairMoment_eq_fixedSummand
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    {F : HistoryFamily I 4} (J : RowIndex choices F) (g : AllGeometry choices)
    (z : J.occupied) (l r : Fin 4) (B : Finset (Fin 3)) :
    scalarPairMoment D (scheduledRowMovesV1 (J.row g) z.val).reservedSummand l r B =
      scalarPairMoment D (canonicalRowScalarSummand J z) l r B := by
  obtain ⟨d,hh,ho,hf,hs⟩ := J.fixedNativeHistory_on_occupiedV1 g z
  exact scalarPairMoment_of_fixedHistory D _ _ d hh ho hf hs l r B

theorem canonicalRow_scalarPairMoment_eq_occupiedForkTree
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {F : HistoryFamily I 4} (J : RowIndex choices F) (g : AllGeometry choices)
    (z : J.occupied) (l r : Fin 4) (B : Finset (Fin 3)) :
    let X := canonicalRowScalarSummand J z
    scalarPairMoment D (scheduledRowMovesV1 (J.row g) z.val).reservedSummand l r B =
      (scalarOccupiedForkTree X.history.original.tree (reservedScalarPairOccurrences X l r B)).eval
        D 0 (varianceMap D ∘ J.fixedNativeClockV1 z) 0 0 :=
  (canonicalRow_scalarPairMoment_eq_fixedSummand J g z l r B).trans
    (scalarPairMoment_eq_occupiedForkTree rows D clock mass (canonicalRowScalarSummand J z) l r B)

end SKUpper.Route
