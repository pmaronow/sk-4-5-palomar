module
public import SKUpper.Assemblies.VI.ReservedCanonicalScalarVariationV1
public import SKUpper.Assemblies.VI.ReservedFiniteScalarProductVariationV1

@[expose] public section
noncomputable section
open Set MeasureTheory QuantitativePaper FourPapersCommon
open scoped ENNReal

namespace SKUpper.Route
open Marked.NativeSchedule

theorem scalarConnectedBlockVariationV1
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) :
    ScalarConnectedBlockVariation D g 1 := by
  intro s a b L inside hL x
  have h := scalarCutConnectedBlock_variationV1 D hR g s a b inside L
    (fun F hF => (hL F hF).1) (fun F hF => (hL F hF).2) x
  simpa only [one_mul, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using h

theorem canonicalShapePoint_scalarPairMoment_variationV1
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {F : HistoryFamily I 4} (J : RowIndex choices F) (g : AllGeometry choices)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (l r : Fin 4) (B : Finset (Fin 3)) (f : ℝ → ℝ)
    (read : ∀ t ∈ s, f t =
      scalarPairMoment D (scheduledRowMovesV1 (J.row g) (shapePoint x a b (w t))).reservedSummand l r B) :
    eVariationOn f s ≤ 36 := by
  have h := canonicalShapePoint_scalarPairMoment_variation rows clock mass 1 le_rfl
    (scalarConnectedBlockVariationV1 D (responseScalarRow_admissibleV5 D clock mass) 0)
    J g x a b s w hw domain l r B f read
  simpa using h

end SKUpper.Route
