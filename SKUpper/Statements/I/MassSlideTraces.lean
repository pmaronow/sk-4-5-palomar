module
public import SKUpper.Statements.I.MassSlideTracesParts

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def MassSlideSupportPrimitiveStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), Penalized D C → ∀ q ∈ freeSupport D, ∀ y : Level,
    0 ≤ ∫ x in (y : ℝ)..(q : ℝ),
      expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) -
        expectedSelfOverlap D q - 2 * (x - (q : ℝ))

def MassSlideTracesStatement : Prop :=
  MassSlideTracesLeftSlideTraceStatement ∧ MassSlideTracesRightSlideTraceStatement ∧
    MassSlidePenaltyCDFStatement ∧ MassSlideFeasibleCDFStatement ∧
    MassSlideObjectiveVariationStatement ∧ MassSlideSupportPrimitiveStatement

end SKUpper
