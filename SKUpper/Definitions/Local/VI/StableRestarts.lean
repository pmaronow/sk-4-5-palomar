module
public import SKUpper.Definitions.Local.VI.Stable
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped Topology

namespace SKUpper

def stableScalarSquare (D : Trial) (z : Level) (ω : Paper.BrownianSample) : ℝ :=
  FRSB.M (stableScalarBeta D) D.profile.val z ω ^ 2

def stableRestSquare (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1) (z : Level)
    (ω : stableRestSample D) : ℝ :=
  cavityRestSelfOverlap (stableRestRow D ht) D.profile.val z ω

def stableScalarStrictSquare (D : Trial) (r z : Level) (ω : Paper.BrownianSample) : ℝ :=
  if r < z then cavityScalarFutureSquare (stableScalarBeta D) D.profile.val r z ω else 0

def stableRestStrictSquare (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1) (r z : Level)
    (ω : stableRestSample D) : ℝ :=
  if r < z then cavityRestFutureSquare (stableRestRow D ht) D.profile.val r z ω else 0

abbrev stableScalarObservedPast (D : Trial) (r : Level) : MeasurableSpace Paper.BrownianSample :=
  ⨆ q : {q : Level // q ≤ r}, (borel ℝ).comap
    (parisiPhysicalSplitState (stableScalarBeta D) 0 D.profile.val q.val)

abbrev stableRestObservedPast (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1) (r : Level) :
    MeasurableSpace (stableRestSample D) :=
  MeasurableSpace.comap (fun ω : stableRestSample D => ω.1) inferInstance ⊔
    ⨆ q : {q : Level // q ≤ r}, MeasurableSpace.comap
      (anisotropicMeasureState (stableRestRow D ht) D.profile.val q.val) inferInstance

def stableUsualProjection {Ω : Type} [raw : MeasurableSpace Ω] (P : Measure Ω)
    (past : Level → MeasurableSpace Ω) (r : Level) (f : Ω → ℝ) : Ω → ℝ :=
  @MeasureTheory.condExp Ω ℝ (augmentedPast P past r)
    (@NullMeasurableSpace.instMeasurableSpace Ω raw P) _ _
    (@Measure.completion Ω raw P) f

end SKUpper
