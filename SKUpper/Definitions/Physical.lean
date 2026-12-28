module
public import SKUpper.Definitions.Profile
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import QuantitativePaper.VectorMeasureMatrixOrder
public import QuantitativeFollowup.VectorScoreTail
public import HexagonPaper.ScalarVarianceMartingaleDecay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

abbrev Sample (D : Trial) := QuantitativePaper.VectorMarkedSample D.N

def physicalLaw (D : Trial) := QuantitativePaper.vectorMeasureSpinPathLaw (n := D.N)
  D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def brownianPast (D : Trial) (q : Level) := QuantitativePaper.vectorSpinPast D.N (q:ℝ).toNNReal

def observedPast (D : Trial) (q : Level) : MeasurableSpace (Sample D) :=
  MeasurableSpace.comap (fun z : Sample D => z.1.1) inferInstance ⊔
    ⨆ r : {r : Level // r ≤ q}, MeasurableSpace.comap
      (fun z : Sample D => QuantitativePaper.vectorMeasureState D.profile.val
        D.β (oldTime D) (oldTimeBound D) (r.val:ℝ).toNNReal z.1) inferInstance

def augmentedPast {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (past : Level → MeasurableSpace Ω) (q : Level) : MeasurableSpace Ω :=
  let completeAt := fun r => past r ⊔ MeasurableSpace.generateFrom {E : Set Ω | P E = 0}
  if q = 1 then completeAt q else ⨅ r : {r : Level // q < r}, completeAt r.val

def physicalProjection (D : Trial) (q : Level) (f : Sample D → ℝ) : Sample D → ℝ :=
  let raw : MeasurableSpace (Sample D) := inferInstance
  let law : @Measure (Sample D) raw := physicalLaw D
  let past := @augmentedPast (Sample D) raw law (observedPast D) q
  @MeasureTheory.condExp (Sample D) ℝ past
    (@NullMeasurableSpace.instMeasurableSpace (Sample D) raw law) _ _
    (@Measure.completion (Sample D) raw law) f

def terminalKernel (D : Trial) := QuantitativePaper.vectorConditionalTerminalSpinKernel
  (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def replicaLaw (D : Trial) := QuantitativePaper.vectorConditionalReplicaLaw
  (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def spinMean (D : Trial) := QuantitativePaper.vectorMeasureSpinMean (n := D.N)
  D.profile.val D.β (oldTime D) (oldTimeBound D)

def restartSpinWeight (D : Trial) (q : Level)
    (z : QuantitativePaper.VectorDisorderBrownianSample D.N)
    (σ : QuantitativePaper.Configuration D.N) : ℝ :=
  let x := QuantitativePaper.vectorMeasureState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z
  let P := QuantitativeFollowup.cavityVectorEndpointSpinKernel (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D) q (z.1, x)
  P.real {σ}

def spinCovariance (D : Trial) (q : Level)
    (z : QuantitativePaper.VectorDisorderBrownianSample D.N) :
    Matrix (Fin D.N) (Fin D.N) ℝ :=
  fun i j =>
    (∑ σ : QuantitativePaper.Configuration D.N,
      Paper.spinSign (σ i) * Paper.spinSign (σ j) * restartSpinWeight D q z σ) -
      spinMean D q z i * spinMean D q z j

def spinHessian (D : Trial) := QuantitativePaper.vectorMeasureHessianMatrix (n := D.N)
  D.profile.val D.β (oldTime D) (oldTimeBound D)

def selfOverlap (D : Trial) := QuantitativeFollowup.vectorSelfOverlap (n := D.N)
  D.profile.val D.β (oldTime D) (oldTimeBound D)

def centeredSelf (D : Trial) (q : Level) (z : Sample D) := selfOverlap D q z - expectedSelfOverlap D q

def spinScore (D : Trial) := QuantitativePaper.vectorMeasureOverlapScore (n := D.N)
  D.profile.val D.β (oldTime D) (oldTimeBound D)

def centeredScore (D : Trial) (q : Level) (z : Sample D) := spinScore D q z - selfOverlap D q z/2

def integratedVariance (D : Trial) (η : Measure Level) := ∫ q, (∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) ∂η

def longitudinal (D : Trial) (q : Level) := ∫ z, centeredScore D q z ^ 2 ∂physicalLaw D

def thermalTrace (D : Trial) := QuantitativePaper.vectorInterpolationTraceError (n := D.N)
  D.profile.val D.s D.β (oldTime D) (oldTimeBound D)

def elapsedClock (D : Trial) (a b : Level) :=
  clockMass D.N D.β D.ρ * ∫ r in (a:ℝ)..(b:ℝ), cdf D r ^ 2

def incidentVariance (D : Trial) := D.β^2 * oldTime D * ((D.N:ℝ)-1)/(D.N:ℝ)

def scalarSpeed (D : Trial) := fieldSpeed D.β D.ρ + incidentVariance D

def responseFactor (D : Trial) := (((D.N:ℝ)-1)/(D.N:ℝ)) * incidentVariance D / scalarSpeed D

def VarianceMapDomain (D : Trial) : Prop :=
  0 < D.ρ ∧ (1 : Level) ∉ freeSupport D

def clockAnchors (D : Trial) : Set ℝ := ((fun q : Level => (q:ℝ)) '' freeSupport D) ∪ {0,1}

def anchorMean (D : Trial) (x : ℝ) :=
  if x = 1 then 1 else if x = 0 then 0 else expectedSelfOverlap D (projIcc 0 1 (by norm_num) x)

def extendedMean (D : Trial) (q : Level) : ℝ := by
  classical
  let x : ℝ := q
  let l := sSup (clockAnchors D ∩ Iic x)
  let r := sInf (clockAnchors D ∩ Ici x)
  exact if x ∈ clockAnchors D then anchorMean D x else
    anchorMean D l + (x-l)/(r-l)*(anchorMean D r-anchorMean D l)

def varianceMap (D : Trial) (q : Level) : Level := projIcc 0 1 (by norm_num)
  ((fieldSpeed D.β D.ρ*(q:ℝ) + incidentVariance D * extendedMean D q)/scalarSpeed D)

def VarianceMapBasicStatement : Prop :=
  ∀ D : Trial, VarianceMapDomain D →
    (∀ q ∈ freeSupport D, extendedMean D q = expectedSelfOverlap D q) ∧
    (∀ q : Level, (varianceMap D q : ℝ) =
      (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) /
        scalarSpeed D) ∧
    Measurable (varianceMap D)

def imageProfile (D : Trial) := D.profile.val.map (varianceMap D)

def imageGamma (D : Trial) := HexagonPaper.scalarVarianceGamma (scalarSpeed D) (imageProfile D)

def imageMultiplier (D : Trial) := HexagonPaper.scalarVarianceK (scalarSpeed D) (imageProfile D)

def rightCurvature (D : Trial) (p : Level) := if p = 1 then
  derivWithin (imageMultiplier D) (Iic (1:ℝ)) 1 else
  derivWithin (imageMultiplier D) (Ici (p:ℝ)) (p:ℝ)

def multiplierGap (D : Trial) (q : Level) := 1-responseFactor D*imageMultiplier D (varianceMap D q)

def scalarDisplacement (D : Trial) (p : Level) := imageGamma D p - (p:ℝ)

end SKUpper
