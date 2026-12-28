module
public import SKUpper.Definitions.Local.VI.StableScope
public import SKUpper.Native.Cavity
public import HexagonPaper.ScalarChapterSix
public import HexagonPaper.ScalarVarianceMartingaleDecay
public import QuantitativeFollowup.ScalarMultiplierDomination
public import QuantitativeFollowup.FollowupCavityThreeEndpointIntegral

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativeFollowup
open scoped Topology

namespace SKUpper

abbrev stableRestSize (D : Trial) := D.N - 1

theorem stableFloorRange (D : Trial) : D.s ∈ Icc (0 : ℝ) 1 :=
  ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩

def stableCavityRow (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) (w : Level) :=
  followupCavitySpinModel (stableRestSize D) D.β D.ρ D.positiveBeta hρ w w.property

def stableRestRow (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) :=
  followupCavityRestSpinModel (stableRestSize D) D.β D.ρ D.positiveBeta hρ

abbrev stableRestSample (D : Trial) := AnisotropicDisorderBrownianSample (stableRestSize D)

def stableRestLaw (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : Measure (stableRestSample D) :=
  anisotropicMeasureSampleLaw (stableRestRow D hρ) D.profile.val D.s

abbrev stableScalarSpeed (D : Trial) := followupCavityD (stableRestSize D) D.β D.ρ

abbrev stableScalarBeta (D : Trial) := followupCavityScalarBeta (stableRestSize D) D.β D.ρ

theorem stableScalarBeta_ne (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) :
    stableScalarBeta D ≠ 0 :=
  (followupCavityScalarBeta_pos (stableRestSize D) D.β D.ρ D.positiveBeta hρ).ne'

abbrev stableTransportSpace (D : Trial) := endpointFixedL2 (freeMeasure D)

def stableCompression (D : Trial) : Lp ℝ 2 (freeMeasure D) →L[ℝ] stableTransportSpace D :=
  endpointFixedL2Compression (freeMeasure D)

def stableResponse (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) :
    stableTransportSpace D →L[ℝ] stableTransportSpace D :=
  scalarResponseL2Operator (stableScalarBeta D) (stableScalarBeta_ne D hρ)
    D.profile.val D.s (stableFloorRange D) D.profile.property

def stableGamma (D : Trial) := FRSB.Gamma (stableScalarBeta D) D.profile.val

def stableMultiplier (D : Trial) :=
  HexagonPaper.scalarVarianceK (stableScalarSpeed D) D.profile.val

def stableCubic (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  cavityPhysicalCubicSupremum (stableRestSize D) D.profile.val D.β D.ρ D.s D.positiveBeta hρ

def stableRestWeights (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ × ℝ :=
  (cavitySignedResponseWeightedA (stableRestRow D hρ) D.profile.val D.s (stableScalarBeta D),
   cavitySignedResponseWeightedJ (stableRestRow D hρ) D.profile.val D.s (stableScalarBeta D) Finset.univ)

def stableCenteredRest (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) :
    stableRestSample D → Lp ℝ 2 (freeMeasure D) :=
  cavityRestL2Process (stableRestRow D hρ) D.profile.val D.s

def stableRestVariance (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  cavityRestVariance (stableRestRow D hρ) D.profile.val D.s

def stableResponseTrace (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  followupCavityTraceMinus (stableRestSize D) D.β D.ρ D.positiveBeta hρ
    D.profile.val D.s (stableFloorRange D) D.profile.property

def stableTracePenalty (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  followupCavityPenalty (stableRestSize D) D.β D.ρ D.positiveBeta hρ D.profile.val D.s

def stableSiteVariance (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  followupCavitySiteVariance (stableRestSize D) D.β D.ρ hρ D.profile.val D.s

def stableSignedResponse (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  ∫ z, cavitySignedResponseT (stableRestRow D hρ) D.profile.val D.s
    (stableScalarBeta D) (stableScalarBeta_ne D hρ) z ∂freeMeasure D

def stableTaylorRemainder (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  followupCavityIntegratedTaylorRemainder (stableRestSize D) D.β D.ρ D.positiveBeta hρ
    D.profile.val D.s

end SKUpper
