module
public import SKUpper.Native.Dictionary
public import SKUpper.Definitions.Receiving

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper
open scoped Classical

def FiniteModelStatement : Prop := ∀ (N : ℕ) (β : ℝ), 0 < N → 1 < β →
  Integrable (SKMeanBias.logPartition N β) (SKMeanBias.couplingLaw N) ∧
  (∀ g : SKMeanBias.Couplings N, |SKMeanBias.logPartition N β g-(N:ℝ)*Real.log 2| ≤
    β/Real.sqrt (N:ℝ) * ∑ e : SKMeanBias.Edge N, |g e|) ∧
  SKMeanBias.parisiLimit β = Paper.parisiPDEValue β 0

def ScoreUnitsStatement : Prop := ∀ D : Trial, 0 < D.ρ → ∀ q : Level,
  (∫ z, spinScore D q z ∂physicalLaw D) = expectedSelfOverlap D q/2 ∧
  longitudinal D q = QuantitativeFollowup.vectorMeanDirectionCovariance (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

def OrdinaryRankVarianceStatement : Prop := ∀ D : Trial, 0 < D.ρ → Ordinary D →
  ∀ I : Set ℝ, I.OrdConnected → I ⊆ Ioo 0 (1-D.s) → ∀ u : ℝ, 0 < u →
  0 < volume.real I → (∀ᵐ w ∂volume.restrict I, u ≤ cdf D (freeQuantile D w)) →
  let h := volume.real I
  let e := (clockMass D.N D.β D.ρ*u)⁻¹
  let d := QuantitativeFollowup.parisiQuantileImageDiameter D.profile.val D.s I
  (∫ w in I, variance (selfOverlap D (freeQuantile D w)) (physicalLaw D)) ≤
    128*(min h (e*(1+max (Real.log (h/e)) 0)) + (e*d)^(2/3:ℝ)*h^(1/3:ℝ))

def SpinCovarianceProcessStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → ∀ i j : Fin D.N,
    Measurable (fun z : Level × Sample D => spinCovariance D z.1 z.2.1 i j) ∧
    ∀ z : Sample D, Continuous (fun q : Level => spinCovariance D q z.1 i j)

def SpinCovarianceFixedLevelStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → ∀ q : Level, ∀ᵐ z ∂physicalLaw D,
    spinCovariance D q z.1 = QuantitativePaper.vectorMeasureSpinCovariance
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q z.1

def PhysicalKernelStatement : Prop := ∀ D : Trial, 0 < D.ρ →
  IsProbabilityMeasure (physicalLaw D) ∧ ∀ q : Level,
    augmentedPast (physicalLaw D) (observedPast D) q ≤
      NullMeasurableSpace.instMeasurableSpace (μ := physicalLaw D) ∧
    ∀ σ : QuantitativePaper.Configuration D.N,
      Integrable (fun x : NullMeasurableSpace (Sample D) (physicalLaw D) =>
        if x.2 = σ then (1 : ℝ) else 0) (physicalLaw D).completion ∧
      ∀ᵐ z ∂physicalLaw D, (terminalKernel D q z).real {σ} =
        physicalProjection D q (fun x => if x.2 = σ then 1 else 0) z

def PlantedWeightStatement : Prop := ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ →
  (∀ q ∈ freeSupport D, ∀ z : Level, |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤
    4*|(z:ℝ)-q|) → ∀ κ : Level → ℝ, Measurable κ → MemLp κ 2 (freeMeasure D) →
  let W := fun z : Sample D => ∫ q, κ q*(2*spinScore D q z-expectedSelfOverlap D q) ∂freeMeasure D
  Integrable W (physicalLaw D) ∧ (∫ z, W z ∂physicalLaw D) = 0 ∧
    variance W (physicalLaw D) ≤ 16/clockMass D.N D.β D.ρ * ∫ q, (κ q)^2 / cdf D q ∂freeMeasure D

def ScalarRootWeightStatement : Prop := ∀ D : Trial, 2 ≤ D.N → ∀ q : Level,
  0 ≤ imageGamma D q ∧ imageGamma D q ≤ min 1 (scalarSpeed D*(q:ℝ))

def GeneralMultiplierStatement : Prop := ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
  ∀ (d : ℝ) (μ : Paper.ParisiMeasure), d ∈ Icc (β^2/2) (β^2) → ∀ q : Level,
    max 0 (HexagonPaper.scalarVarianceK d μ q-1) ≤
      C*(scalarExcess β μ^(2/5:ℝ)+|d-β^2|)

def OverflowPrice (D : Trial) (v k : ℝ) :=
  let H := bottomWidth D.N D.ρ
  (clockMass D.N D.β D.ρ)⁻¹ *
    (logSize D.N^2/v + logSize D.N * reserveCount v H * endpointWidth D.N/(v*k))

def futureSquare {Ω : Type} [MeasurableSpace Ω] (D : Trial) (P : Measure Ω)
    (weight : Level → Level → Ω → ℝ) :=
  ∫ r, (∫ x, (∫ z in Ioi r, weight r z x ∂freeMeasure D)^2 ∂P) ∂freeMeasure D

end SKUpper
