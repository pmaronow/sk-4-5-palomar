module
public import SKUpper.Definitions.Local.VI.ReservedSourcesV2
public import SKUpper.Definitions.Local.VI.ReservedCertificate
public import SKUpper.Geometry.HardReceiving
public import SKUpper.Geometry.ReserveV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def ReservedHardTrialV2On (D : Trial) (K : Constants D.β) (i : ℕ) (E : ExtractionInput) : Prop :=
  SectionFive D K .hard ∧
  ∃ (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (μ : Profile D.s) (analytic : Geometry.BandCutAnalyticInput D K i) (hρ : 0 < D.ρ)
    (atomless : NullSingletonClass (freeMeasure D)),
    letI := atomless
    ∃ (h : Hierarchy) (saved : Option Overlay) (raw : ExtractionInput)
      (cut : Geometry.CutInputV2 D K i false h.cuts),
      Geometry.HardHierarchyCertificateV2 cutter windows D μ K i analytic hρ h saved raw ∧
      E = Geometry.hardExtractionInputOnHullV2 D μ h cut.toCutInput.2.2.2.1 saved ∧
      ExtractionDomainV2 D E i (hierarchySources h) 0 0

def ReservedMiddleTrialV2On (D : Trial) (K : Constants D.β) (i : ℕ) (E : ExtractionInput)
    (precision : ℝ) (X : IndexedTest) : Prop :=
  SectionFive D K .middle ∧
  ∃ (ranks : MiddleReserveRankInputs) (band : Geometry.BandCutAnalyticInput D K i)
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0) (hρ : 0 < D.ρ)
    (saved : Option Overlay) (physicalOrigin cdfOrigin : ℝ),
    let B := buildMiddleReserveV2 ranks D K i band atomless hρ saved precision
    E = B.input ∧ X = B.test ∧
    ExtractionDomainV2 D E i (reserveCores B.grid) physicalOrigin cdfOrigin

def ReservedTrialTestV2On (D : Trial) (K : Constants D.β) (i : ℕ) (E : ExtractionInput)
    (precision : ℝ) (X : IndexedTest) : Prop :=
  0 < precision ∧ X = extractIndexedV2 D E precision ∧
  (∀ q ∈ E.carrier, (varianceMap D q : ℝ) ≤ K.far * bandValue D.s i) ∧
  (ReservedHardTrialV2On D K i E ∨ ReservedMiddleTrialV2On D K i E precision X)

def ReservedCertificateStrictAndTiedHistoryV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
      let K' := cast (congrArg Constants hβ.symm) K
      ∀ i E precision X, ReservedTrialTestV2On D K' i E precision X → orderedTest X ≠ 0 →
        ReservedExteriorOn D i X C ∧ ReservedCertificateOn D i X ∧
        (∀ᵐ z ∂orderedTest X,
          componentClassValue D z.2 z.2 3 = 0 ∧
          ∀ copy : ReservedCopy, Nonempty
            (protectedAppendsChoice D (reservedMarks copy z).1 (reservedMarks copy z).2))

def ReservedCertificateUnusedThermalV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X →
    ∀ (a : ℝ), endpointWidth D.N ≤ a →
    ∀ (key : ReservedSourceKeyV2) (B : Type) [MeasurableSpace B]
      (P : ReservedNativePieceV2 D (orderedTest X) (min a 1) false key B),
      key.freshPart = .thermal → ∀ z : P.native.occupied, P.unusedThermalOn z

end SKUpper
