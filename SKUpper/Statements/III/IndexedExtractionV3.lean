module
public import SKUpper.Geometry.OverlayAssembly
public import SKUpper.Definitions.Local.III.Extraction

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def ExtractionAmbientCDFRangeV3Statement : Prop :=
  ∀ (D : Trial) (C : CutData) (i : ℕ),
    C.ambient univ < ⊤ →
    C.ambient.restrict (closure (cdfBand D i)) = C.ambient →
    C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ)) →
    Continuous (fun q : Level => cdf D q) →
    ∀ q ∈ extractionPhysicalHull C, cdf D q ∈ Icc (bandValue D.s i) (2 * bandValue D.s i)

def CanonicalExtractionOverlayV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) (C : CutData),
    Geometry.CutInputV2 D K i middle C →
    ∀ (physicalOrigin cdfOrigin : ℝ) (sources : List OwnedInterval)
      (domain : IsIntervalPart (extractionOverlayDomain C sources)),
      (∀ I ∈ sources, (ownedLevels I).Nonempty) →
      ContinuousOn (fun q : Level => cdf D q) (extractionPhysicalHull C) →
      let O := buildExtractionOverlay D C physicalOrigin cdfOrigin sources domain
      OverlayOnV2 D C sources physicalOrigin cdfOrigin O ∧
      O.parts.length ≤ 2 * O.counted.card + 1 ∧
      overlayCount O ≤ 2 + 3 * O.counted.card

def SuppliedExtractionOverlayV3Statement : Prop :=
  ∀ (D : Trial) (C : CutData) (physicalOrigin cdfOrigin : ℝ) (sources : List OwnedInterval)
    (domain : IsIntervalPart (extractionOverlayDomain C sources)),
    IsCompact (extractionPhysicalHull C) →
    (extractionPhysicalHull C).OrdConnected →
    ContinuousOn (fun q : Level => cdf D q) (extractionPhysicalHull C) →
    MonotoneOn (fun q : Level => cdf D q) (extractionPhysicalHull C) →
    (∀ I ∈ sources, (ownedLevels I).Nonempty) → Geometry.CountedFarOnV2 C →
    let O := buildExtractionOverlay D C physicalOrigin cdfOrigin sources domain
    (∀ p ∈ O.generators, IsIntervalPart p) →
    Geometry.generatorPositions O.generators ⊆ O.counted →
    OverlayOnV2 D C sources physicalOrigin cdfOrigin O ∧
    O.parts.length ≤ 2 * O.counted.card + 1

def IndexedExtractionV3Statement : Prop :=
  ExtractionGeometryStatementV2 ∧ ExtractionAxisMeshV2Statement ∧
  CanonicalExtractionOverlayV3Statement ∧ SuppliedExtractionOverlayV3Statement ∧
  ExtractionAmbientCDFRangeV3Statement ∧
  ∀ X : IndexedTest, ExtractionEarlierDiagonal X

end SKUpper
