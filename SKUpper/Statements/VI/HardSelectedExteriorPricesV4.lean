module
public import SKUpper.Statements.VI.HardSignedPriceV2
public import SKUpper.Statements.VI.ReservedCertificateV2
public import SKUpper.Assemblies.III.PairedResponseV5

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

structure SelectedRecoveryBudgetOnV4 {D : Trial} (X : IndexedTest)
    (selection : ProtectedReuseSelectionV2 D) (coreBudget siteBudget : ℝ) : Prop where
  response : recoveryTerm D X = pairedSignedNonreservedSumV5 selection (orderedTest X) +
    pairedSignedClassIntegralV2 selection 3 (orderedTest X) +
    pairedSignedClassIntegralV2 selection 6 (orderedTest X)
  core : pairedNonreservedCoreAbsoluteSumV5 selection (orderedTest X) ≤ coreBudget
  site : |pairedSiteIntegralV5 selection (orderedTest X) true| +
    |pairedSiteIntegralV5 selection (orderedTest X) false| ≤ siteBudget

structure SelectedRecoveryReportAgreementV4 {D : Trial} (X : IndexedTest)
    (selection : ProtectedReuseSelectionV2 D) : Prop where
  signed : signedNonreservedSum D (orderedTest X) = pairedSignedNonreservedSumV5 selection (orderedTest X)
  core : nonreservedCoreAbsoluteSum D (orderedTest X) ≤ pairedNonreservedCoreAbsoluteSumV5 selection (orderedTest X)
  site : nonreservedSiteAbsoluteSum D (orderedTest X) ≤
    |pairedSiteIntegralV5 selection (orderedTest X) true| + |pairedSiteIntegralV5 selection (orderedTest X) false|
  reserved : ∀ c : Fin 13, c = 3 ∨ c = 6 →
    signedClassIntegral D c (orderedTest X) = pairedSignedClassIntegralV2 selection c (orderedTest X)

def HardSelectedBandBudgetOnV4 (D : Trial) (i : ℕ) (X : IndexedTest)
    (A k S R l P : ℝ) : Prop :=
  let π := orderedTest X
  ∃ selection : ProtectedReuseSelectionV2 D,
    SelectedRecoveryBudgetOnV4 X selection
      (A * logSize D.N^k * (signedBottom D / signedMass D) + A * (D.N : ℝ)^(-P))
      (S * π.real Set.univ / (D.N : ℝ)) ∧
    SelectedRecoveryReportAgreementV4 X selection ∧
    ∀ a : ℝ, endpointWidth D.N ≤ a →
      |pairedSignedClassIntegralV2 selection 3 π| + |pairedSignedClassIntegralV2 selection 6 π| ≤
        R * logSize D.N^l * hardRadiusPrice D i X a + R * (D.N : ℝ)^(-P)

def HardSelectedExteriorPricesV4Statement : Prop :=
  ∀ (β : ℝ), 1 < β → ∃ S : ℝ, 0 < S ∧
    ∀ (K : Constants β) (Cgeom : ℝ) (W : HardComparisonWidthV2) (P : ℝ),
      1 ≤ Cgeom → 0 < P →
      ∃ A k R l : ℝ, 0 < A ∧ 0 ≤ k ∧ 0 < R ∧ 0 ≤ l ∧
        ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
          ∀ (i : ℕ) (E : ExtractionInput) (precision : ℝ) (X : IndexedTest),
            NonreservedPricingDomainV2 D (hβ.symm ▸ K) .hard i E precision (W.width D) W.bound Cgeom →
            ReservedTrialTestV2On D (hβ.symm ▸ K) i E precision X →
            orderedTest X ≠ 0 → HardSelectedBandBudgetOnV4 D i X A k S R l P

end SKUpper
