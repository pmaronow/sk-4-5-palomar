module
public import SKUpper.Assemblies.III.ActiveRowRawJet
public import SKUpper.Assemblies.III.ActiveRowCoefficientRestoration

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def ActiveMixedFirstSplitStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ∀ x ∈ Icc (0 : ℝ) 1,
        activeMixedRow D tag p q x = activeSplitCorner D tag p q [0] x false

def ActiveConnectedQuadraticCornerStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      let I := Icc (0 : ℝ) 1
      activeRowPrefactor D tag *
        (iteratedDerivWithin 2 (activePureRow D tag p q) I 0 / 2 -
          derivWithin (activeMixedRow D tag p q) I 0) = activeQuadratic D tag p q 0

def ActiveCubicSplitCornerStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      let I := Icc (0 : ℝ) 1
      iteratedDerivWithin 3 (activePureRow D tag p q) I 0 = activeSplitCorner D tag p q [0,0,0] 0 false ∧
      iteratedDerivWithin 2 (activeMixedRow D tag p q) I 0 = activeSplitCorner D tag p q [0,1,1] 0 false

def ActiveCoefficientSmoothnessStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ContDiffOn ℝ 2 (activeQuadratic D tag p q) (Icc 0 1) ∧
      ContDiffOn ℝ 1 (fun x => activeCubic D tag p q x false) (Icc 0 1)

def ActiveQuadraticRestorationDerivativeStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      HasDerivWithinAt (activeQuadratic D tag p q) (quadraticRestorationSlope D tag p q 0 false)
        (Icc 0 1) 0

theorem activeCoefficientRegularity_of_parts
    (smooth : ActiveCoefficientSmoothnessStatement)
    (slope : ActiveQuadraticRestorationDerivativeStatement) :
    ActiveCoefficientRegularityStatement := by
  intro D K trial domain tag p q originals
  exact ⟨(smooth D K trial domain tag p q originals).1,
    (smooth D K trial domain tag p q originals).2, slope D K trial domain tag p q originals⟩

theorem activeRowCornersMixedSummedCorner_of_split_jets
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (first : ActiveMixedFirstSplitStatement) (quadratic : ActiveConnectedQuadraticCornerStatement)
    (cubic : ActiveCubicSplitCornerStatement) (slope : ActiveQuadraticRestorationDerivativeStatement) :
    ActiveRowCornersMixedSummedCornerStatement := by
  intro D K trial domain tag p q originals
  have orders := activeRow_mixedOrders_of_source appends jets normal domain originals
  have hQuad := quadratic D K trial domain tag p q originals
  obtain ⟨hJ, hL⟩ := cubic D K trial domain tag p q originals
  have hslope := (slope D K trial domain tag p q originals).derivWithin
    (uniqueDiffOn_Icc_zero_one 0 (by norm_num))
  refine ⟨first D K trial domain tag p q originals, orders, ?_, ?_⟩
  · rw [← orders, ← hQuad]
    ring
  · rw [hJ, hL, hslope, activeCubic]

theorem activeRowCornersRestoreCoefficients_of_parts
    (smooth : ActiveCoefficientSmoothnessStatement)
    (slope : ActiveQuadraticRestorationDerivativeStatement)
    (siteChange : ActiveCoefficientEndpointChangeStatement)
    (pure : ActiveRowCornersPureTaylorCornerStatement)
    (mixed : ActiveRowCornersMixedSummedCornerStatement)
    (site : ActiveRowCornersFullSiteTransferStatement) :
    ActiveRowCornersRestoreCoefficientsStatement :=
  restoreCoefficients_of_regularity_and_endpoint_change
    (activeCoefficientRegularity_of_parts smooth slope) siteChange pure mixed site

end SKUpper
