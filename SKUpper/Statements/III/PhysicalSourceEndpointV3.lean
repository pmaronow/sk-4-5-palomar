module
public import SKUpper.Definitions.Local.III.PhysicalSourceEndpointV3

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper
open QuantitativePaper FourPapersCommon

def PhysicalSourceSpectatorRootV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ color : Fin 2, (rowRoot (sourceEndpointRow D color)).map
      (sourceRetainedDisorder D color) = rowRoot (physicalRow D)

def PhysicalSourceSpectatorKernelsV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (color : Fin 2) g x,
      (rowGibbs (sourceEndpointRow D color) g x).map (sourcePhysicalSpin D color) =
        rowGibbs (physicalRow D) (sourceRetainedDisorder D color g) (sourceRetainedField D color x) ∧
      ∀ a b : Level, a ≤ b →
        (freshEdge (sourceEndpointRow D color) g a b x).map (sourceRetainedWiener D color) =
          freshEdge (physicalRow D) (sourceRetainedDisorder D color g) a b
            (sourceRetainedField D color x)

def PhysicalSourcePrunedChainV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (d : ℕ) (q : ℕ → Level), Antitone q → q 0 = 1 → q d = 0 →
    ∀ P : ObservationPairTree d,
      (rawLaw (physicalRow D) q P.tree).map (P.spins ∘ Prod.snd) =
        physicalSourceForkPair D (q P.splitLevel)

def PhysicalSourceTreePairV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (l : ℕ) (G : OriginalTree l) (i j : Fin l), i ≠ j →
      (physicalSpinsLaw D G).map (fun spins => (spins i, spins j)) =
        physicalSourceForkPair D (meetLevel G.level (G.labels i) (G.labels j))

def PhysicalSourceNativeEdgeV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (g : Couplings D.N) (a b : Level) (x : Fin D.N → ℝ), a ≤ b →
      edgeEndpoint (physicalRow D) g a b x =
        (vectorWienerMeasure D.N).map (physicalNativeEdgeField D g a b x)

def PhysicalSourceSpectatorTreeV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (l : ℕ) (G : OriginalTree l) (color : Fin 2),
      sourcePhysicalSpinsLaw D G color = physicalSpinsLaw D G

def PhysicalSourceNativeForkV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ q : Level, physicalSourceForkState D q = physicalNativeForkState D q ∧
      ∀ z, physicalSourceForkArm D q z = physicalNativeForkArm D q z

end SKUpper
