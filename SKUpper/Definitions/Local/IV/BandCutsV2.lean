module
public import SKUpper.Definitions.Local.IV.CutGeometry
public import SKUpper.Geometry.CutInputs

@[expose] public section
noncomputable section

namespace SKUpper

def BandCutFamilyInputV2 (D : Trial) (K : Constants D.β) : Prop :=
  ∀ i ∈ cutBandIndices D.s, Geometry.BandCutAnalyticInput D K i

def bandCutFamilyV2 (D : Trial) (K : Constants D.β) (middle : Bool)
    (inputs : BandCutFamilyInputV2 D K) : ℕ → CutData :=
  fun i => if h : i ∈ cutBandIndices D.s then
    Geometry.buildTrialBandCuts D K i middle (inputs i h)
  else emptyBandCuts

def BandCutFamilyOnV2 (D : Trial) (K : Constants D.β) (middle : Bool)
    (cuts : ℕ → CutData) : Prop :=
  ∀ i ∈ cutBandIndices D.s,
    Geometry.CutInputV2 D K i middle (cuts i) ∧ Geometry.CountedFarOnV2 (cuts i)

end SKUpper
