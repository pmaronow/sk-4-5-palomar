module
public import SKUpper.Route.Marked.ClockOnlyAtomQuotient
public import SKUpper.Route.Marked.RoundedClockSpinAtoms
public import SKUpper.MarkedAdapters.ClockRoundedEndpointScoreV5
public import SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
public import SKUpper.W.K_marked_clock_normalized_finite_control_145c02519286.Main

@[expose] public section
noncomputable section
open Set
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked ClockRetained

theorem normalizedClockOnly_hasDerivAt (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (hk : 0 < X.arity) (A : AddressedSource D X.history) (hA : CanonicalAppendGeometry A)
    (j : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (clock.profile D ζ color X j) (roundedClockScoreV5 ζ color X A j x) x :=
  roundedClockHasDerivAt_of_atoms D K tag dom X.history hk A hA ζ color j x
    (fun σ => normalizedClockOnlyAtom_hasDerivAt D K tag dom X.history hk ζ color σ A hA j hx) X.test

theorem clockRoundedSlopeRemainder : SKUpper.Marked.ClockRetained.ClockRoundedSlopeRemainderV5 := by
  intro D K tag dom _ ζ color X hk A hA x hx
  exact clockRoundedSlopeRemainder_of_interiorV5 W.K_marked_clock_normalized_finite_control_145c02519286.main
    D K tag dom ζ color X hk A hA (fun j _ h => normalizedClockOnly_hasDerivAt D K tag dom ζ color X hk A hA j h) x hx

theorem clockNormalizedRetainedScores : SKUpper.Marked.ClockNormalizedRetainedScoresV4 :=
  clockRetainedScores_of_roundedV5 clockRoundedRankSectionsV5 clockRoundedSlopeRemainder

theorem fixedBondClockTreeHeat : SKUpper.Marked.CompensatingClockRawTreeHeatV3Statement :=
  clockTreeHeatFromProfilesV4 W.K_marked_clock_normalized_finite_control_145c02519286.main clockNormalizedRetainedScores

theorem compensatingFieldHeat : SKUpper.CompensatedSourceCompensatingFieldHeatStatement :=
  compensatingFieldHeatV3_of_parts compensatingProbeFeatureHeatV4 compensatingClockPotentialHeatV4 fixedBondClockTreeHeat

end SKUpper.Route.MarkedHeat
