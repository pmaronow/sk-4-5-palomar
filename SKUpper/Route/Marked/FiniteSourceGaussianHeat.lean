module
public import SKUpper.MarkedAdapters.FiniteSourceAtomDiagonalV5
public import SKUpper.Route.Marked.ClockWholeProductHeat

@[expose] public section
noncomputable section
open Set FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.Marked.ClockRetained SKUpper.Marked.IncidentSpatial

namespace SKUpper.Route.MarkedHeat

def finiteClockAtomTrace (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ) : ℝ :=
  let M := sourceMesh H.original
  let R := M.row (compensatingOnlyRow D ζ color 1) j
  let base := fun i => rowGaussianInput R (G.level (i+1)) (G.level i)
  let gain := fun i => finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
    (incidentVariance D * (extendedMean D (G.level i) - extendedMean D (G.level (i+1))))
  let L := fun t i => finiteStateGaussianSumMap (base i) (Real.sqrt t • gain i)
  let A := fun i => finiteStateGaussianSumMap (base i) (gain i)
  let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  Neg.neg (clockWholeProductTrace G.tree (rowEnergy R 0 0) a R.s L A (rowBondGaussianInput R)
    (Sum.elim (fun _ => false) (fun _ => true)) P (1-x))

theorem finiteSourceGaussianAtom_hasDerivAt (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (sameMeets : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i)
        (((sourceMesh H.original).tree H.original j).labels l))
    (support : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i))) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let η := sourceAxis ζ color x
    HasDerivAt (profileMoment D H ζ color (sourceSpinAtomV4 D σ) j)
      (finiteIncidentAtomTraceV5 D H η color σ j x + finiteClockAtomTrace D H G η color σ j x) x := by
  intro η
  exact finiteSourceAtomDerivative_of_clockV5 D K tag domain H ζ color σ j hx
    (roundedClockAtom_hasDerivAt D K tag domain η color H σ j G sameMeets support hx).hasDerivWithinAt

end SKUpper.Route.MarkedHeat
