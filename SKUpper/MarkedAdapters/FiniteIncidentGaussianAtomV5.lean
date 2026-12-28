module
public import SKUpper.MarkedAdapters.FiniteIncidentAtomHeatV5
import SKUpper.MarkedAdapters.FiniteProfileTreeMeshV3
import SKUpper.MarkedAdapters.RetainedIndependentPairV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def finiteIncidentGaussianAtomV5 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (t : ℝ) : ℝ :=
  let R := (sourceMesh H.original).row (incidentOnlyRow D ζ color t) j
  finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0)
    (fun i => Paper.parisiCDF R.μ (G.level (i+1)))
    (fun i => rowGaussianInput R (G.level (i+1)) (G.level i))
    R.s G.tree (rowBondGaussianInput R) (finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ))

theorem finiteIncidentGaussianAtom_valueV5 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ) (t : ℝ)
    (hR : AdmissibleRow (incidentOnlyRow D ζ color t))
    (hMeet : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i)
        (((sourceMesh H.original).tree H.original j).labels l))
    (hM : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i))) :
    finiteIncidentAtomNumeratorV5 D H ζ color σ j t = finiteIncidentGaussianAtomV5 D H G ζ color σ j t := by
  let M := sourceMesh H.original
  let R := M.row (incidentOnlyRow D ζ color t) j
  let J := M.tree H.original j
  let P := sourceSpinAtomV4 D σ
  have hr : AdmissibleRow R := admissible_rounded _ hR M j
  have hMass (i : ℕ) (hi : i < G.depth) : (R.μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
    roundedProfile_zero_openCellV3 M _ j _ _ (hM i hi)
  have hval : rowTestValue D R G P = rowTestValue D R J P :=
    rowTestValue_eq_of_labelled_meetsV4 D R hr G J P hMeet
  change rootNormalizer R * rowTestValue D R J P = _
  rw [← hval]
  exact rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D R hr G P hMass

theorem finiteIncidentGaussianAtomHeatV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (hMeet : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i)
        (((sourceMesh H.original).tree H.original j).labels l))
    (hM : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i))) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (finiteIncidentGaussianAtomV5 D H G ζ color σ j)
      (finiteIncidentAtomTraceV5 D H ζ color σ j t) (Icc 0 1) t := by
  refine (finiteIncidentAtomHeatV5 D K tag domain H ζ color σ j ht).congr_of_mem ?_ ht
  intro u _
  exact (finiteIncidentGaussianAtom_valueV5 D H G ζ color σ j u
    (PartialVarianceDirection.incident.admissible D K tag domain ζ color u) hMeet hM).symm

end SKUpper.Marked.IncidentSpatial
