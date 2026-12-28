module
public import SX.Mid.Statements.Trial
public import UActualNearGeometry
public import UNearMaskReceipts
public import UReleaseCurvature
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.Assemblies.III.SingleForkNearCurvatureV2

namespace SKSharp.Mid.Proofs

open SKUpper

private theorem time_of_middle {β : ℝ} (K : Constants β) (D : Trial)
    (hStand : Standing K D.N) (hWin : D.ρ ∈ Set.Icc (middleStart D.N K.cutoff) (stableStart D.N)) :
    hardStart D.N ≤ D.ρ ∧ D.ρ ≤ stableStart D.N ∧ D.ρ ≤ 1/2 := by
  obtain ⟨_, _, _, hHM, _, hSH, _⟩ := hStand
  have h1 : middleStart D.N K.cutoff ≤ D.ρ := hWin.1
  have h2 : D.ρ ≤ stableStart D.N := hWin.2
  exact ⟨hHM.le.trans h1, h2, h2.trans hSH⟩

public theorem Physical : SKSharp.MidPhysicalStatement := by
  unfold SKSharp.MidPhysicalStatement
  intro β hβ K
  obtain ⟨Creg, hCreg, geom⟩ := SKSharp.actualNearGeometry SKSharp.actualCurvature hβ K
  refine ⟨Creg, hCreg, ?_⟩
  intro D hDB hFive
  have hN : 2 ≤ D.N := (id hFive).2.1
  obtain ⟨hStand, hWin, hMid⟩ := (id hFive).2.2
  obtain ⟨hfloor, _⟩ := hMid
  have hClk : VarianceClockGeometry D ∧ VarianceClockMassTransport D :=
    SKUpper.Marked.trialVarianceTransportV4 D _ .middle hFive
  obtain ⟨clock, mass⟩ := hClk
  have hSlope : SKUpper.PenalizedSlopeSupportSlopeStatement :=
    SKUpper.Marked.trialPenalizedSlopeV4.1
  have hMoment : MomentTrial D :=
    SKUpper.singleForkMomentTrial_of_penalizedSlope hSlope D _ .middle
      (fun h => TrialClass.noConfusion h) hFive
  have hAtom : ∀ q : SKUpper.Level, freeMeasure D {q} = 0 :=
    fun q => SKSharp.actualFree_atomless clock mass q
  have hGeom := geom D hDB hN clock mass hAtom
  exact ⟨time_of_middle _ D hStand hWin, hfloor, clock, mass, hMoment,
    fun i => (hGeom i).1⟩

end SKSharp.Mid.Proofs
