module
public import UPhysicalSourceEndpoint
public import SKUpper.W.K_III_2_3_scalar_b8f4401cb671.Main
import all SKUpper.W.K_III_2_3_scalar_b8f4401cb671.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper FourPapersCommon
open scoped Classical

namespace SKSharp
noncomputable section

open private probeIndex clock_of_geometry scalarRow scalarRow_admissible zero_face
  scalar_potential_transport forkSigns raw_fork_scalar scalar_fork_Gamma probe_bond_zero from
  SKUpper.W.K_III_2_3_scalar_b8f4401cb671.Main

theorem actualSingleScalarEndpoint (D : Trial) (clock : VarianceClockGeometry D)
    (p : Level) (hp : p < 1) :
    activePureRow D .oneOriginal p p 0 = imageGamma D (varianceMap D p) := by
  let R := twoProbeRow D (sourceFace 0 0)
  let i := probeIndex D
  have hR : AdmissibleRow R := (rows_of_clockGeometry D clock).1 _
  obtain ⟨hd, τ, hτ, hclock⟩ := clock_of_geometry D clock
  let β := Real.sqrt (scalarSpeed D)
  have hβ : 0 < β := Real.sqrt_pos.mpr hd
  let S := scalarRow R i
  have hS : AdmissibleRow S := scalarRow_admissible hR i
  have hS_clock (j : Fin 1) (r : Level) : S.clock j r = β ^ 2 * (τ r : ℝ) := by
    change R.clock i r = _
    rw [show β ^ 2 = scalarSpeed D from Real.sq_sqrt hd.le, ← hclock]
    simp [R,i,probeIndex,twoProbeRow,zero_face]
  have hS_U := fun r x => scalar_potential_transport S hS D.floorRange τ β hβ hS_clock r x
  have hk := Marked.normalizedRowLawsV3.1
  have hpath := rowPathComposition_of_rowLimit
    (Marked.physicalNormalizationV3 Marked.trialVarianceTransportV4).1
  have hQ : (fun r => τ r) = varianceMap D := funext hτ
  change (∫ z, forkSigns i z ∂rawLaw R (singleForkSchedule p) singleForkTree) =
    imageGamma D (varianceMap D p)
  rw [raw_fork_scalar Marked.rowPotentialJointContinuity hk R hR i p (probe_bond_zero D),
    scalar_fork_Gamma hk hpath S hS τ β hβ hS_U hS_clock p hp]
  change FRSB.Gamma β (D.profile.val.map (fun r => τ r)) (τ p) =
    FRSB.Gamma β (D.profile.val.map (varianceMap D)) (varianceMap D p)
  rw [hQ, hτ]

end
end SKSharp
