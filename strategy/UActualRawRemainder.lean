module
public import UActualOneCorner
public import UActualPhysicalCorner
public import UActualFiniteHeat
import all SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main
import all SKUpper.Assemblies.III.ActiveRowCoefficientRestoration
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory FourPapersCommon SKUpper SKUpper.Marked
open scoped Topology

namespace SKSharp
noncomputable section

open private taylor_two_expansion from SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main
open private quadratic_restore_endpoint from SKUpper.Assemblies.III.ActiveRowCoefficientRestoration

def roughSingleForkRemainder (D : Trial) (p : Level) : ℝ :=
  let I := Icc (0:ℝ) 1
  let J := activePureRow D .oneOriginal p p
  let L := activeMixedRow D .oneOriginal p p
  activeQuadratic D .oneOriginal p p 0 - activeQuadratic D .oneOriginal p p 1 +
    (∫ t in (0:ℝ)..1, (1-t)^2/2*iteratedDerivWithin 3 J I t) -
    ∫ t in (0:ℝ)..1, (1-t)*iteratedDerivWithin 2 L I t

theorem actualSingleForkRoughExpansion (D : Trial) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (p : Level) (hp : prescribedOriginal D p) :
    expectedSelfOverlap D p-imageGamma D (varianceMap D p) =
      activeQuadratic D .oneOriginal p p 1 + roughSingleForkRemainder D p := by
  let I := Icc (0:ℝ) 1
  let J := activePureRow D .oneOriginal p p
  let L := activeMixedRow D .oneOriginal p p
  have raw := actualCompensatedSourceDerivative D hN clock
  have jets := actualRepeatedJet D clock raw
  obtain ⟨A,hA⟩ := sourceRealization_at_time D clock.1.1
  obtain h := actualPureTaylor Marked.prescribedHistoryExistenceV2 D jets A hA .oneOriginal p p hp
  obtain ⟨hJ,hL,hL0,_⟩ := h
  have hJ' : ContDiffOn ℝ 3 J I := hJ.of_le (by norm_num)
  have hL' : ContDiffOn ℝ 2 L I := hL.of_le (by norm_num)
  have tJ := taylor_two_expansion J hJ'
  have tL := quadratic_restore_endpoint L hL'
  have hc := actualOneOriginalConnectedQuadraticCorner clock raw (q := p) hp
  have hJ0 : J 0 = imageGamma D (varianceMap D p) :=
    actualSingleScalarEndpoint D clock p hp.1.2
  have hJ1 : J 1 = expectedSelfOverlap D p := actualSinglePurePhysical hN clock p
  have hL1 : L 1 = 0 := actualSingleMixedPhysical hN clock jets clock.1.2 p hp
  change L 0 = iteratedDerivWithin 1 J I 0 at hL0
  simp only [activeRowPrefactor,one_mul] at hc
  change iteratedDerivWithin 2 J I 0 / 2 - derivWithin L I 0 =
    activeQuadratic D .oneOriginal p p 0 at hc
  unfold roughSingleForkRemainder
  unfold quadraticRestoration at tL
  rw [← hJ1,← hJ0]
  change J 1 - J 0 = activeQuadratic D .oneOriginal p p 1 +
    (activeQuadratic D .oneOriginal p p 0-activeQuadratic D .oneOriginal p p 1+
      (∫ t in (0:ℝ)..1, (1-t)^2/2*iteratedDerivWithin 3 J I t)-
        ∫ t in (0:ℝ)..1, (1-t)*iteratedDerivWithin 2 L I t)
  linarith only [tJ,tL,hc,hL0,hL1]

end
end SKSharp
