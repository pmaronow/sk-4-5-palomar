module
public import UActualRawRemainder
public import UActualRawCubePrice
import all UActualTaylor
import all SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all URawSourceTapeTests
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper SKUpper.Route SKSharp.RawTape
open scoped BigOperators Classical

namespace SKSharp
noncomputable section

open MarkedHeat.ThirdNative
open private actualJet_hasDerivWithinAt from UActualTaylor
open private eqOn_iteratedDerivWithin_of_derivatives source_face_left source_face_right
  from SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
open private SKSharp.RawTape.abs_sourceProbeFeature from URawSourceTapeTests
open private probeTest_singleFork singleForkProbe from SKUpper.Assemblies.III.ActiveRowRawJet

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem actualOneOriginalCubeKernels {D : Trial} (jets : ActualRepeatedSourceJetOn D)
    (A : SourceChoices D) (geo : RealizedSourceChoices D A)
    {p : Level} (packet : singleForkAppendsChoice D p) :
    let H := packet.val.base
    EqOn (iteratedDerivWithin 3 (activePureRow D .oneOriginal p p) (Icc (0:ℝ) 1))
        (fun x => sourceJet A (sourceFace x 0) [0,0,0] (singleProbeFactorsV3 D H)) (Icc 0 1) ∧
    EqOn (iteratedDerivWithin 2 (activeMixedRow D .oneOriginal p p) (Icc (0:ℝ) 1))
        (fun y => sourceJet A (sourceFace 0 y) [0,1,1] (singleProbeFactorsV3 D H)) (Icc 0 1) := by
  let H := packet.val.base
  let F := singleProbeFactorsV3 D H
  let R (moves : List (Fin 2)) (x y : ℝ) := sourceJet A (sourceFace x y) moves F
  have hF : ∀ X ∈ F, 0 < X.arity := by
    intro X hx
    rcases List.mem_singleton.mp hx with rfl
    change 0 < 2
    decide
  have hRow (x y : ℝ) : activeRowValue D .oneOriginal p p x y = R [] x y := by
    rw [activeRowValue,probeTest_singleFork D p p _ _ packet.property.1]
    simp [R,F,H,singleProbeFactorsV3,sourceJet,RawTreeTest.value,originalTestValue,singleForkProbe]
  have hL (moves : List (Fin 2)) (hc : moves.length < 4) (y : ℝ) {x : ℝ}
      (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (fun t => R moves t y)
        (R (moves ++ [0]) x y) (Icc 0 1) x := by
    simpa only [R,source_face_left] using
      actualJet_hasDerivWithinAt jets A geo F hF moves hc (sourceFace y y) 0 x hx
  have hR (moves : List (Fin 2)) (hc : moves.length < 4) (x : ℝ) {y : ℝ}
      (hy : y ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (fun t => R moves x t)
        (R (moves ++ [1]) x y) (Icc 0 1) y := by
    simpa only [R,source_face_right] using
      actualJet_hasDerivWithinAt jets A geo F hF moves hc (sourceFace x x) 1 y hy
  have hZero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hm (y : ℝ) : activeMixedRow D .oneOriginal p p y = R [0] 0 y := by
    unfold activeMixedRow
    rw [show (fun x => activeRowValue D .oneOriginal p p x y) = fun x => R [] x y from funext fun x => hRow x y]
    exact (hL [] (by decide) y hZero).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) 0 hZero)
  constructor
  · apply eqOn_iteratedDerivWithin_of_derivatives (fun n t => R (List.replicate n 0) t 0) 3
      (fun t _ => hRow t 0)
    intro n hn t ht
    rw [List.replicate_succ']
    exact hL _ (by simp only [List.length_replicate]; omega) 0 ht
  · apply eqOn_iteratedDerivWithin_of_derivatives (fun n t => R (0::List.replicate n 1) 0 t) 2
      (fun t _ => hm t)
    intro n hn t ht
    rw [List.replicate_succ']
    exact hR _ (by simp only [List.length_cons,List.length_replicate]; omega) 0 ht

def actualRawCubeConstant (β : ℝ) :=
  rawStepConstant β ^ 3 * (4*Real.exp (2114*β^2)) * (2:ℝ)^6

theorem actualOneOriginalCubeKernels_price {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (heat : ActualSourceAxisDerivativeOn D)
    (htop : freeMeasure D {1} = 0) {p : Level} (hp : prescribedOriginal D p)
    (packet : singleForkAppendsChoice D p) :
    let J := activePureRow D .oneOriginal p p
    let L := activeMixedRow D .oneOriginal p p
    let I := Icc (0:ℝ) 1
    let W := actualRawCubeConstant D.β *
      (2*pairCubePrice D p + 6*∫ z, pairCubePrice D z ∂freeMeasure D)
    ∀ t ∈ I, |iteratedDerivWithin 3 J I t| ≤ W ∧ |iteratedDerivWithin 2 L I t| ≤ W := by
  obtain ⟨A,geo⟩ := sourceRealization_at_time D clock.1.1
  let H := packet.val.base
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0)*sourceProbeFeature D 0 (σ 1)
  let X : RawTreeTest D := ⟨2,H,P⟩
  let Z := baseDecorated X (by change 0 < 2; decide) 1 zero_le_one (fun σ => by
    simp only [P,X,abs_mul,abs_sourceProbeFeature,one_mul,le_refl])
  have hList : [Z].map DecoratedTest.raw = singleProbeFactorsV3 D H := rfl
  have hh := actualOneOriginalCubeKernels (actualRepeatedJet D clock heat) A geo packet
  have hPrice (moves : List (Fin 2)) (hm : moves.length = 3) (ζ : SourceParameters) :
      |sourceJet A ζ moves (singleProbeFactorsV3 D H)| ≤
        actualRawCubeConstant D.β * (2*pairCubePrice D p + 6*∫ z, pairCubePrice D z ∂freeMeasure D) := by
    have hNslots : rankSlots moves = 6 := by
      have hh (cs : List (Fin 2)) : rankSlots cs = 2*cs.length := by
        induction cs with
        | nil => rfl
        | cons c cs ih => simp only [rankSlots, List.length_cons,ih]; omega
      rw [hh,hm]
    have h := actualRawCubeJet_price hN clock heat A geo htop ζ (p := p) (q := p)
      hp.2 hp.2 moves [Z]
      (by simp [hm]) (by simpa [totalPairs,Z,baseDecorated] using hm)
      (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change 2+2*moves.length ≤ 16; rw [hm]; norm_num)
      (by
        intro r Y hY
        rcases List.mem_singleton.mp hY with rfl
        exact pairRankState_single packet.property.1 hp.1.1 hp.1.2)
    dsimp only at h
    rw [hList,hm,hNslots] at h
    simp only [totalCoefficient,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Z,baseDecorated,one_mul,mul_one] at h
    exact h.trans_eq (by unfold actualRawCubeConstant; ring)
  dsimp only
  intro t ht
  obtain ⟨hJ,hL⟩ := hh
  rw [hJ ht,hL ht]
  exact ⟨hPrice [0,0,0] rfl _,hPrice [0,1,1] rfl _⟩

end
end SKSharp
