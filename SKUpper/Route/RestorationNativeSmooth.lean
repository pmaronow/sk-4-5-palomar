module
public import SKUpper.Route.RestorationNativeConsumer
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import SKUpper.Route.Marked.SourceHeatHandoff
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set SKUpper.Marked
open scoped Topology

namespace SKUpper.Route.RestorationNative
open Marked.NativeSchedule (AllGeometry history_arity_pos)

open private quadraticRestAxes weightedConnected_contDiffOn
  from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
open private summand_arity rawProtectedTest_bound
  from SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem activeQuadraticSmooth_of_native
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (dom : sourceTestDomain D K tag)
    (mark : MarkedTest) (p q : Level) (originals : activeOriginalDomain D mark p q) :
    ContDiffOn ℝ 2 (activeQuadratic D mark p q) (Icc 0 1) := by
  obtain ⟨source,realized,_⟩ := realizedRankFamilyV4 D K tag dom
  let g : AllGeometry source := fun k H => (realized k H (history_arity_pos H)).1
  have bound {k : ℕ} (C : ConnectedAppends D k) (l r : Fin k)
      (u : C.FirstChoice) (v : C.SecondChoice u) :
      |scalarSourceCumulant D (C.summand u v) l r| ≤ 6 :=
    activeScalarCumulant_abs_le_sixV3 normalizedRowLawsV3.1 trialVarianceTransportV4
      dom _ l r
  cases mark with
  | oneOriginal =>
    have hp : p ∈ physicalInterior := originals.1
    let packet := singleForkScheduledChoice source g ⟨p,hp⟩
    let C := packet.val
    let X (w : (u : C.FirstChoice) × C.SecondChoice u) := C.summand w.1 w.2
    obtain ⟨F,_,hF,_,hFe,_⟩ := quadraticRestAxes jets rawNormalizationV4 dom realized X
      (fun w => (summand_arity C w.1 w.2).2) (fun _ _ => 1) (B := 1) le_rfl (fun _ _ => by norm_num)
    have data : ActiveConnectedSectionsV3 C (fun t u v =>
        scalarSourceCumulant D (C.summand u v) 0 1 * F 0 t ⟨u,v⟩) := by
      simpa only [hFe, X, activeQuadraticRestMomentV3] using singleForkSections dom g ⟨p,hp⟩
    have h := weightedConnected_contDiffOn C (by decide) false 0 1 hF (bound C 0 1) data
    have native : ContDiffOn ℝ 2 (oneOriginalSelectedQuadratic C) (Icc 0 1) := by
      have h' : ContDiffOn ℝ (↑(2 : ℕ)) (oneOriginalSelectedQuadratic C) (Icc 0 1) :=
        h.congr (fun t _ => by simp only [oneOriginalSelectedQuadratic, connectedQuadraticWith, hFe, X])
      simpa only [Nat.cast_ofNat] using h'
    exact native.congr (fun t _ => (singleQuadratic_eq_active dom hp packet t).symm)
  | protectedPair =>
    change orderedOriginals D p q at originals
    let packet := scheduledProtectedEndpointPacket g originals
    let C := packet.val
    let X (w : (u : C.FirstChoice) × C.SecondChoice u) := C.summand w.1 w.2
    let P (w : (u : C.FirstChoice) × C.SecondChoice u) : SourceTest D (X w).arity :=
      fun σ => rawProtectedTest D q false (σ ((X w).original 2)) (σ ((X w).original 3))
    let B := 1 + (endpointWidth D.N + |clipMean D q|)
    have hB : 1 ≤ B := le_add_of_nonneg_right (by unfold endpointWidth; positivity)
    obtain ⟨_,G,_,hG,_,hGe⟩ := quadraticRestAxes jets rawNormalizationV4 dom realized X
      (fun w => (summand_arity C w.1 w.2).2) P hB (fun w σ =>
        (rawProtectedTest_bound D q _ _).trans (by dsimp [B]; linarith))
    have data : ActiveConnectedSectionsV3 C (fun t u v =>
        scalarSourceCumulant D (C.summand u v) 0 1 * G 0 t ⟨u,v⟩) := by
      simpa only [hGe, X, P, activeQuadraticRestMomentV3] using protectedSections dom g originals
    have h := weightedConnected_contDiffOn C (by decide) true 0 1 hG (bound C 0 1) data
    have native : ContDiffOn ℝ 2 (protectedPacketRestQuadraticV5 D q C) (Icc 0 1) := by
      have h' : ContDiffOn ℝ (↑(2 : ℕ)) (protectedPacketRestQuadraticV5 D q C) (Icc 0 1) :=
        h.congr (fun t _ => by simp only [protectedPacketRestQuadraticV5, connectedQuadraticWith, hGe, X, P])
      simpa only [Nat.cast_ofNat] using h'
    exact native.congr (fun t _ => (RestEndpoint.restQuadratic_eq_active dom.2.2 originals packet t).symm)

theorem activeCoefficientSmoothness_of_native
    (split : ActiveCubicSplitAxesSmoothV3Statement) (rest : ActiveRestorationAxisSmoothV3Statement) :
    ActiveCoefficientSmoothnessStatement := by
  intro D K tag dom mark p q originals
  refine ⟨activeQuadraticSmooth_of_native MarkedHeat.repeatedSourceJet D K tag dom mark p q originals,?_⟩
  obtain ⟨hPure,hMixed⟩ := split D K tag dom mark p q originals
  simpa only [activeCubic] using
    (contDiffOn_const.mul ((hPure.div_const (6 : ℝ)).sub (hMixed.div_const (2 : ℝ)))).sub
      (rest D K tag dom mark p q originals)

theorem activeCoefficientRegularity_of_native
    (split : ActiveCubicSplitAxesSmoothV3Statement) (rest : ActiveRestorationAxisSmoothV3Statement) :
    ActiveCoefficientRegularityStatement :=
  activeCoefficientRegularity_of_parts (activeCoefficientSmoothness_of_native split rest)
    activeQuadraticRestorationDerivative

end SKUpper.Route.RestorationNative
