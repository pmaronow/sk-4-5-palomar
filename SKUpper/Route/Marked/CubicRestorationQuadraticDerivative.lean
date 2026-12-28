module
public import SKUpper.Route.Marked.CubicRestorationAxis
public import SKUpper.Route.Marked.CubicRestorationQuadraticValue
public import SKUpper.Route.RestorationSlopeLegacy
public import SKUpper.Assemblies.III.TaylorOverlapTransport
import all SKUpper.Route.RestorationSlopeSmooth
import all SKUpper.Route.Marked.QuadraticRestorationNativeDerivative
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open SKUpper.Route.RestorationNative (Protection)
open SKUpper.Route.RestorationSlope (restFactor protectedFactor combinedFactor factorSlope term readout)
open Marked.NativeSchedule
open PrivateForkGeometry
open private RestorationSlope.factorAxis RestorationSlope.activeSections_of_raw from SKUpper.Route.RestorationSlopeSmooth
open private QuadraticRestoration.connectedAppends_derivative from SKUpper.Route.Marked.QuadraticRestorationNativeDerivative
open private abs_appendRestMoment from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private theorem quadraticFactor_hasDerivWithinAt (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement) {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    {k : ℕ} {H : HistoryTree k} (protect : Protection k) (X : ConnectedSummand H)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => factorSlope D A protect x X)
      (quadraticFactorRestoration D A protect t X) (Icc 0 1) t := by
  let B := 4 * (1 + 2 * endpointWidth D.N)
  have hW : 0 ≤ endpointWidth D.N := Real.rpow_nonneg (Nat.cast_nonneg D.N) _
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hX : 0 < X.arity := Nat.zero_lt_of_lt X.first.1.isLt
  have hr : ∀ σ, |(restFactor (D := D) X).restTest σ| ≤ B :=
    fun σ => (abs_appendRestMoment X σ).trans (by dsimp [B]; linarith)
  have hp (q : Level) (i j : Fin k) (σ : Fin X.arity → SourceSpin D) :
      |(protectedFactor (D := D) X q i j).restTest σ| ≤ B :=
    (rawProtectedTest_abs_le D q false _ _).trans (by dsimp [B]; linarith)
  have hc (q : Level) (i j : Fin k) (σ : Fin X.arity → SourceSpin D) :
      |(combinedFactor (D := D) X q i j).restTest σ| ≤ B := by
    change |rawProtectedTest D q false (σ (X.original i)) (σ (X.original j)) * appendRestMoment X false σ| ≤ B
    rw [abs_mul]
    exact (mul_le_mul (rawProtectedTest_abs_le D q false _ _) (abs_appendRestMoment X σ)
      (abs_nonneg _) (by positivity)).trans (by dsimp [B]; linarith)
  have hscalar : |(1 : ℝ)| ≤ B := by simpa only [abs_one] using hB
  cases protect with
  | none =>
    apply restoredSplitJet_hasDerivWithinAt jets normal dom A hA [1] [restFactor X] hB _ ht
    intro Y hY
    have e := List.mem_singleton.mp hY
    subst Y
    exact ⟨hX, fun _ => hscalar, hr⟩
  | some qij =>
    rcases qij with ⟨q,i,j⟩
    apply (restoredSplitJet_hasDerivWithinAt jets normal dom A hA [1] [combinedFactor X q i j] hB _ ht).sub
      (restoredSplitJet_hasDerivWithinAt jets normal dom A hA [1] [protectedFactor X q i j, restFactor X] hB _ ht)
    · intro Y hY
      have e := List.mem_singleton.mp hY
      subst Y
      exact ⟨hX, fun _ => hscalar, hc q i j⟩
    · intro Y hY
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
      rcases hY with rfl | rfl
      · exact ⟨hX, fun _ => hscalar, hp q i j⟩
      · exact ⟨hX, fun _ => hscalar, hr⟩

theorem scheduledQuadraticSlope_hasDerivWithinAt
    {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (g : AllGeometry A) (F : Marked.NativeSchedule.HistoryFamily I k)
    (left right : Fin k) (test : Protection k) (x : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let C := connectedAt A g F x
    HasDerivWithinAt (fun r => C.integral (readout g left right test r x))
      (C.integral (fun u v => quadraticTermRestoration D A left right test t (C.summand u v))) (Icc 0 1) t := by
  intro C
  let All := connectedAt A g F
  let Θ := (y : I) × (u : (All y).FirstChoice) × (All y).SecondChoice u
  let H (z : Θ) := (All z.1).base
  let X (z : Θ) : ConnectedSummand (H z) := (All z.1).summand z.2.1 z.2.2
  obtain ⟨L,hL,hLe⟩ := RestorationSlope.factorAxis (H := H) dom jets realized g X
    (fun z => (summand_arity (All z.1) z.2.1 z.2.2).2) left right test
  have sections : ActiveConnectedSectionsV3 C (fun r => readout g left right test r x) := by
    intro r hr
    obtain ⟨B,hB,hb⟩ := hL.1 0 (by decide)
    exact RestorationSlope.activeSections_of_raw g F (readout g left right test r)
      (fun J => RestorationSlope.rawReadout_measurable J dom g left right test r) hB
      (fun y u v => by
        change |term D A left right test r (X ⟨y,u,v⟩)| ≤ B
        rw [← hLe r ⟨y,u,v⟩]
        exact hb r hr ⟨y,u,v⟩) x
  obtain ⟨B,hB,hBound⟩ := hL.1 1 le_rfl
  have hPay (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (u : C.FirstChoice) (v : C.SecondChoice u) :
      HasDerivWithinAt (fun y => readout g left right test y x u v)
        (quadraticTermRestoration D A left right test r (C.summand u v)) (Icc 0 1) r ∧
      |quadraticTermRestoration D A left right test r (C.summand u v)| ≤ B := by
    let z : Θ := ⟨x,u,v⟩
    have hnew := (quadraticFactor_hasDerivWithinAt jets normal dom A realized test (C.summand u v) hr).const_mul
      (scalarSourceCumulant D (C.summand u v) left right)
    have hd : HasDerivWithinAt (fun y => readout g left right test y x u v)
        (quadraticTermRestoration D A left right test r (C.summand u v)) (Icc 0 1) r := hnew
    refine ⟨hd,?_⟩
    have hOld : HasDerivWithinAt (fun y => readout g left right test y x u v) (L 1 r z) (Icc 0 1) r := by
      have he (y : ℝ) : L 0 y z = readout g left right test y x u v := hLe y z
      exact (hL.2.1 0 (by decide) r hr z).congr_of_mem (fun y _ => (he y).symm) hr
    rw [← (hOld.derivWithin (uniqueDiffOn_Icc_zero_one r hr)).symm.trans
      (hd.derivWithin (uniqueDiffOn_Icc_zero_one r hr))]
    exact hBound r hr z
  exact (QuadraticRestoration.connectedAppends_derivative C
    (fun r => readout g left right test r x)
    (fun r u v => quadraticTermRestoration D A left right test r (C.summand u v))
    ht hB (fun r hr => (sections r hr).1) (fun r hr => (sections r hr).2) hPay).2.2

end SKUpper.Route.MarkedHeat.CubicRestoration
