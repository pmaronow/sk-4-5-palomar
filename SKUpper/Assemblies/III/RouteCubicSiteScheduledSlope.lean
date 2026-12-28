module
public import SKUpper.Assemblies.III.RouteCubicSiteSplitSections
public import SKUpper.Assemblies.III.RouteCubicSiteSlopeTransport
public import SKUpper.Route.RestorationSlopeSmooth
import all SKUpper.Route.RestorationNativeSections
import all SKUpper.Route.RestorationSlopeSmooth
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import all SKUpper.Route.SplitIndependentRankKernel
import all SKUpper.Assemblies.III.RouteCubicSiteJet
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule
open MarkedHeat (ScheduledSplitFactor measurable_scheduledSplitJet)
open RestorationNative (Protection)
open RestorationSlope (SplitTestOn BoundedFactor)
open PrivateForkGeometry (withinMoveSectionTestsV6)
open private RestorationNative.scalar_measurable RestorationNative.rest_measurable
  RestorationNative.moved RestorationNative.joined RestorationNative.old RestorationNative.template
  RestorationNative.firstPair RestorationNative.secondPair
  from SKUpper.Route.RestorationNativeSections
open private RestorationSlope.activeSections_of_raw from SKUpper.Route.RestorationSlopeSmooth
open private measurable_expectedSelfOverlapV6
  from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
open private restoredDefect_abs_le from SKUpper.Route.SplitIndependentRankKernel
open private jetBudget_nonneg from SKUpper.Assemblies.III.RouteCubicSiteJet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem abs_restMoment {D : Trial} (hN : 2 ≤ D.N) {k : ℕ}
    {H : HistoryTree k} (X : ConnectedSummand H) (full : Bool)
    (σ : Fin X.arity → SourceSpin D) : |appendRestMoment X full σ| ≤ 4 := by
  change |restoredDefect D full (pairMeet X.history.original X.first) (σ X.first.1) (σ X.first.2) *
    restoredDefect D full (pairMeet X.history.original X.second) (σ X.second.1) (σ X.second.2)| ≤ _
  rw [abs_mul]
  exact (mul_le_mul (restoredDefect_abs_le hN full _ _ _) (restoredDefect_abs_le hN full _ _ _)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem abs_slopePayoff {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} (hk : k ≤ 4) (A : SourceChoices D)
    (C : ConnectedAppends D k) (left right : Fin k) (protect : Protection k) (full : Bool)
    (u : C.FirstChoice) (v : C.SecondChoice u) :
    |slopePayoff A C left right protect full u v| ≤ 12 * jetBudget D.β 18 1 32 := by
  let X := C.summand u v
  let J := jetBudget D.β 18 1 32
  have hJ : 0 ≤ J := jetBudget_nonneg _ _ _ (by norm_num)
  have size : X.arity ≤ 8 := by
    let U := u.apply C.first
    let V := v.apply (C.second u)
    have hU : U.arity ≤ k + 2 := (Marked.addressedAppend_arity_bounds U).2
    have hV : V.arity ≤ U.arity + 2 := (Marked.addressedAppend_arity_bounds V).2
    change V.arity ≤ 8
    omega
  have cap (fs : List (SplitRawTreeTest D)) (bound : ∀ F ∈ fs, BoundedFactor 32 F)
      (hs : (fs.map SplitRawTreeTest.arity).sum + 2 ≤ 18) : |splitSourceJet A 1 full [1] fs| ≤ J :=
    abs_splitSourceJet_le_of_factors dom A 1 full [1] fs 18 (by norm_num) bound hs
  let R := RestorationSlopeExterior.restFactor (D := D) X full
  have hR : BoundedFactor 32 R := by
    refine ⟨history_arity_pos X.history, fun _ => ?_, fun σ => ?_⟩
    · change |(1:ℝ)| ≤ 32
      norm_num
    · exact (abs_restMoment dom.2.1 X full σ).trans (by norm_num)
  have hS := activeScalarCumulant_abs_le_sixV3 Marked.normalizedRowLawsV3.1
    Marked.trialVarianceTransportV4 dom X left right
  have bound : |RestorationSlopeExterior.factorSlope D A protect 1 full X| ≤ 2 * J := by
    cases protect with
    | none =>
      have h := cap [R] (by simpa using hR) (by
        simp only [R,RestorationSlopeExterior.restFactor,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,add_zero]
        omega)
      apply h.trans
      linarith
    | some P =>
      obtain ⟨q,i,j⟩ := P
      let F := RestorationSlopeExterior.protectedFactor (D := D) X q i j full
      let B := RestorationSlopeExterior.combinedFactor (D := D) X q i j full
      have hF : BoundedFactor 32 F := by
        refine ⟨history_arity_pos X.history, fun _ => ?_, fun σ => ?_⟩
        · change |(1:ℝ)| ≤ 32
          norm_num
        · exact (abs_protectedTest_le_two D q full _ _).trans (by norm_num)
      have hB : BoundedFactor 32 B := by
        refine ⟨history_arity_pos X.history, fun _ => ?_, fun σ => ?_⟩
        · change |(1:ℝ)| ≤ 32
          norm_num
        · change |rawProtectedTest D q full (σ (X.original i)) (σ (X.original j)) *
            appendRestMoment X full σ| ≤ _
          rw [abs_mul]
          exact (mul_le_mul (abs_protectedTest_le_two D q full _ _) (abs_restMoment dom.2.1 X full σ)
            (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hOne := cap [B] (by simpa using hB) (by
        simp only [B,RestorationSlopeExterior.combinedFactor,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,add_zero]
        omega)
      have hTwo := cap [F,R] (by simp [hF,hR]) (by
        simp only [F,R,RestorationSlopeExterior.protectedFactor,RestorationSlopeExterior.restFactor,
          List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        omega)
      exact ((abs_sub _ _).trans (add_le_add hOne hTwo)).trans_eq (by ring)
  rw [slopePayoff_eq_term,RestorationSlopeExterior.term,abs_mul]
  exact (mul_le_mul hS bound (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [J]; ring)

section ScheduledRows

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {A : SourceChoices D} {F : Marked.NativeSchedule.HistoryFamily I k} (J : RowIndex A F)

private abbrev OnOutput := @SplitTestOn J.secondFiber _ J.secondCell.template.arity D J.secondCell.output

private theorem restOutput_measurable (full : Bool) :
    Measurable (fun z : J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D) =>
      appendRestMoment (RestorationNative.moved J z.1) full z.2) := by
  cases full
  · exact RestorationNative.rest_measurable J
  · let G := RestorationNative.template J
    let Ω := J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D)
    have h (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
        Measurable (fun z : Ω => sourceFullOverlap D 1 (z.2 ab.1) (z.2 ab.2) -
          expectedSelfOverlap D (J.secondCell.relevel z.1 (pairMeet G ab))) :=
      ((measurable_of_finite fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
          sourceFullOverlap D 1 (σ ab.1) (σ ab.2)).comp measurable_snd).sub
        ((measurable_expectedSelfOverlapV6 D).comp ((J.secondCell.measured (pairMeet G ab)).comp measurable_fst))
    exact (h (RestorationNative.firstPair J)).mul (h (RestorationNative.secondPair J))

private def restOnOutput (full : Bool) : OnOutput J :=
  ⟨fun _ => 1,fun z => appendRestMoment (RestorationNative.moved J z.1) full z.2,
    measurable_const,restOutput_measurable J full⟩

private def protectedOnOutput (q : Level) (i j : Fin k) (full : Bool) : OnOutput J :=
  ⟨fun _ => 1,fun z => rawProtectedTest D q full (z.2 (RestorationNative.old J i)) (z.2 (RestorationNative.old J j)),
    measurable_const, (measurable_of_finite (fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
      rawProtectedTest D q full (σ (RestorationNative.old J i)) (σ (RestorationNative.old J j)))).comp measurable_snd⟩

private def combinedOnOutput (q : Level) (i j : Fin k) (full : Bool) : OnOutput J :=
  ⟨fun _ => 1,fun z => (protectedOnOutput J q i j full).rest z * (restOnOutput J full).rest z,
    measurable_const,
    (protectedOnOutput J q i j full).rest_borel.mul (restOnOutput J full).rest_borel⟩

set_option backward.isDefEq.respectTransparency true in
private theorem term_measurable_onFiber {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry A) (left right : Fin k)
    (protect : Protection k) (full : Bool) :
    Measurable (fun p : J.secondFiber =>
      RestorationSlopeExterior.term D A left right protect 1 full (RestorationNative.moved J p)) := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  have hs := RestorationNative.scalar_measurable J scalar.admissible scalar.monotone.measurable left right
  let schedule (Q : OnOutput J) : ScheduledSplitFactor D J.secondFiber :=
    ⟨J.secondCell.template.arity,J.secondCell.output,Q⟩
  let R := schedule (restOnOutput J full)
  have hR := measurable_scheduledSplitJet dom A g 1 full [1] [R]
  cases protect with
  | none => exact hs.mul hR
  | some P =>
    obtain ⟨q,i,j⟩ := P
    let Q := schedule (protectedOnOutput J q i j full)
    let C := schedule (combinedOnOutput J q i j full)
    have hC := measurable_scheduledSplitJet dom A g 1 full [1] [C]
    have hTwo := measurable_scheduledSplitJet dom A g 1 full [1] [Q,R]
    exact hs.mul (hC.sub hTwo)

def slopeReadout (g : AllGeometry A) (left right : Fin k) (protect : Protection k) (full : Bool) :
    ScheduledMoveRows.Readout (pipeline A g F) :=
  fun x => slopePayoff A (connectedAt A g F x) left right protect full

private theorem term_eq_of_append (left right : Fin k) (protect : Protection k) (full : Bool)
    {H : HistoryTree k} {U U' : AddressedAppend H} {V : AddressedAppend U.after}
    {V' : AddressedAppend U'.after} (h₁ : U = U') (h₂ : HEq V V') :
    RestorationSlopeExterior.term D A left right protect 1 full (RestorationNative.joined U V) =
      RestorationSlopeExterior.term D A left right protect 1 full (RestorationNative.joined U' V') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

private theorem rawReadout_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry A) (left right : Fin k)
    (protect : Protection k) (full : Bool) :
    Measurable (J.unweightedPayoff g (slopeReadout g left right protect full)) := by
  let f := fun p : J.secondFiber => RestorationSlopeExterior.term D A left right protect 1 full (RestorationNative.moved J p)
  convert J.measurable_canonicalRead f (term_measurable_onFiber J dom g left right protect full) using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change slopePayoff A _ left right protect full _ _ = f p
    rw [slopePayoff_eq_term,← he]
    exact term_eq_of_append (A := A) left right protect full
      (J.row_firstAppend_flatten g p hp.1) (J.row_secondAppend_flatten g p hp.1 hp.2)
  · simp [RowIndex.unweightedPayoff,hz]

theorem slopeSections_scheduled {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry A) (hSize : k ≤ 4)
    (left right : Fin k) (protect : Protection k) (x : I) :
    SlopeSections A (connectedAt A g F x) left right protect := by
  have hM : 0 ≤ 12 * jetBudget D.β 18 1 32 :=
    mul_nonneg (by norm_num) (jetBudget_nonneg _ _ _ (by norm_num))
  have h (full : Bool) := RestorationSlope.activeSections_of_raw g F (slopeReadout g left right protect full)
    (fun J => rawReadout_measurable J dom g left right protect full) hM
    (fun y u v => abs_slopePayoff dom hSize A (connectedAt A g F y) left right protect full u v) x
  exact ⟨fun full => (h full).1,fun full => (h full).2⟩

end ScheduledRows

end SKUpper.Route.CubicSite
