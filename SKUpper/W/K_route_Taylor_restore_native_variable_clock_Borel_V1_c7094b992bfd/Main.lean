module
public import SKUpper.Route.RestorationSlopeExteriorTerms
public import SKUpper.Route.RestorationSlopeExteriorNativeReceiver
public import SKUpper.Route.RestorationSlopeScheduled
public import SKUpper.Route.RestorationSlopeEvaluation
public import SKUpper.W.K_5_6b_fca408fd71e5.Main
import all SKUpper.Route.RestorationNativeSections
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import all SKUpper.W.K_5_6b_fca408fd71e5.Main
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set
open SKUpper.Marked.NativeSchedule

open private SKUpper.Route.RestorationNative.moved SKUpper.Route.RestorationNative.old
  SKUpper.Route.RestorationNative.scalar_measurable SKUpper.Route.RestorationNative.joined
  from SKUpper.Route.RestorationNativeSections
open private SKUpper.Route.measurable_withinMove_on_shape SKUpper.Route.measurable_signedInner_slot
  SKUpper.Route.signedInner from SKUpper.Route.ScheduledSignedOuterSections
open private SKUpper.measurable_expectedSelfOverlapV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
open private SKUpper.clipMean_measurable from SKUpper.W.K_5_6b_fca408fd71e5.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace SKUpper.Route.VCProof

theorem vc_rawProtected (D : Trial) (full : Bool) :
    Measurable (fun z : Level × (SourceSpin D × SourceSpin D) =>
      rawProtectedTest D z.1 full z.2.1 z.2.2) := by
  have hO : Measurable (fun z : Level × (SourceSpin D × SourceSpin D) =>
      if full then sourceFullOverlap D 1 z.2.1 z.2.2 else sourceRestOverlap D z.2.1 z.2.2) :=
    (measurable_of_finite fun a : SourceSpin D × SourceSpin D =>
      if full then sourceFullOverlap D 1 a.1 a.2 else sourceRestOverlap D a.1 a.2).comp measurable_snd
  have hc : Measurable (fun x : ℝ => clip (endpointWidth D.N) x) := by
    unfold clip
    exact measurable_const.max (measurable_const.min measurable_id)
  have hE : Measurable (fun z : Level × (SourceSpin D × SourceSpin D) => expectedSelfOverlap D z.1) :=
    (SKUpper.measurable_expectedSelfOverlapV6 D).comp measurable_fst
  have hA : Measurable (fun z : Level × (SourceSpin D × SourceSpin D) =>
      clip (endpointWidth D.N) ((if full then sourceFullOverlap D 1 z.2.1 z.2.2
        else sourceRestOverlap D z.2.1 z.2.2) - expectedSelfOverlap D z.1)) :=
    hc.comp (hO.sub hE)
  exact hA.sub ((SKUpper.clipMean_measurable D).comp measurable_fst)

abbrev VCOnOutput {D : Trial} {choices : SourceChoices D} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (J : RowIndex choices F) :=
  @SKUpper.Route.RestorationSlope.SplitTestOn J.secondFiber _ J.secondCell.template.arity D
    J.secondCell.output

theorem vc_rest {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F) (full : Bool) :
    Measurable (fun z : J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D) =>
      appendRestMoment (SKUpper.Route.RestorationNative.moved J z.1) full z.2) := by
  let G := J.secondCell.template
  let Ω := J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D)
  have h (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
      Measurable (fun z : Ω => restoredDefect D full
        (J.secondCell.relevel z.1 (pairMeet G.after.original ab)) (z.2 ab.1) (z.2 ab.2)) := by
    cases full
    · change Measurable (fun z : Ω => sourceRestOverlap D (z.2 ab.1) (z.2 ab.2) -
        extendedMean D (J.secondCell.relevel z.1 (pairMeet G.after.original ab)))
      exact ((measurable_of_finite fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
          sourceRestOverlap D (σ ab.1) (σ ab.2)).comp measurable_snd).sub
        ((SKUpper.measurable_extendedMean D).comp
          ((J.secondCell.measured (pairMeet G.after.original ab)).comp measurable_fst))
    · change Measurable (fun z : Ω => sourceFullOverlap D 1 (z.2 ab.1) (z.2 ab.2) -
        expectedSelfOverlap D (J.secondCell.relevel z.1 (pairMeet G.after.original ab)))
      exact ((measurable_of_finite fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
          sourceFullOverlap D 1 (σ ab.1) (σ ab.2)).comp measurable_snd).sub
        ((SKUpper.measurable_expectedSelfOverlapV6 D).comp
          ((J.secondCell.measured (pairMeet G.after.original ab)).comp measurable_fst))
  exact (h (G.keep.spin J.firstCell.template.first, G.keep.spin J.firstCell.template.second)).mul
    (h (G.first, G.second))

theorem vc_prot_meas {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)
    (full : Bool) (i j : Fin k) (c : J.secondFiber → Level) (hc : Measurable c) :
    Measurable (fun z : J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D) =>
      rawProtectedTest D (c z.1) full (z.2 (SKUpper.Route.RestorationNative.old J i))
        (z.2 (SKUpper.Route.RestorationNative.old J j))) := by
  let Ω := J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D)
  have hσ : Measurable (fun z : Ω =>
      (z.2 (SKUpper.Route.RestorationNative.old J i), z.2 (SKUpper.Route.RestorationNative.old J j))) :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  have hO : Measurable (fun z : Ω =>
      if full then sourceFullOverlap D 1 (z.2 (SKUpper.Route.RestorationNative.old J i))
        (z.2 (SKUpper.Route.RestorationNative.old J j)) else
        sourceRestOverlap D (z.2 (SKUpper.Route.RestorationNative.old J i))
          (z.2 (SKUpper.Route.RestorationNative.old J j))) :=
    (measurable_of_finite fun a : SourceSpin D × SourceSpin D =>
      if full then sourceFullOverlap D 1 a.1 a.2 else sourceRestOverlap D a.1 a.2).comp hσ
  have hclock : Measurable (fun z : Ω => c z.1) := hc.comp measurable_fst
  have hE : Measurable (fun z : Ω => expectedSelfOverlap D (c z.1)) :=
    (SKUpper.measurable_expectedSelfOverlapV6 D).comp hclock
  have hclip : Measurable (fun x : ℝ => clip (endpointWidth D.N) x) := by
    unfold clip
    exact measurable_const.max (measurable_const.min measurable_id)
  have hA : Measurable (fun z : Ω => clip (endpointWidth D.N)
      ((if full then
        sourceFullOverlap D 1 (z.2 (SKUpper.Route.RestorationNative.old J i))
          (z.2 (SKUpper.Route.RestorationNative.old J j)) else
        sourceRestOverlap D (z.2 (SKUpper.Route.RestorationNative.old J i))
          (z.2 (SKUpper.Route.RestorationNative.old J j))) - expectedSelfOverlap D (c z.1))) := by
    exact hclip.comp (hO.sub hE)
  change Measurable (fun z : Ω => clip (endpointWidth D.N)
      ((if full then
        sourceFullOverlap D 1 (z.2 (SKUpper.Route.RestorationNative.old J i))
          (z.2 (SKUpper.Route.RestorationNative.old J j)) else
        sourceRestOverlap D (z.2 (SKUpper.Route.RestorationNative.old J i))
          (z.2 (SKUpper.Route.RestorationNative.old J j))) - expectedSelfOverlap D (c z.1)) -
      clipMean D (c z.1))
  exact hA.sub ((SKUpper.clipMean_measurable D).comp hclock)

def vcRest {D : Trial} {choices : SourceChoices D} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (J : RowIndex choices F) (full : Bool) : VCOnOutput J :=
  ⟨fun _ => 1, fun z => appendRestMoment (SKUpper.Route.RestorationNative.moved J z.1) full z.2,
    measurable_const, vc_rest J full⟩

def vcProt {D : Trial} {choices : SourceChoices D} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (J : RowIndex choices F) (c : J.secondFiber → Level)
    (hc : Measurable c) (full : Bool) (i j : Fin k) : VCOnOutput J :=
  ⟨fun _ => 1, fun z => rawProtectedTest D (c z.1) full
      (z.2 (SKUpper.Route.RestorationNative.old J i)) (z.2 (SKUpper.Route.RestorationNative.old J j)),
    measurable_const, vc_prot_meas J full i j c hc⟩

def vcComb {D : Trial} {choices : SourceChoices D} {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} (J : RowIndex choices F) (A P : VCOnOutput J) : VCOnOutput J :=
  ⟨fun _ => 1, fun z => A.rest z * P.rest z, measurable_const, A.rest_borel.mul P.rest_borel⟩

theorem vc_term_fiber {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k} (g : AllGeometry choices)
    (J : RowIndex choices F) (left right : Fin k)
    (sel : Option ((I → Level) × Fin k × Fin k))
    (hsel : ∀ q i j, sel = some (q,i,j) → Measurable q) (t : ℝ) (full : Bool) :
    Measurable (fun p : J.secondFiber =>
      SKUpper.Route.RestorationSlopeExterior.term D choices left right
        (sel.map (fun (q,i,j) => (q p.val.1.val.1,i,j))) t full
        (SKUpper.Route.RestorationNative.moved J p)) := by
  have hι : Measurable (fun p : J.secondFiber => p.val.1.val.1) :=
    measurable_subtype_coe.fst.subtype_coe.fst
  have hpos : 0 < J.secondCell.template.arity := Nat.zero_lt_of_lt J.secondCell.template.first.isLt
  have scalar := SKUpper.PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
    SKUpper.Marked.trialVarianceTransportV4 dom.2.2
  have hs := SKUpper.Route.RestorationNative.scalar_measurable J scalar.admissible
    scalar.monotone.measurable left right
  have hEv (S : VCOnOutput J) : Measurable (fun p : J.secondFiber =>
      SKUpper.Route.RestorationSlope.evaluate (S.test p)
        (choices J.secondCell.template.arity (J.secondCell.output.history p)) 1 full t) :=
    SKUpper.Route.RestorationSlope.evaluate_measurable (I := J.secondFiber)
      (F := J.secondCell.output) dom g S hpos 1 full t
  cases sel with
  | none =>
    change Measurable (fun p : J.secondFiber =>
      SKUpper.Route.RestorationSlopeExterior.term D choices left right none t full
        (SKUpper.Route.RestorationNative.moved J p))
    have he (p : J.secondFiber) :
        SKUpper.Route.RestorationSlopeExterior.factorSlope D choices none t full
            (SKUpper.Route.RestorationNative.moved J p) =
          (incidentVariance D / 2) * SKUpper.Route.RestorationSlope.evaluate ((vcRest J full).test p)
            (choices J.secondCell.template.arity (J.secondCell.output.history p)) 1 full t := by
      rw [SKUpper.Route.RestorationSlopeExterior.factorSlope,
        SKUpper.Route.RestorationSlope.splitJet_one_eq]
      rfl
    simp only [SKUpper.Route.RestorationSlopeExterior.term, he]
    exact hs.mul ((hEv (vcRest J full)).const_mul _)
  | some a =>
    obtain ⟨q, i, j⟩ := a
    have hq : Measurable q := hsel q i j rfl
    have hc : Measurable (fun p : J.secondFiber => q p.val.1.val.1) := hq.comp hι
    change Measurable (fun p : J.secondFiber =>
      SKUpper.Route.RestorationSlopeExterior.term D choices left right
        (some (q p.val.1.val.1, i, j)) t full (SKUpper.Route.RestorationNative.moved J p))
    let A : VCOnOutput J := vcProt J (fun p => q p.val.1.val.1) hc full i j
    let P : VCOnOutput J := vcRest J full
    let B : VCOnOutput J := vcComb J A P
    have hA := hEv A
    have hB := hEv B
    have hP := hEv P
    have hV := SKUpper.Route.RestorationSlope.SplitTestOn.value_measurable dom P t
    have hW := SKUpper.Route.RestorationSlope.SplitTestOn.value_measurable dom A t
    have he (p : J.secondFiber) :
        SKUpper.Route.RestorationSlopeExterior.factorSlope D choices
          (some (q p.val.1.val.1, i, j)) t full (SKUpper.Route.RestorationNative.moved J p) =
          (incidentVariance D / 2) * SKUpper.Route.RestorationSlope.evaluate (B.test p)
              (choices J.secondCell.template.arity (J.secondCell.output.history p)) 1 full t -
            (incidentVariance D / 2) *
              ((P.test p).value t * SKUpper.Route.RestorationSlope.evaluate (A.test p)
                  (choices J.secondCell.template.arity (J.secondCell.output.history p)) 1 full t +
                (A.test p).value t * SKUpper.Route.RestorationSlope.evaluate (P.test p)
                  (choices J.secondCell.template.arity (J.secondCell.output.history p)) 1 full t) := by
      rw [SKUpper.Route.RestorationSlopeExterior.factorSlope,
        SKUpper.Route.RestorationSlope.splitJet_one_eq, SKUpper.Route.RestorationSlope.splitJet_two_eq]
      rfl
    simp only [SKUpper.Route.RestorationSlopeExterior.term, he]
    exact hs.mul ((hB.const_mul _).sub (((hV.mul hA).add (hW.mul hP)).const_mul _))

theorem vc_term_eq_of_append {D : Trial} {choices : SourceChoices D} {k : ℕ}
    (left right : Fin k) (protect : SKUpper.Route.RestorationNative.Protection k)
    (t : ℝ) (full : Bool) {H : HistoryTree k} {A A' : AddressedAppend H}
    {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    SKUpper.Route.RestorationSlopeExterior.term D choices left right protect t full
        (SKUpper.Route.RestorationNative.joined A B) =
      SKUpper.Route.RestorationSlopeExterior.term D choices left right protect t full
        (SKUpper.Route.RestorationNative.joined A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

def vcReadout {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k}
    (g : AllGeometry choices) (left right : Fin k)
    (sel : Option ((I → Level) × Fin k × Fin k)) (t : ℝ) (full : Bool) :
    SKUpper.Route.ScheduledMoveRows.Readout (pipeline choices g F) :=
  fun x u v => SKUpper.Route.RestorationSlopeExterior.term D choices left right
    (sel.map (fun (q,i,j) => (q x,i,j))) t full ((connectedAt choices g F x).summand u v)

theorem vc_rawReadout {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} {F : HistoryFamily I k} (g : AllGeometry choices)
    (left right : Fin k) (sel : Option ((I → Level) × Fin k × Fin k))
    (hsel : ∀ q i j, sel = some (q,i,j) → Measurable q) (t : ℝ) (full : Bool)
    (J : RowIndex choices F) :
    Measurable (J.unweightedPayoff g (vcReadout g left right sel t full)) := by
  have hfib := vc_term_fiber dom g J left right sel hsel t full
  convert J.measurable_canonicalRead _ hfib using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change _ = SKUpper.Route.RestorationSlopeExterior.term D choices left right
      (sel.map (fun (q,i,j) => (q p.val.1.val.1,i,j))) t full
        (SKUpper.Route.RestorationNative.moved J p)
    rw [← he]
    exact vc_term_eq_of_append left right _ t full (J.row_firstAppend_flatten g p hp.1)
      (J.row_secondAppend_flatten g p hp.1 hp.2)
  · simp [RowIndex.unweightedPayoff, hz]

theorem vc_main : SKUpper.Route.RestorationSlopeExterior.NativeIntegralMeasurableStatement := by
  unfold SKUpper.Route.RestorationSlopeExterior.NativeIntegralMeasurableStatement
  intro I _ k D K tag dom A g F left right sel hsel t full
  have hm : ∀ J : RowIndex A F,
      Measurable (J.unweightedPayoff g (vcReadout g left right sel t full)) :=
    fun J => vc_rawReadout dom g left right sel hsel t full J
  exact SKUpper.Route.measurable_withinMove_on_shape D F.scheduledSkeleton
    (Nat.zero_lt_of_lt left.isLt)
    (SKUpper.Route.signedInner g F (vcReadout g left right sel t full))
    (SKUpper.Route.measurable_signedInner_slot g F (vcReadout g left right sel t full) hm)

end SKUpper.Route.VCProof

public theorem SKUpper.W.K_route_Taylor_restore_native_variable_clock_Borel_V1_c7094b992bfd.main :
    SKUpper.Route.RestorationSlopeExterior.NativeIntegralMeasurableStatement := by
  exact SKUpper.Route.VCProof.vc_main

end
