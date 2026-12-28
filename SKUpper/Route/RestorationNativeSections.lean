module
public import SKUpper.Route.ScheduledSignedOuterSections
public import SKUpper.Route.PricedProtectedSiteEndpoint
public import SKUpper.Assemblies.III.RouteSingleForkSelectedBinding
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import SKUpper.Marked.RankedSchedule
import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Route.ScheduledSignedSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
namespace SKUpper.Route.RestorationNative
open Marked
open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6 withinMoveRankedIntegrableV6_of_bounded_sections)

open private SKUpper.Route.measurable_signedInner_slot signedInner measurable_withinMove_on_shape
  from SKUpper.Route.ScheduledSignedOuterSections
open private SKUpper.Route.rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections
open private appendRestMoment_bound rawProtectedTest_bound
  from SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Protection (k : ℕ) := Option (Level × Fin k × Fin k)

def probeTest (D : Trial) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (protect : Protection k) : Option (SourceTest D X.arity) :=
  protect.map fun (q,i,j) σ => rawProtectedTest D q false (σ (X.original i)) (σ (X.original j))

def term (D : Trial) {k : ℕ} {H : HistoryTree k} (left right : Fin k)
    (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X left right * activeQuadraticRestMomentV3 X (probeTest D X protect) t

section Schedule

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k}

def readout (g : AllGeometry choices) (left right : Fin k) (protect : Protection k) (t : ℝ) :
    ScheduledMoveRows.Readout (pipeline choices g F) :=
  fun x u v => term D left right protect t ((connectedAt choices g F x).summand u v)

variable (J : RowIndex choices F)

private abbrev template := J.secondCell.template.after.original
private abbrev old := J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin
private abbrev firstPair := (J.secondCell.template.keep.spin J.firstCell.template.first,
  J.secondCell.template.keep.spin J.firstCell.template.second)
private abbrev secondPair := (J.secondCell.template.first,J.secondCell.template.second)

private def joined {H : HistoryTree k} (A : AddressedAppend H) (B : AddressedAppend A.after) :
    ConnectedSummand H :=
  ⟨B.arity,B.after,B.keep.spin ∘ A.keep.spin,
    (B.keep.spin A.first,B.keep.spin A.second),(B.first,B.second)⟩

private abbrev moved (p : J.secondFiber) :=
  joined (J.firstCell.append p.val.1) (J.secondCell.append p)

private abbrev times (p : J.secondFiber) (j : ℕ) := J.secondCell.relevel p ((template J).level j)

private theorem scalar_measurable (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (left right : Fin k) :
    Measurable (fun p : J.secondFiber => scalarSourceCumulant D (moved J p) left right) := by
  let G := template J
  let pairs : Fin 3 → Fin J.secondCell.template.arity × Fin J.secondCell.template.arity :=
    fun i => if i = 0 then (old J left, old J right)
      else if i = 1 then firstPair J else secondPair J
  have hm := measurable_reservedScalarCumulantOnScheduleV5 D scalar variance G.tree
    (times J) (fun n => J.secondCell.measured (G.level n))
    (fun i => (G.labels (pairs i).1,G.labels (pairs i).2))
  convert hm using 1
  funext p
  rw [scalarSourceCumulant_eq_scheduleV5]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem rawMoment_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (t : ℝ)
    (P : J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D) → ℝ)
    (hP : Measurable P) :
    Measurable (fun p : J.secondFiber =>
      originalTestValue D (sourceFace 0 t) (moved J p).history.original (fun σ => P (p,σ))) := by
  let G := template J
  let ζ := sourceFace 0 t
  let R := twoProbeRow D ζ
  let hR := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 ζ
  let κ := J.secondCell.output.recordKernel R hR
  let _ : IsMarkovKernel κ := ⟨fun p => by
    change IsProbabilityMeasure (J.secondCell.output.recordKernel R hR p)
    rw [HistoryFamily.recordKernel_apply]
    let W := (J.secondCell.output.history p).original
    exact (rawNormalizationV4 D K tag dom.2.1 dom.2.2 ζ).2
      W.depth W.level W.tree W.schedule.2.1 W.schedule.1 W.schedule.2.2⟩
  let read (z : RawSample ((D.N-1)+2) G.tree) (i : Fin J.secondCell.template.arity) : SourceSpin D :=
    spinAt (G.labels i) z.2
  have hr : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hInt : Measurable (fun p : J.secondFiber => ∫ z, P (p,read z) ∂κ p) :=
    (hP.comp (measurable_fst.prodMk (hr.comp measurable_snd))).stronglyMeasurable.integral_kernel_prod_right'.measurable
  exact hInt

private theorem rest_measurable :
    Measurable (fun z : J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D) =>
      appendRestMoment (moved J z.1) false z.2) := by
  let G := template J
  let Ω := J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D)
  have h (ab : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
      Measurable (fun z : Ω => sourceRestOverlap D (z.2 ab.1) (z.2 ab.2) -
        extendedMean D (J.secondCell.relevel z.1 (pairMeet G ab))) :=
    ((measurable_of_finite fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
        sourceRestOverlap D (σ ab.1) (σ ab.2)).comp measurable_snd).sub
      ((measurable_extendedMean D).comp ((J.secondCell.measured (pairMeet G ab)).comp measurable_fst))
  exact (h (firstPair J)).mul (h (secondPair J))

private theorem term_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (left right : Fin k) (protect : Protection k) (t : ℝ) :
    Measurable (fun p : J.secondFiber => term D left right protect t (moved J p)) := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance trialVarianceTransportV4 dom.2.2
  let Ω := J.secondFiber × (Fin J.secondCell.template.arity → SourceSpin D)
  let P (z : Ω) := appendRestMoment (moved J z.1) false z.2
  have hp : Measurable P := rest_measurable J
  have hm := rawMoment_measurable J dom t P hp
  have hs := scalar_measurable J scalar.admissible scalar.monotone.measurable left right
  cases protect with
  | none => exact hs.mul hm
  | some a =>
    obtain ⟨q,i,j⟩ := a
    let C (z : Ω) := rawProtectedTest D q false (z.2 (old J i)) (z.2 (old J j))
    have hc : Measurable C := (measurable_of_finite fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
      rawProtectedTest D q false (σ (old J i)) (σ (old J j))).comp measurable_snd
    exact hs.mul ((rawMoment_measurable J dom t (fun z => C z * P z) (hc.mul hp)).sub
      ((rawMoment_measurable J dom t C hc).mul hm))

private theorem term_eq_of_append (left right : Fin k) (protect : Protection k) (t : ℝ)
    {H : HistoryTree k} {A A' : AddressedAppend H} {B : AddressedAppend A.after}
    {B' : AddressedAppend A'.after} (h₁ : A = A') (h₂ : HEq B B') :
    term D left right protect t (joined A B) = term D left right protect t (joined A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem rawReadout_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry choices) (left right : Fin k)
    (protect : Protection k) (t : ℝ) :
    Measurable (J.unweightedPayoff g (readout g left right protect t)) := by
  let f := fun p : J.secondFiber => term D left right protect t (moved J p)
  convert J.measurable_canonicalRead f (term_measurable J dom left right protect t) using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change _ = f p
    rw [← he]
    exact term_eq_of_append left right protect t
      (J.row_firstAppend_flatten g p hp.1) (J.row_secondAppend_flatten g p hp.1 hp.2)
  · simp [RowIndex.unweightedPayoff, hz]

end Schedule

private theorem expectation_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k)
    (t : ℝ) {P : SourceTest D k} {B : ℝ} (bound : ∀ σ, |P σ| ≤ B) :
    |originalTestValue D (sourceFace 0 t) G P| ≤ B := by
  let _ : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 t)) G.level G.tree) :=
    (rawNormalizationV4 D K tag dom.2.1 dom.2.2 (sourceFace 0 t)).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  simpa only [originalTestValue, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all
      (rawLaw (twoProbeRow D (sourceFace 0 t)) G.level G.tree)
      (fun z => show ‖P (fun i => spinAt (G.labels i) z.2)‖ ≤ B from
        (Real.norm_eq_abs _).symm ▸ bound _))

private def cap (D : Trial) {k : ℕ} (protect : Protection k) : ℝ :=
  match protect with
  | none => 24
  | some (q,_,_) => 48 * (endpointWidth D.N + |clipMean D q|)

private theorem cap_nonneg (D : Trial) {k : ℕ} (protect : Protection k) : 0 ≤ cap D protect := by
  cases protect with
  | none => norm_num [cap]
  | some p =>
    obtain ⟨q,i,j⟩ := p
    dsimp [cap, endpointWidth]
    positivity

private theorem term_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k} (left right : Fin k)
    (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) :
    |term D left right protect t X| ≤ cap D protect := by
  have scalar := activeScalarCumulant_abs_le_sixV3 normalizedRowLawsV3.1 trialVarianceTransportV4
    dom X left right
  let G := X.history.original
  let P : SourceTest D X.arity := appendRestMoment X false
  have hp : |originalTestValue D (sourceFace 0 t) G P| ≤ 4 :=
    expectation_abs_le dom G t (appendRestMoment_bound X)
  cases protect with
  | none =>
    change |scalarSourceCumulant D X left right * originalTestValue D (sourceFace 0 t) G P| ≤ 24
    rw [abs_mul]
    exact (mul_le_mul scalar hp (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  | some p =>
    obtain ⟨q,i,j⟩ := p
    let F : SourceTest D X.arity := fun σ => rawProtectedTest D q false (σ (X.original i)) (σ (X.original j))
    let M := endpointWidth D.N + |clipMean D q|
    have hM : 0 ≤ M := by dsimp [M,endpointWidth]; positivity
    have hF : ∀ σ, |F σ| ≤ M := fun σ => rawProtectedTest_bound D q _ _
    have hC : |restCovarianceAt X.history F P t| ≤ 8 * M := by
      have hb := expectation_abs_le dom G t (P := fun σ => F σ * P σ)
        (fun σ => by
          rw [abs_mul]
          exact mul_le_mul (hF σ) (appendRestMoment_bound X σ) (abs_nonneg _) hM)
      have h := expectation_abs_le dom G t hF
      have hp' : |originalTestValue D (sourceFace 0 t) G F *
          originalTestValue D (sourceFace 0 t) G P| ≤ M * 4 := by
        rw [abs_mul]
        exact mul_le_mul h hp (abs_nonneg _) hM
      unfold restCovarianceAt
      change |originalTestValue D (sourceFace 0 t) G (fun σ => F σ * P σ) -
        originalTestValue D (sourceFace 0 t) G F * originalTestValue D (sourceFace 0 t) G P| ≤ _
      exact (abs_sub _ _).trans ((add_le_add hb hp').trans_eq (by ring))
    change |scalarSourceCumulant D X left right * restCovarianceAt X.history F P t| ≤ 48 * M
    rw [abs_mul]
    exact (mul_le_mul scalar hC (abs_nonneg _) (by norm_num)).trans_eq (by ring)

section Sections

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k}

theorem activeSections {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry choices) (left right : Fin k)
    (protect : Protection k) (x : I) :
    ActiveConnectedSectionsV3 (connectedAt choices g F x)
      (fun t => readout g left right protect t x) := by
  intro t _
  let f := readout (F := F) g left right protect t
  have hm (J : RowIndex choices F) : Measurable (J.unweightedPayoff g f) :=
    rawReadout_measurable J dom g left right protect t
  have hM : 0 ≤ cap D protect := cap_nonneg D protect
  have hb (y : I) (u : _) (v : _) : |f y u v| ≤ cap D protect := term_abs_le dom left right protect t _
  constructor
  · intro u
    exact withinMoveRankedIntegrableV6_of_bounded_sections _ hM (hb x u)
      (scheduledSignedFixedFirstSections_of_rawRows g F f hm x u)
  · let inner := signedInner g F f x
    have hPair : Measurable (fun w : ℝ × ℝ => (x,w)) := measurable_const.prodMk measurable_id
    have hs (l : MoveSlot (F.history x).vertices k) :
        Measurable (fun w => inner (l.sample w)) := by
      simpa only [Function.comp_def, inner] using (measurable_signedInner_slot g F f hm l).comp hPair
    have hBorel := fusionUnitMoveMeasurable_of_slotMeasurable (D := D) (F.history x) inner hs
    let B := (4 * ((k+2 : ℕ) : ℝ)^2 + 2 * ((k+2 : ℕ) : ℝ) + 1) * cap D protect
    apply withinMoveRankedIntegrableV6_of_bounded_sections (F.history x) (B := B)
      (by unfold B; positivity) _ (rankedSections_of_borel (F.history x) inner hBorel)
    intro u
    let U := u.apply ((pipeline choices g F).first x)
    have h := reservedWithinMoveIntegral_abs_leV4 (D := D) U.after
      (Nat.zero_lt_of_lt U.first.isLt) (f x u) hM (fun v _ => hb x u v)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hM)
    have ha : (U.arity : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    gcongr

theorem integral_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry choices) (left right : Fin k)
    (protect : Protection k) (t : ℝ) :
    Measurable (fun x => (connectedAt choices g F x).integral (readout g left right protect t x)) := by
  let f := readout (F := F) g left right protect t
  have hm (J : RowIndex choices F) : Measurable (J.unweightedPayoff g f) :=
    rawReadout_measurable J dom g left right protect t
  exact measurable_withinMove_on_shape D F.scheduledSkeleton (Nat.zero_lt_of_lt left.isLt)
    (signedInner g F f) (measurable_signedInner_slot g F f hm)

end Sections

theorem singleForkSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (p : SingleForkExterior) :
    let C := (singleForkScheduledChoice choices g p).val
    ActiveConnectedSectionsV3 C (fun t u v =>
      let X := C.summand u v
      scalarSourceCumulant D X 0 1 * activeQuadraticRestMomentV3 (D := D) X none t) :=
  activeSections (F := singleForkFamily) dom g 0 1 none p

theorem protectedSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    {p q : Level} (originals : orderedOriginals D p q) :
    let C := (scheduledProtectedEndpointPacket g originals).val
    ActiveConnectedSectionsV3 C (fun t u v =>
      let X := C.summand u v
      scalarSourceCumulant D X 0 1 * activeQuadraticRestMomentV3 X
        (some fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))) t) := by
  dsimp only
  rw [scheduledProtectedEndpointPacket_eq_append g originals]
  exact activeSections (F := ThermalPhaseSchedule.phaseFamily (decide (q < p))) dom g
    0 1 (some (q,2,3)) (protectedEndpointExterior p q originals)

end SKUpper.Route.RestorationNative
