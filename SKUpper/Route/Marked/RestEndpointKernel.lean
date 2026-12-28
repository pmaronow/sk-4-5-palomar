module
public import SKUpper.Route.Marked.RestEndpointLaw
public import SKUpper.Route.ThermalPhaseSchedule
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import SKUpper.Marked.RankedSchedule
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.W.K_5_6b_fca408fd71e5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper

namespace SKUpper.Route.RestEndpoint

open ThermalPhaseSchedule (Exterior)
open private ThermalPhaseSchedule.scalar_on_template from SKUpper.Route.ThermalPhaseSchedule

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {D : Trial} {choices : SourceChoices D}
  {F : Marked.NativeSchedule.HistoryFamily Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F)

private abbrev template := J.secondCell.template.after.original

abbrev restScheduledSummand (p : J.secondFiber) : ConnectedSummand (F.history p.val.1.val.1) :=
  let A := J.firstCell.append p.val.1
  let B := J.secondCell.append p
  ⟨B.arity,B.after,B.keep.spin ∘ A.keep.spin,
    (B.keep.spin A.first,B.keep.spin A.second),(B.first,B.second)⟩

private theorem measurable_scheduledPhysicalMoment
    (B : J.secondFiber × (Fin J.secondCell.template.arity → Configuration D.N) → ℝ) (hB : Measurable B) :
    Measurable (fun p : J.secondFiber => ∫ σ, B (p,σ) ∂physicalSpinsLaw D (restScheduledSummand J p).history.original) := by
  let G := template J
  let κ := J.secondCell.output.recordKernel (physicalRow D) (physicalSourceRow_admissible D)
  let _ : IsMarkovKernel κ := ⟨fun p => by
    change IsProbabilityMeasure (J.secondCell.output.recordKernel (physicalRow D) (physicalSourceRow_admissible D) p)
    rw [Marked.NativeSchedule.HistoryFamily.recordKernel_apply]
    let W := (J.secondCell.output.history p).original
    exact (Marked.normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      W.depth W.level W.tree W.schedule.2.1 W.schedule.1 W.schedule.2.2⟩
  let read (z : Marked.RawSample D.N G.tree) (i : Fin J.secondCell.template.arity) : Configuration D.N :=
    spinAt (E := VectorBrownianSample D.N) (G.labels i) z.2
  have hRead : Measurable read := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hIntegrate : Measurable (fun p : J.secondFiber => ∫ z, B (p,read z) ∂κ p) :=
    (hB.comp (measurable_fst.prodMk (hRead.comp measurable_snd))).stronglyMeasurable.integral_kernel_prod_right'.measurable
  convert hIntegrate using 1
  funext p
  change (∫ σ, B (p,σ) ∂(κ p).map read) = ∫ z, B (p,read z) ∂κ p
  exact integral_map hRead.aemeasurable (hB.comp measurable_prodMk_left).aestronglyMeasurable

private theorem measurable_markedRestProduct :
    Measurable (fun z : J.secondFiber × (Fin J.secondCell.template.arity → Configuration D.N) =>
      markedRestProduct (D := D) (restScheduledSummand J z.1).history.original
        (restScheduledSummand J z.1).first (restScheduledSummand J z.1).second z.2) := by
  let G := template J
  let a := (J.secondCell.template.keep.spin J.firstCell.template.first,
    J.secondCell.template.keep.spin J.firstCell.template.second)
  let b := (J.secondCell.template.first,J.secondCell.template.second)
  let Ω := J.secondFiber × (Fin J.secondCell.template.arity → Configuration D.N)
  have hm (ij : Fin J.secondCell.template.arity × Fin J.secondCell.template.arity) :
      Measurable (fun z : Ω => restOverlap D (z.2 ij.1) (z.2 ij.2) -
        extendedMean D (J.secondCell.relevel z.1 (pairMeet G ij))) :=
    ((measurable_of_finite (fun σ : Fin J.secondCell.template.arity → Configuration D.N =>
      restOverlap D (σ ij.1) (σ ij.2))).comp measurable_snd).sub
      ((measurable_extendedMean D).comp ((J.secondCell.measured (pairMeet G ij)).comp measurable_fst))
  change Measurable (fun z : Ω =>
    (restOverlap D (z.2 a.1) (z.2 a.2) - extendedMean D (J.secondCell.relevel z.1 (pairMeet G a))) *
    (restOverlap D (z.2 b.1) (z.2 b.2) - extendedMean D (J.secondCell.relevel z.1 (pairMeet G b))))
  exact (hm a).mul (hm b)

theorem measurable_restPayoff_atLevel {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (q : J.secondFiber → Level) (hq : Measurable q) :
    Measurable (fun p : J.secondFiber =>
      let X := restScheduledSummand J p
      scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
        (fun σ => rawProtectedTest D (q p) false (σ (X.original 2)) (σ (X.original 3)))
        (appendRestMoment X false) 1) := by
  let Ω := J.secondFiber × (Fin J.secondCell.template.arity → Configuration D.N)
  let old := J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin
  let C (z : Ω) := protectedRestClip (D := D) (q z.1) (old 2) (old 3) z.2
  let P (z : Ω) := markedRestProduct (D := D) (restScheduledSummand J z.1).history.original
    (restScheduledSummand J z.1).first (restScheduledSummand J z.1).second z.2
  have hover : Measurable (fun z : Ω => restOverlap D (z.2 (old 2)) (z.2 (old 3))) :=
    (measurable_of_finite (fun σ : Fin J.secondCell.template.arity → Configuration D.N =>
      restOverlap D (σ (old 2)) (σ (old 3)))).comp measurable_snd
  have hlevel : Measurable (fun z : Ω => q z.1) := hq.comp measurable_fst
  have hC : Measurable C :=
    ((clip_lipschitz (endpointWidth D.N)).continuous.measurable.comp
      (hover.sub ((measurable_mean D).comp hlevel))).sub ((clipMean_measurable D).comp hlevel)
  have hP : Measurable P := measurable_markedRestProduct J
  have hBoth := measurable_scheduledPhysicalMoment J (fun z => C z * P z) (hC.mul hP)
  have hClip := measurable_scheduledPhysicalMoment J C hC
  have hPair := measurable_scheduledPhysicalMoment J P hP
  apply (ThermalPhaseSchedule.scalar_on_template J scalar variance).mul
  convert hBoth.sub (hClip.mul hPair) using 1
  funext p
  exact restCovariance_eq_physical dom (restScheduledSummand J p) (q p)

theorem measurable_restPayoff_onFiber {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (q : Level) :
    Measurable (fun p : J.secondFiber =>
      let X := restScheduledSummand J p
      scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
        (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
        (appendRestMoment X false) 1) :=
  measurable_restPayoff_atLevel J dom scalar variance (fun _ => q) measurable_const

end SKUpper.Route.RestEndpoint
