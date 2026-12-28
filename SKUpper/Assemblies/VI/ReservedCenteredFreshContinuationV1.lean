module
public import SKUpper.Assemblies.VI.ReservedCenteredNativeTwoSpineV1
import all SKUpper.Assemblies.VI.ReservedNativeTriplePrefixV1
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace SKUpper.Route
open Marked

def centeredFreshContinuationV1 (D : Trial) (d f : Level) (z : RowEntrance D.N) : ℝ :=
  if d ≤ f then
    ∫ u, enteringSelf D f z.1 u - expectedSelfOverlap D f ∂edgeEndpoint (physicalRow D) z.1 d f z.2
  else 0

theorem measurable_centeredFreshContinuationV1 (D : Trial) :
    Measurable (fun z : RowEdgeParameters D.N =>
      centeredFreshContinuationV1 D z.2.1 z.2.2.1 (z.1,z.2.2.2)) := by
  let R := physicalRow D
  have hR := physicalSourceRow_admissible D
  let legal : Set (RowEdgeParameters D.N) := {z | z.2.1 ≤ z.2.2.1}
  have hLegal : MeasurableSet legal := measurableSet_le measurable_snd.fst measurable_snd.snd.fst
  let κ : Kernel (RowEdgeParameters D.N) (Fin D.N → ℝ) :=
    ⟨fun z => if z ∈ legal then edgeEndpoint R z.1 z.2.1 z.2.2.1 z.2.2.2 else Measure.dirac 0,
      Measurable.ite hLegal (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)) measurable_const⟩
  let _ : IsMarkovKernel κ := by
    constructor
    intro z
    change IsProbabilityMeasure (if z ∈ legal then _ else _)
    by_cases hz : z ∈ legal
    · rw [ite_eq_left hz]
      exact (((restartKernel_of_rowKernel normalizedRowLawsV3.1) _ R hR).2
        z.1 z.2.1 z.2.2.1 z.2.2.2 hz).1
    · rw [ite_eq_right hz]
      infer_instance
  let F (z : RowEdgeParameters D.N × (Fin D.N → ℝ)) :=
    enteringSelf D z.1.2.2.1 z.1.1 z.2 - expectedSelfOverlap D z.1.2.2.1
  have hParam : Measurable (fun z : RowEdgeParameters D.N × (Fin D.N → ℝ) =>
      (z.1.2.2.1,(z.1.1,(0:ℝ)),WithLp.toLp 2 z.2)) :=
    measurable_fst.snd.snd.fst.prodMk ((measurable_fst.fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 _).comp measurable_snd))
  have hGrad := (measurable_vectorMeasureGradient D.profile.val D.β (oldTime D)
    (oldTimeBound D)).comp hParam
  have hTerm : Measurable (fun z : RowEdgeParameters D.N × (Fin D.N → ℝ) =>
      enteringSelf D z.1.2.2.1 z.1.1 z.2) := by
    unfold enteringSelf
    exact (Finset.measurable_sum _ fun i _ => ((EuclideanSpace.proj i).measurable.comp hGrad).pow_const 2).div_const _
  have hMean : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hF : Measurable F := hTerm.sub (hMean.comp measurable_fst.snd.snd.fst)
  have hInt : Measurable (fun z => ∫ v, F (z,v) ∂κ z) :=
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hGuard : Measurable (fun z : RowEdgeParameters D.N =>
      if z ∈ legal then ∫ v, F (z,v) ∂κ z else 0) :=
    Measurable.ite hLegal hInt measurable_const
  have hEq : (fun z : RowEdgeParameters D.N =>
      if z ∈ legal then ∫ v, F (z,v) ∂κ z else 0) =
      fun z => centeredFreshContinuationV1 D z.2.1 z.2.2.1 (z.1,z.2.2.2) := by
    funext z
    by_cases hz : z ∈ legal
    · have hz' : z.2.1 ≤ z.2.2.1 := hz
      simp [hz,hz',κ,F,centeredFreshContinuationV1,R]
    · have hz' : ¬ z.2.1 ≤ z.2.2.1 := hz
      simp [hz,hz',centeredFreshContinuationV1]
  rw [← hEq]
  exact hGuard

theorem rowObservedPrefixKernel_eval_laterV1 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (d f : Level) (hdf : d ≤ f) (z : ObservedPrefixState m) :
    (rowObservedPrefixKernel R d 1 z).map (fun y => y.2 f) =
      edgeEndpoint R z.1 d f (z.2 d) := by
  let read : ObservedPrefixState m → (Fin m → ℝ) := fun y => y.2 f
  have hRead : Measurable read := (measurable_pi_apply f).comp measurable_snd
  have hTail (y : ObservedPrefixState m) :
      (rowObservedPrefixKernel R f 1 y).map read = Measure.dirac (read y) := by
    have hSample : Measurable (sampleObservedPrefix R f 1 y) :=
      (measurable_sampleObservedPrefix R f 1).comp measurable_prodMk_left
    have hSame : read ∘ sampleObservedPrefix R f 1 y = fun _ => read y := by
      funext w
      exact preserve_observedField R (le_refl f) y w
    let _ : IsProbabilityMeasure (freshEdge R y.1 f 1 (y.2 f)) :=
      (normalizedRowLawsV3.1 m R hR).2.2.2.2.1 y.1 f 1 _ f.property.2
    rw [rowObservedPrefixKernel_apply R hR, Measure.map_map hRead hSample, hSame, Measure.map_const,
      measure_univ, one_smul]
  change (rowObservedPrefixKernel R d 1 z).map read = _
  rw [← rowObservedPrefixKernel_comp rowPathCompositionV3 R hR d f 1 hdf f.property.2,
    Kernel.comp_apply, map_bind_measurable _ (rowObservedPrefixKernel R f 1).measurable hRead]
  simp_rw [hTail]
  have hSample : Measurable (sampleObservedPrefix R d f z) :=
    (measurable_sampleObservedPrefix R d f).comp measurable_prodMk_left
  rw [Measure.bind_dirac_eq_map _ (f := read) hRead, rowObservedPrefixKernel_apply R hR,
    Measure.map_map hRead hSample]
  apply congrArg ((freshEdge R z.1 d f (z.2 d)).map)
  funext w
  exact sampleObservedPrefix_endpoint R hdf z w

theorem centeredFreshContinuation_eq_observedV1 (D : Trial)
    (d f : Level) (hdf : d ≤ f) (z : ObservedPrefixState D.N) :
    (∫ y, enteringSelf D f z.1 (y.2 f) - expectedSelfOverlap D f
      ∂rowObservedPrefixKernel (physicalRow D) d 1 z) =
      centeredFreshContinuationV1 D d f (z.1,z.2 d) := by
  have hφ : Measurable (fun u : Fin D.N → ℝ => enteringSelf D f z.1 u - expectedSelfOverlap D f) :=
    ((measurable_enteringSelf_uncurry D f).comp (measurable_const.prodMk measurable_id)).sub_const _
  have hEval : Measurable (fun y : ObservedPrefixState D.N => y.2 f) :=
    (measurable_pi_apply f).comp measurable_snd
  unfold centeredFreshContinuationV1
  rw [ite_eq_left hdf, ← rowObservedPrefixKernel_eval_laterV1 (physicalRow D) (physicalSourceRow_admissible D) d f hdf z,
    integral_map hEval.aemeasurable hφ.aestronglyMeasurable]

end SKUpper.Route
