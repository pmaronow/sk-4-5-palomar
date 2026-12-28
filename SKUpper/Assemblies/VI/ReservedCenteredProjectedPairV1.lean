module
public import SKUpper.Assemblies.VI.ReservedCenteredFreshContinuationV1
public import SKUpper.Route.TwoSpinePhysicalCoupling
import all SKUpper.Assemblies.VI.ReservedPairedSlotBoundsV4
import all SKUpper.Assemblies.VI.ReservedIntactStemReadoutV1
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace SKUpper.Route
open Marked

private theorem centeredEntering_abs_le_oneV1 (D : Trial) (q : Level)
    (g : Couplings D.N) (u : Fin D.N → ℝ) :
    |enteringSelf D q g u - expectedSelfOverlap D q| ≤ 1 := by
  have hx := enteringSelf_mem_unitV4 D q g u
  have hm : expectedSelfOverlap D q ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  exact abs_le.mpr ⟨by linarith [hx.1,hm.2],by linarith [hx.2,hm.1]⟩

private theorem centeredReservedClip_boundV1 (D : Trial) (q : Level) {a : ℝ} (ha : 0 ≤ a)
    (u v : ℝ) (hv : |v| ≤ 1) : |reservedClip D q a u v| ≤ 2 := by
  have hT := clip_abs_le_oneV4 D u
  have hC := clipMean_abs_leV4 D q
  have hW := (abs_clip_le_valueV4 (show 0 ≤ 2*|u|+a by positivity) (x := v)).trans hv
  unfold reservedClip
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hT hW (abs_nonneg _) zero_le_one,
    mul_le_mul hC hv (abs_nonneg _) zero_le_one]

private def observedOriginalCenterV1 (D : Trial) (a : ℝ) (q o : Level)
    (z : ObservedPrefixState D.N) : ℝ :=
  (centeredTwoSpinePayoffV1 D a q o q (((z.1,z.2 q),z.2 o),0)).1

private theorem measurable_observedOriginalCenterV1 (D : Trial) (a : ℝ) (q o : Level) :
    Measurable (observedOriginalCenterV1 D a q o) := by
  let observe : ObservedPrefixState D.N → IntactStemRecord D :=
    fun z => (((z.1,z.2 q),z.2 o),0)
  have hObs : Measurable observe :=
    ((measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd)).prodMk
      ((measurable_pi_apply o).comp measurable_snd)).prodMk measurable_const
  exact ((measurable_stemClip D a q o).comp hObs).sub_const _

private theorem observedOriginalCenter_boundV1 (D : Trial) {a : ℝ} (ha : 0 ≤ a) (q o : Level)
    (z : ObservedPrefixState D.N) : |observedOriginalCenterV1 D a q o z| ≤ 4 := by
  let U := fun x : Sample D => reservedClip D q a (centeredSelf D q x) (centeredSelf D o x)
  let V := reservedClip D q a (enteringSelf D q z.1 (z.2 q) - expectedSelfOverlap D q)
    (enteringSelf D o z.1 (z.2 o) - expectedSelfOverlap D o)
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hV : |V| ≤ 2 :=
    centeredReservedClip_boundV1 D q ha
      (enteringSelf D q z.1 (z.2 q) - expectedSelfOverlap D q)
      (enteringSelf D o z.1 (z.2 o) - expectedSelfOverlap D o)
      (centeredEntering_abs_le_oneV1 D o z.1 (z.2 o))
  have hU : |∫ x, U x ∂physicalLaw D| ≤ 2 :=
    realIntegral_abs_le_of_prob (μ := physicalLaw D) (F := U) (fun x => centeredReservedClip_boundV1 D q ha _ _
      (centeredSelf_abs_le_one D o x))
  change |V - ∫ x, U x ∂physicalLaw D| ≤ _
  exact (abs_sub _ _).trans (by linarith)

private theorem observedOriginalCenter_physicalV1 (D : Trial) (a : ℝ) (q o : Level) (x : Sample D) :
    observedOriginalCenterV1 D a q o (physicalObservedPath D x) =
      reservedCenteredExterior D a q o x := by
  unfold observedOriginalCenterV1 centeredTwoSpinePayoffV1 reservedCenteredExterior physicalObservedPath
  dsimp only
  rw [show x.1.1.1 = (physicalLawForkEntrance D q x).1 from rfl,
    enteringSelf_physicalLawForkEntrance]
  rw [show (physicalLawForkEntrance D q x).1 = (physicalLawForkEntrance D o x).1 from rfl,
    enteringSelf_physicalLawForkEntrance]
  rfl

theorem selectedCenteredPrefix_product_nativeProjectionV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false paired key) (hPrefix : key.freshPart = .prefix) (ha : 0 ≤ a)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let M := P.native.source y
    let X := M.reservedSummand
    let f := if key.originalFirst then X.second else X.first
    let d := pairMeet X.history.original (X.original 0,f.1)
    let r := freeQuantile D (y.2 P.native.slot)
    d ≤ r →
    (∫ z, z.2.1*z.2.2 ∂P.native.paying.testLaw y) =
      ∫ x, reservedCenteredExterior D a y.1.2 (reservedOriginalMeetV2 key M) x *
        centeredFreshContinuationV1 D d r (physicalLawForkEntrance D d x) ∂physicalLaw D := by
  intro M X f d r hd
  let q := y.1.2
  let o := reservedOriginalMeetV2 key M
  let μ := centeredNativeSpineLawV1 D
  let κ := rowObservedPrefixKernel (physicalRow D) d 1
  let ν := μ ⊗ₘ κ
  let A := observedOriginalCenterV1 D a q o
  let B (z : ObservedPrefixState D.N × ObservedPrefixState D.N) :=
    enteringSelf D r z.1.1 (z.2.2 r) - expectedSelfOverlap D r
  let pay (z : ObservedPrefixState D.N × ObservedPrefixState D.N) := A z.1 * B z
  have hμ : (physicalLaw D).map (physicalObservedPath D) = μ := physicalLaw_map_observedPath dom
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure μ := hμ ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_physicalObservedPath D).aemeasurable).2 inferInstance
  let _ : IsMarkovKernel κ := rowObservedPrefixKernel_markov _ (physicalSourceRow_admissible D) _ _ d.property.2
  have hA : Measurable A := measurable_observedOriginalCenterV1 D a q o
  have hB : Measurable B :=
    ((measurable_enteringSelf_uncurry D r).comp
      (measurable_fst.fst.prodMk ((measurable_pi_apply r).comp measurable_snd.snd))).sub_const _
  have hPay : Measurable pay := (hA.comp measurable_fst).mul hB
  have hInt : Integrable pay ν := (integrable_const (4 : ℝ)).mono' hPay.aestronglyMeasurable
    (.of_forall fun z => by
      rw [Real.norm_eq_abs, show |pay z| = |A z.1| * |B z| from abs_mul _ _]
      exact (mul_le_mul (observedOriginalCenter_boundV1 D ha q o z.1)
        (centeredEntering_abs_le_oneV1 D r z.1.1 (z.2.2 r)) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _))
  have hPair := selectedCenteredPrefix_pairLaw_nativeTwoSpineV1 dom P hPrefix hy
  dsimp only at hPair
  let pairProd := fun z : ℝ × ℝ => z.1*z.2
  have hProd : Measurable pairProd := measurable_fst.mul measurable_snd
  have hPayoff : Measurable (centeredTwoSpinePayoffV1 D a q o r) := by
    unfold centeredTwoSpinePayoffV1
    exact ((measurable_stemClip D a q o).sub_const _).prodMk
      (((measurable_enteringSelf_uncurry D r).comp (measurable_fst.fst.fst.prodMk measurable_snd)).sub_const _)
  have hEval : (∫ z, z.2.1*z.2.2 ∂P.native.paying.testLaw y) = ∫ z, pay z ∂ν := by
    change (∫ z, pairProd (Prod.snd z) ∂P.native.paying.testLaw y) = _
    rw [← integral_map measurable_snd.aemeasurable hProd.aestronglyMeasurable, hPair]
    change (∫ z, pairProd z ∂(centeredNativeTwoSpineLawV1 D d q o r).map _) = _
    rw [integral_map hPayoff.aemeasurable hProd.aestronglyMeasurable]
    change (∫ z, (pairProd ∘ centeredTwoSpinePayoffV1 D a q o r) z
      ∂ν.map (centeredNativePairObservationV1 D q o r)) = _
    rw [integral_map (measurable_centeredNativePairObservationV1 D q o r).aemeasurable
      (hProd.comp hPayoff).aestronglyMeasurable]
    rfl
  have hFubini : (∫ z, pay z ∂ν) = ∫ x, ∫ z, pay (x,z) ∂κ x ∂μ :=
    MeasureTheory.Measure.integral_compProd hInt
  rw [hEval,hFubini]
  have hInner (x : ObservedPrefixState D.N) :
      (∫ z, pay (x,z) ∂κ x) = A x * centeredFreshContinuationV1 D d r (x.1,x.2 d) := by
    change (∫ z, A x * (enteringSelf D r x.1 (z.2 r) - expectedSelfOverlap D r) ∂κ x) = _
    rw [integral_const_mul, centeredFreshContinuation_eq_observedV1 D d r hd x]
  simp_rw [hInner]
  rw [← hμ]
  have hR : Measurable (fun x : ObservedPrefixState D.N =>
      centeredFreshContinuationV1 D d r (x.1,x.2 d)) :=
    (measurable_centeredFreshContinuationV1 D).comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_const.prodMk ((measurable_pi_apply d).comp measurable_snd))))
  let F (x : ObservedPrefixState D.N) := A x * centeredFreshContinuationV1 D d r (x.1,x.2 d)
  have hF : Measurable F := hA.mul hR
  change (∫ x, F x ∂(physicalLaw D).map (physicalObservedPath D)) = _
  rw [integral_map (measurable_physicalObservedPath D).aemeasurable hF.aestronglyMeasurable]
  change (∫ x, observedOriginalCenterV1 D a q o (physicalObservedPath D x) *
      centeredFreshContinuationV1 D d r (physicalLawForkEntrance D d x) ∂physicalLaw D) = _
  simp_rw [observedOriginalCenter_physicalV1]
  rfl

end SKUpper.Route
