module
public import SKUpper.Assemblies.VI.ReservedStrictEarlyBranchCommonLawV1
import all SKUpper.Assemblies.VI.ReservedStrictEarlyBranchCommonLawV1
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import all SKUpper.Native.PhysicalSummandForkMarginals
import all SKUpper.Marked.SubdivisionObserved

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

theorem strictEarlyBranch_selectedPairedLawV1 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hFuture : z.val.2 < freeQuantile D w) (hLate : freeQuantile D w ≤ z.val.1)
    {π : Measure (Level × Level)} {a : ℝ}
    (P : ReservedPairedNativePieceV3 D π a true paired (strictEarlyBranchKeyV1 (paired.strict z).val))
    (hy : (z.val,fun _ => w) ∈ P.native.occupied) :
    let y := (z.val,fun _ => w)
    let p := z.val.1
    let q := z.val.2
    let r := freeQuantile D w
    (P.native.paying.testLaw y).map Prod.snd =
      (strictEarlyBranchCommonLawV1 D p q).map
        (fun x => (strictEarlyBranchCommonTerminalV1 D a p q x, centeredSelf D r x.1)) := by
  intro y p q r
  let M := P.native.source y
  let X := M.reservedSummand
  let G := X.history.original
  let A := paired.strict z
  let μ := rawLaw (physicalRow D) G.level G.tree
  let Q := strictEarlyBranchCommonLawV1 D p q
  let actualObs : RawSample D.N G.tree → StrictEarlyBranchRetainedV1 D :=
    strictEarlyBranchRetainedReadV1 D ∘ P.native.nativeRead y
  let actualTerm := fun t : RawSample D.N G.tree => (P.native.test y (P.native.finiteRead y t)).2.1
  let modelObs := strictEarlyBranchPhysicalRetainedV1 D q r ∘
    (Prod.fst : StrictEarlyBranchCommonSampleV1 D → Sample D)
  let modelTerm := strictEarlyBranchCommonTerminalV1 D a p q
  have hSource : M = strictEarlyBranchMovesV1 A.val w :=
    Option.some.inj ((P.moves_eq y hy).symm.trans (strictEarlyBranch_pairedMovesV1 paired z w))
  have hNative : μ.map (P.native.nativeRead y) =
      observedTreeLaw (physicalRow D) G (reservedSourcePath M) (reservedSourceMark M) := by
    unfold μ Marked.NativeSourcePieceV2.nativeRead observedTreeLaw
    simp only [← Function.comp_apply (f := P.native.draw y) (g := P.native.path),
      P.paths y hy, P.marks y hy]
    rfl
  have hNativeMeas : Measurable (P.native.nativeRead y) := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk ?_)
    exact Measurable.of_eval fun j =>
      (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels (P.native.draw y (P.native.path j)))
        (P.native.mark y j)).comp (measurable_const.prodMk measurable_snd)
  have hRetain : Measurable (strictEarlyBranchRetainedReadV1 D (k := X.arity)) :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 2).comp measurable_snd.snd)
  have hPhysical : Measurable (strictEarlyBranchPhysicalRetainedV1 D q r) :=
    measurable_strictEarlyBranchPhysicalRetainedV1 D q r
  have hPaid := (P.native.testMeasurable y hy).comp (P.native.measurable_finiteRead y)
  have hActObs : Measurable actualObs := hRetain.comp hNativeMeas
  have hActTerm : Measurable actualTerm := hPaid.snd.fst
  have hModelObs : Measurable modelObs := hPhysical.comp measurable_fst
  have hModelTerm : Measurable modelTerm := measurable_strictEarlyBranchCommonTerminalV1 D a p q
  have hActualMarg : μ.map actualObs = (physicalLaw D).map (strictEarlyBranchPhysicalRetainedV1 D q r) := by
    rw [show actualObs = strictEarlyBranchRetainedReadV1 D ∘ P.native.nativeRead y from rfl,
      ← Measure.map_map hRetain hNativeMeas, hNative]
    let marginal (S : Marked.SourceMoves D 4) : Measure (StrictEarlyBranchRetainedV1 D) :=
      (observedTreeLaw (physicalRow D) S.second.after.original (reservedSourcePath S)
        (reservedSourceMark S)).map (strictEarlyBranchRetainedReadV1 D)
    exact (congrArg marginal hSource).trans (strictEarlyBranch_retainedLawV1 domain A hw hFuture)
  have hModelMarg : Q.map modelObs = (physicalLaw D).map (strictEarlyBranchPhysicalRetainedV1 D q r) := by
    rw [show modelObs = strictEarlyBranchPhysicalRetainedV1 D q r ∘ Prod.fst from rfl,
      ← Measure.map_map hPhysical measurable_fst, strictEarlyBranchCommonLaw_map_fstV1 D
        (hFuture.le.trans hLate)]
  have hActual := strictEarlyBranch_selectedPayingJointV1 z hw hFuture hLate P hy
  have hModel := strictEarlyBranchCommonLaw_jointV1 D a hFuture.le hLate
  have hJoint : μ.map (fun t => (actualObs t,actualTerm t)) = Q.map (fun x => (modelObs x,modelTerm x)) := by
    change JointTerminalLaw μ actualObs actualTerm (strictEarlyBranchRawKernelV1 D a p q r) at hActual
    change JointTerminalLaw Q modelObs modelTerm (strictEarlyBranchRawKernelV1 D a p q r) at hModel
    unfold JointTerminalLaw at hActual hModel
    rw [hActual, hModel, hActualMarg, hModelMarg]
  let read : StrictEarlyBranchRetainedV1 D × ℝ → ℝ × ℝ := fun x =>
    (x.2, enteringSelf D r x.1.1.1 x.1.2 - expectedSelfOverlap D r)
  have hRead : Measurable read := measurable_snd.prodMk
    (((measurable_enteringSelf_uncurry D r).comp
      (measurable_fst.fst.fst.prodMk measurable_fst.snd)).sub_const _)
  have hPayRead : Prod.snd ∘ (P.native.test y ∘ P.native.finiteRead y) =
      read ∘ (fun t => (actualObs t,actualTerm t)) := by
    funext t
    exact Prod.ext rfl (strictEarlyBranch_selectedOutsideV1 z hw hFuture P hy t)
  have hRefRead : read ∘ (fun x => (modelObs x,modelTerm x)) =
      fun x => (modelTerm x, centeredSelf D r x.1) := by
    funext x
    refine Prod.ext rfl ?_
    change enteringSelf D r (physicalLawForkEntrance D q x.1).1
      (physicalLawForkEntrance D r x.1).2 - expectedSelfOverlap D r = centeredSelf D r x.1
    rw [show (physicalLawForkEntrance D q x.1).1 = (physicalLawForkEntrance D r x.1).1 from rfl,
      enteringSelf_physicalLawForkEntrance D r x.1]
    rfl
  rw [← P.native.finiteTest_law hy, Measure.map_map measurable_snd hPaid, hPayRead]
  change μ.map (read ∘ fun t => (actualObs t,actualTerm t)) = _
  rw [← Measure.map_map hRead (hActObs.prodMk hActTerm), hJoint,
    Measure.map_map hRead (hModelObs.prodMk hModelTerm), hRefRead]

theorem strictEarlyBranch_selectedPaidIntegralV1 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hFuture : z.val.2 < freeQuantile D w) (hLate : freeQuantile D w ≤ z.val.1)
    {π : Measure (Level × Level)} {a : ℝ}
    (P : ReservedPairedNativePieceV3 D π a true paired (strictEarlyBranchKeyV1 (paired.strict z).val))
    (hy : (z.val,fun _ => w) ∈ P.native.occupied) :
    let y := (z.val,fun _ => w)
    let Q := strictEarlyBranchCommonLawV1 D z.val.1 z.val.2
    let Z := strictEarlyBranchCommonTerminalV1 D a z.val.1 z.val.2
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
      (∫ x, Z x * centeredSelf D (freeQuantile D w) x.1 ∂Q) ∧
    (∫ x, (x.2.1)^2 ∂P.native.paying.testLaw y) = (∫ x, (Z x)^2 ∂Q) := by
  intro y Q Z
  let μ := P.native.paying.testLaw y
  let modelPair : StrictEarlyBranchCommonSampleV1 D → ℝ × ℝ :=
    fun x => (Z x,centeredSelf D (freeQuantile D w) x.1)
  have h := strictEarlyBranch_selectedPairedLawV1 domain z hw hFuture hLate P hy
  change μ.map Prod.snd = Q.map modelPair at h
  have hModelPair : Measurable modelPair :=
    (measurable_strictEarlyBranchCommonTerminalV1 D a z.val.1 z.val.2).prodMk
      (((QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
        (oldTimeBound D) (freeQuantile D w)).sub_const _).comp measurable_fst)
  have hInt (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
      (∫ x, f x.2 ∂μ) = ∫ x, f (modelPair x) ∂Q := by
    rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, h,
      integral_map hModelPair.aemeasurable hf.aestronglyMeasurable]
  exact ⟨hInt (fun t => t.1 * t.2) (measurable_fst.mul measurable_snd),
    hInt (fun t => t.1^2) (measurable_fst.pow_const 2)⟩

def strictEarlyBranchProjectedTerminalV1 (D : Trial) (a : ℝ) (p q : Level) (s : Sample D) : ℝ :=
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q p
  ∫ v, strictEarlyBranchCommonTerminalV1 D a p q (s,v)
    ∂rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1
      (physicalLawForkEntrance D q s)

theorem measurable_strictEarlyBranchProjectedTerminalV1 (D : Trial) (a : ℝ) {p q : Level}
    (hqp : q ≤ p) : Measurable (strictEarlyBranchProjectedTerminalV1 D a p q) := by
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q p
  let κ := (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1).comap
    (physicalLawForkEntrance D q) (measurable_physicalLawForkEntrance D q)
  let _ := fixedSibling_markov D hqp
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  exact ((measurable_strictEarlyBranchCommonTerminalV1 D a p q).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := κ)).measurable

theorem strictEarlyBranch_selectedProjectedIntegralV1 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hFuture : z.val.2 < freeQuantile D w) (hLate : freeQuantile D w ≤ z.val.1)
    {π : Measure (Level × Level)} {a : ℝ} (ha : 0 ≤ a)
    (P : ReservedPairedNativePieceV3 D π a true paired (strictEarlyBranchKeyV1 (paired.strict z).val))
    (hy : (z.val,fun _ => w) ∈ P.native.occupied) :
    let y := (z.val,fun _ => w)
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
      ∫ x, strictEarlyBranchProjectedTerminalV1 D a z.val.1 z.val.2 x *
        centeredSelf D (freeQuantile D w) x ∂physicalLaw D := by
  intro y
  let p := z.val.1
  let q := z.val.2
  let r := freeQuantile D w
  let Q := strictEarlyBranchCommonLawV1 D p q
  let Z := strictEarlyBranchCommonTerminalV1 D a p q
  let B := fun x : Sample D => centeredSelf D r x
  let pair := fun x : StrictEarlyBranchCommonSampleV1 D => (Z x,B x.1)
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q p
  let κ := (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1).comap
    (physicalLawForkEntrance D q) (measurable_physicalLawForkEntrance D q)
  have hqp : q ≤ p := hFuture.le.trans hLate
  let _ : IsProbabilityMeasure Q := strictEarlyBranchCommonLaw_probabilityV1 D hqp
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := fixedSibling_markov D hqp
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  have hB : Measurable B := (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β
    (oldTime D) (oldTimeBound D) r).sub_const _
  have hPair : Measurable pair := (measurable_strictEarlyBranchCommonTerminalV1 D a p q).prodMk
    (hB.comp measurable_fst)
  have hTest := (P.native.testMeasurable y hy).comp (P.native.measurable_finiteRead y)
  have hSet : MeasurableSet {v : ℝ × ℝ | |v.1*v.2| ≤ 16} :=
    measurableSet_le (measurable_fst.mul measurable_snd).abs measurable_const
  have hBound : ∀ᵐ v ∂(P.native.paying.testLaw y).map Prod.snd, |v.1*v.2| ≤ 16 := by
    rw [← P.native.finiteTest_law hy, Measure.map_map measurable_snd hTest,
      ae_map_iff (measurable_snd.comp hTest).aemeasurable hSet]
    apply Filter.Eventually.of_forall
    intro t
    change |(P.native.test y (P.native.finiteRead y t)).2.1 *
      (P.native.test y (P.native.finiteRead y t)).2.2| ≤ 16
    have he := P.tests y hy (P.native.nativeRead y t)
    change (P.native.test y (P.native.finiteRead y t)).2 =
      reservedReplacementPair q a (P.native.source y).reservedSummand true .prefix true
        (P.native.nativeRead y t) at he
    simp only [he]
    exact reservedReplacementPair_product_abs_leV4 normalizedRowLawsV3.1 q a ha _ true .prefix true _
  have hJoint := strictEarlyBranch_selectedPairedLawV1 domain z hw hFuture hLate P hy
  change (P.native.paying.testLaw y).map Prod.snd = Q.map pair at hJoint
  rw [hJoint, ae_map_iff hPair.aemeasurable hSet] at hBound
  have hInt : Integrable (fun x : StrictEarlyBranchCommonSampleV1 D => Z x * B x.1) Q :=
    Integrable.of_bound
      (((measurable_strictEarlyBranchCommonTerminalV1 D a p q).mul (hB.comp measurable_fst)).aestronglyMeasurable)
      16 (by simpa only [Real.norm_eq_abs] using hBound)
  rw [(strictEarlyBranch_selectedPaidIntegralV1 domain z hw hFuture hLate P hy).1]
  change (∫ x, Z x * B x.1 ∂(physicalLaw D ⊗ₘ κ)) = _
  rw [Measure.integral_compProd hInt]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact integral_mul_const (B x) (fun v => Z (x,v))

end SKUpper.Route
