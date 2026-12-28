module
public import SKUpper.Assemblies.VI.ReservedStrictEarlyBranchLawV1
public import SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.Native.PhysicalSummandForkEntrance
public import SKUpper.Assemblies.VI.ReservedPairedSlotBoundsV4
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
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

abbrev StrictEarlyBranchOriginalProjectionV1 (D : Trial) :=
  RowEntrance D.N × (Configuration D.N × Configuration D.N)

private abbrev late : FiniteTerminalGenealogy 3 :=
  .advance (.advance (.fork (.advance .leaf) (.advance .leaf)))

private abbrev side : FiniteTerminalGenealogy 3 := .advance (.advance (.advance .leaf))

def strictEarlyBranchOriginalKernelV1 (D : Trial) (q p : Level) :
    Kernel (RowEntrance D.N) (StrictEarlyBranchOriginalProjectionV1 D) :=
  let R := physicalRow D
  rowFieldEndpointV3 R q p ×ₖ (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q)

private theorem fieldMarkov (D : Trial) {q p : Level} (hqp : q ≤ p) :
    IsMarkovKernel (rowFieldEndpointV3 (physicalRow D) q p) := by
  unfold rowFieldEndpointV3 rowEndpointKernel
  let _ := fixedRowEdge_markov (physicalRow D) (physicalSourceRow_admissible D) q p hqp
  infer_instance

def strictEarlyBranchSiblingProjectionV1 (D : Trial) (p q r : Level) (e : RowEntrance D.N)
    (v : StrictEarlyBranchSiblingRecordV1 D) : StrictEarlyBranchOriginalProjectionV1 D :=
  ((e.1, fieldAlong (physicalRow D) (strictEarlyBranchClockV1 p q r)
    strictEarlyBranchOriginalTreeV1 (.inl (.inl ⟨⟩)) e.2 v p),
    spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inl ⟨⟩)) v,
    spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inr ⟨⟩)) v)

theorem measurable_strictEarlyBranchSiblingProjectionV1 (D : Trial) (p q r : Level) :
    Measurable (fun z : RowEntrance D.N × StrictEarlyBranchSiblingRecordV1 D =>
      strictEarlyBranchSiblingProjectionV1 D p q r z.1 z.2) := by
  have hm : Measurable (fun z : RowEntrance D.N × StrictEarlyBranchSiblingRecordV1 D =>
    fieldAlong (physicalRow D) (strictEarlyBranchClockV1 p q r)
      strictEarlyBranchOriginalTreeV1 (.inl (.inl ⟨⟩)) z.1.2 z.2 p) :=
    (measurable_fieldAlong (physicalRow D) (strictEarlyBranchClockV1 p q r)
      strictEarlyBranchOriginalTreeV1 (.inl (.inl ⟨⟩)) p).comp
      (measurable_fst.snd.prodMk measurable_snd)
  have s₂ := measurable_observationLeafSpin (E := VectorBrownianSample D.N) (S := Configuration D.N)
    strictEarlyBranchOriginalTreeV1 (.inr (.inl ⟨⟩))
  have s₃ := measurable_observationLeafSpin (E := VectorBrownianSample D.N) (S := Configuration D.N)
    strictEarlyBranchOriginalTreeV1 (.inr (.inr ⟨⟩))
  exact (measurable_fst.fst.prodMk hm).prodMk ((s₂.prodMk s₃).comp measurable_snd)

theorem strictEarlyBranchSiblingProjection_lawV1 (D : Trial) {p q r : Level}
    (hqr : q ≤ r) (hrp : r ≤ p) (e : RowEntrance D.N) :
    let sch := strictEarlyBranchClockV1 p q r
    let R := physicalRow D
    (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1 e).map
      (strictEarlyBranchSiblingProjectionV1 D p q r e) =
      strictEarlyBranchOriginalKernelV1 D q p e := by
  intro sch R
  let edge := rowScheduleKernel R sch
  let hR := physicalSourceRow_admissible D
  let hSch := strictEarlyBranchClock_antitoneV1 hqr hrp
  have hEdge := Subdivision.rowScheduleKernel_markov_admissible R hR sch hSch
  have hEdgeApply := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  let _ := rowRecordKernel_markov R sch edge hEdge late
  let _ := rowRecordKernel_markov R sch edge hEdge (.fork side side)
  let _ := rowTerminalFromV3_markov R hR q
  let _ := fieldMarkov D (hqr.trans hrp)
  have hLeft : Measurable (fun b : RowRecords D.N late =>
      fieldAlong R sch late (.inl ⟨⟩) e.2 b p) :=
    (measurable_fieldAlong R sch late (.inl ⟨⟩) p).comp (measurable_const.prodMk measurable_id)
  let right := fun b : RowRecords D.N (.fork side side) =>
    (spinAt (T := side) ⟨⟩ b.1, spinAt (T := side) ⟨⟩ b.2)
  have hRight : Measurable right :=
    (measurable_observationLeafSpin side ⟨⟩).prodMap (measurable_observationLeafSpin side ⟨⟩)
  have hl : (rowRecordKernel R sch edge late e).map
      (fun b => (e.1, fieldAlong R sch late (.inl ⟨⟩) e.2 b p)) =
      rowFieldEndpointV3 R q p e := by
    rw [rowRecordKernel_eq_treeContinuation R sch edge hEdge hEdgeApply,
      rowFieldEndpointV3_apply R hR _ _ (hqr.trans hrp)]
    change (treeContinuation R e.1 sch late e.2).map
      (Prod.mk e.1 ∘ fun b => fieldAlong R sch late (.inl ⟨⟩) e.2 b p) = _
    rw [← Measure.map_map measurable_prodMk_left hLeft]
    exact congrArg (Measure.map (Prod.mk e.1))
      (treeContinuation_map_fieldAlong_knot R hR sch rfl hSch late (.inl ⟨⟩) e.1 e.2 1 (by decide))
  have hr : (rowRecordKernel R sch edge (.fork side side) e).map right =
      (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q) e := by
    rw [← Kernel.map_apply _ hRight]
    change ((rowRecordKernel R sch edge (.fork side side)).map
      (Prod.map (spinAt (T := side) ⟨⟩) (spinAt (T := side) ⟨⟩))) e = _
    rw [rowRecordKernel_map_oppositeSpinsV3 R hR sch rfl hSch edge hEdge hEdgeApply side side ⟨⟩ ⟨⟩]
    rfl
  change ((rowRecordKernel R sch edge (.fork late (.fork side side))) e).map
    (Prod.map (fun b => (e.1,fieldAlong R sch late (.inl ⟨⟩) e.2 b p)) right) = _
  rw [rowRecordKernel, ← Kernel.map_apply _ ((measurable_const.prodMk hLeft).prodMap hRight),
    ← Kernel.map_prod_map _ _ (measurable_const.prodMk hLeft) hRight, Kernel.prod_apply,
    Kernel.map_apply _ (measurable_const.prodMk hLeft), Kernel.map_apply _ hRight, hl, hr]
  exact (Kernel.prod_apply (rowFieldEndpointV3 R q p)
    (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q) e).symm

private def originalRead (D : Trial) (a : ℝ) (p q : Level) (e : RowEntrance D.N)
    (v : StrictEarlyBranchOriginalProjectionV1 D) : ℝ :=
  rawFixedJointExterior D a q p (((e,v.1.2),e.2),v.2)

private theorem measurable_originalRead (D : Trial) (a : ℝ) (p q : Level) (e : RowEntrance D.N) :
    Measurable (originalRead D a p q e) :=
  (measurable_rawFixedJointExterior D a q p).comp
    (((measurable_const.prodMk measurable_fst.snd).prodMk measurable_const).prodMk measurable_snd)

private theorem map_pairId_apply {B V : Type} [MeasurableSpace B] [MeasurableSpace V]
    (κ : Kernel B V) [IsMarkovKernel κ] (f : B × V → ℝ) (hf : Measurable f) (b : B) :
    ((Kernel.id ×ₖ κ).map f) b = (κ b).map (fun v => f (b,v)) := by
  rw [Kernel.map_apply _ hf]
  have h : (Kernel.id ×ₖ κ) b = (κ b).map (Prod.mk b) := by
    ext s hs
    rw [Kernel.id_prod_apply' κ b hs, Measure.map_apply measurable_prodMk_left hs]
  rw [h, Measure.map_map hf measurable_prodMk_left]
  rfl

private theorem strictEarlyBranchRawKernel_apply_projection {D : Trial} (a : ℝ) {p q r : Level}
    (hqr : q ≤ r) (hrp : r ≤ p) (b : StrictEarlyBranchRetainedV1 D) :
    strictEarlyBranchRawKernelV1 D a p q r b =
      (strictEarlyBranchOriginalKernelV1 D q p b.1).map (originalRead D a p q b.1) := by
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q r
  let κ : Kernel (StrictEarlyBranchRetainedV1 D) (StrictEarlyBranchSiblingRecordV1 D) :=
    (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1).comap
      Prod.fst measurable_fst
  let _ := rowRecordKernel_markov R sch (rowScheduleKernel R sch)
    (Subdivision.rowScheduleKernel_markov_admissible R (physicalSourceRow_admissible D) sch
      (strictEarlyBranchClock_antitoneV1 hqr hrp)) strictEarlyBranchOriginalTreeV1
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  change ((Kernel.id ×ₖ κ).map (strictEarlyBranchSiblingTerminalV1 D a p q r)) b = _
  rw [map_pairId_apply κ _ (measurable_strictEarlyBranchSiblingTerminalV1 D a p q r)]
  have hp : Measurable (strictEarlyBranchSiblingProjectionV1 D p q r b.1) :=
    (measurable_strictEarlyBranchSiblingProjectionV1 D p q r).comp (measurable_const.prodMk measurable_id)
  change (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1 b.1).map
    (originalRead D a p q b.1 ∘ strictEarlyBranchSiblingProjectionV1 D p q r b.1) = _
  rw [← Measure.map_map (measurable_originalRead D a p q b.1) hp,
    strictEarlyBranchSiblingProjection_lawV1 D hqr hrp]

theorem strictEarlyBranchRawKernel_eq_commonV1 {D : Trial} (a : ℝ) {p q r : Level}
    (hqr : q ≤ r) (hrp : r ≤ p) :
    strictEarlyBranchRawKernelV1 D a p q r = strictEarlyBranchRawKernelV1 D a p q p := by
  ext b : 1
  rw [strictEarlyBranchRawKernel_apply_projection a hqr hrp,
    strictEarlyBranchRawKernel_apply_projection a (hqr.trans hrp) le_rfl]

abbrev StrictEarlyBranchCommonSampleV1 (D : Trial) := Sample D × StrictEarlyBranchSiblingRecordV1 D

def strictEarlyBranchCommonLawV1 (D : Trial) (p q : Level) :
    Measure (StrictEarlyBranchCommonSampleV1 D) :=
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q p
  physicalLaw D ⊗ₘ (rowRecordKernel R sch (rowScheduleKernel R sch)
    strictEarlyBranchOriginalTreeV1).comap (physicalLawForkEntrance D q)
      (measurable_physicalLawForkEntrance D q)

private theorem fixedSibling_markov (D : Trial) {p q : Level} (hqp : q ≤ p) :
    let R := physicalRow D
    let sch := strictEarlyBranchClockV1 p q p
    IsMarkovKernel (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1) :=
  rowRecordKernel_markov _ _ _ (Subdivision.rowScheduleKernel_markov_admissible _
    (physicalSourceRow_admissible D) _ (strictEarlyBranchClock_antitoneV1 hqp le_rfl)) _

theorem strictEarlyBranchCommonLaw_probabilityV1 (D : Trial) {p q : Level} (hqp : q ≤ p) :
    IsProbabilityMeasure (strictEarlyBranchCommonLawV1 D p q) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := fixedSibling_markov D hqp
  unfold strictEarlyBranchCommonLawV1
  infer_instance

theorem strictEarlyBranchCommonLaw_map_fstV1 (D : Trial) {p q : Level} (hqp : q ≤ p) :
    (strictEarlyBranchCommonLawV1 D p q).map Prod.fst = physicalLaw D := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ := fixedSibling_markov D hqp
  unfold strictEarlyBranchCommonLawV1
  exact Measure.fst_compProd _ _

def strictEarlyBranchPhysicalRetainedV1 (D : Trial) (q r : Level) (s : Sample D) :
    StrictEarlyBranchRetainedV1 D := (physicalLawForkEntrance D q s,(physicalLawForkEntrance D r s).2)

theorem measurable_strictEarlyBranchPhysicalRetainedV1 (D : Trial) (q r : Level) :
    Measurable (strictEarlyBranchPhysicalRetainedV1 D q r) :=
  (measurable_physicalLawForkEntrance D q).prodMk (measurable_physicalLawForkEntrance D r).snd

def strictEarlyBranchCommonTerminalV1 (D : Trial) (a : ℝ) (p q : Level)
    (s : StrictEarlyBranchCommonSampleV1 D) : ℝ :=
  strictEarlyBranchSiblingTerminalV1 D a p q p (strictEarlyBranchPhysicalRetainedV1 D q q s.1,s.2)

theorem measurable_strictEarlyBranchCommonTerminalV1 (D : Trial) (a : ℝ) (p q : Level) :
    Measurable (strictEarlyBranchCommonTerminalV1 D a p q) :=
  (measurable_strictEarlyBranchSiblingTerminalV1 D a p q p).comp
    ((measurable_strictEarlyBranchPhysicalRetainedV1 D q q).prodMap measurable_id)

theorem strictEarlyBranchCommonLaw_jointV1 (D : Trial) (a : ℝ) {p q r : Level}
    (hqr : q ≤ r) (hrp : r ≤ p) :
    JointTerminalLaw (strictEarlyBranchCommonLawV1 D p q)
      (strictEarlyBranchPhysicalRetainedV1 D q r ∘ Prod.fst)
      (strictEarlyBranchCommonTerminalV1 D a p q) (strictEarlyBranchRawKernelV1 D a p q r) := by
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q p
  let Q := strictEarlyBranchCommonLawV1 D p q
  let retain := strictEarlyBranchPhysicalRetainedV1 D q r
  let κ : Kernel (StrictEarlyBranchRetainedV1 D) (StrictEarlyBranchSiblingRecordV1 D) :=
    (rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1).comap
      Prod.fst measurable_fst
  let _ := fixedSibling_markov D (hqr.trans hrp)
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  let _ : IsProbabilityMeasure Q := strictEarlyBranchCommonLaw_probabilityV1 D (hqr.trans hrp)
  let hRetain := measurable_strictEarlyBranchPhysicalRetainedV1 D q r
  have hJoint : Q.map (fun z => (z.1,z.2)) = (Q.map Prod.fst) ⊗ₘ κ.comap retain hRetain := by
    rw [show (fun z : StrictEarlyBranchCommonSampleV1 D => (z.1,z.2)) = id from rfl,
      Measure.map_id, strictEarlyBranchCommonLaw_map_fstV1 D (hqr.trans hrp)]
    rfl
  have h := fixedJointTerminalLaw_of_nativeSiblingV1 Q.toProbabilityMeasure Prod.fst Prod.snd retain
    measurable_fst measurable_snd hRetain κ hJoint
    (strictEarlyBranchSiblingTerminalV1 D a p q p)
    (measurable_strictEarlyBranchSiblingTerminalV1 D a p q p)
  rw [strictEarlyBranchRawKernel_eq_commonV1 a hqr hrp]
  exact h

theorem strictEarlyBranch_retainedLawV1 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {p q : Level}
    (A : protectedAppendsChoice D p q) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hFuture : q < freeQuantile D w) :
    let M := strictEarlyBranchMovesV1 A.val w
    let G := M.reservedSummand.history.original
    (observedTreeLaw (physicalRow D) G (reservedSourcePath M) (reservedSourceMark M)).map
      (strictEarlyBranchRetainedReadV1 D) =
      (physicalLaw D).map (strictEarlyBranchPhysicalRetainedV1 D q (freeQuantile D w)) := by
  intro M G
  let R := physicalRow D
  let X := M.reservedSummand
  let r := freeQuantile D w
  let path := reservedSourcePath M
  let mark := reservedSourceMark M
  let read := fixedNativeFiniteRead R G id path mark
  let retain := strictEarlyBranchRetainedReadV1 D (k := X.arity)
  let fresh := intactStemRawRead D G X.second.1 q r q
  obtain ⟨_,_,hc,_,hQ,_,hRank,_⟩ := strictEarlyBranch_nativeGeometryV1 A hw hFuture
  change (∀ i : Fin 4, pairMeet G (X.second.1,X.original i) = q) at hc
  change mark 0 = q at hQ
  change mark 2 = r at hRank
  have hRead : Measurable read := measurable_fixedNativeFiniteRead R G id path mark
  have hKeep : Measurable retain :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 2).comp measurable_snd.snd)
  have hFresh : Measurable fresh := by
    have hm (t : Level) : Measurable (fun s : RawSample D.N G.tree =>
        fieldAlong R G.level G.tree (G.labels X.second.1) 0 s.2 t) :=
      (measurable_fieldAlong R G.level G.tree (G.labels X.second.1) t).comp
        (measurable_const.prodMk measurable_snd)
    exact ((measurable_fst.prodMk (hm q)).prodMk (hm r)).prodMk (hm q)
  have hEq : retain ∘ read = (Prod.fst : IntactStemRecord D → StrictEarlyBranchRetainedV1 D) ∘ fresh := by
    funext z
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change fieldAlong R G.level G.tree (G.labels (path 0)) 0 z.2 (mark 0) =
        fieldAlong R G.level G.tree (G.labels X.second.1) 0 z.2 q
      rw [hQ, show path 0 = X.original 2 from rfl]
      symm
      apply fieldAlong_agree_before_meet R G.level G.schedule.1 G.tree
      rw [show meetLevel G.level (G.labels X.second.1) (G.labels (X.original 2)) = q from hc 2]
    · change fieldAlong R G.level G.tree (G.labels (path 2)) 0 z.2 (mark 2) =
        fieldAlong R G.level G.tree (G.labels X.second.1) 0 z.2 r
      rw [hRank]
      rfl
  change ((rawLaw R G.level G.tree).map read).map retain = _
  rw [Measure.map_map hKeep hRead, hEq, ← Measure.map_map measurable_fst hFresh]
  change (((rawLaw R G.level G.tree).map (intactStemRawRead D G X.second.1 q r q)).map Prod.fst) = _
  rw [intactStemJointLaw domain G X.second.1 hFuture.le (f := q),
    Measure.map_map measurable_fst (measurable_intactStemPhysicalRead D q r q)]
  rfl

end SKUpper.Route
