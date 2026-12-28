module
public import SKUpper.Assemblies.III.RouteTaylorPolarizedJets
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
public import SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
import all SKUpper.Assemblies.III.RouteTaylorPolarizedJets
import all SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import all SKUpper.MarkedAdapters.SourceJetAssemblyV2
import all SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

@[expose] public section
noncomputable section
open Set MeasureTheory
open SKUpper.PrivateForkGeometry
open scoped BigOperators Topology

namespace SKUpper.Route

private abbrev corner : SourceParameters := sourceFace 0 0

private def cubicInsert {D : Trial} (X : RawTreeTest D) (U : AddressedAppend X.history)
    (c : Fin 2) : RawTreeTest D :=
  X.insert U (sourcePairTest D c (sourceDefect D))

def oneOriginalCubicTail {D : Trial} (A : SourceChoices D) (C : ConnectedAppends D 2)
    (u : C.FirstChoice) (v : C.SecondChoice u) (c d e : Fin 2) : ℝ :=
  let Y := (oneOriginalCenteredProbe D C.base).insert (u.apply C.first)
    (sourcePairTest D c (sourceDefect D))
  let Z := Y.insert (v.apply (C.second u)) (sourcePairTest D d (sourceDefect D))
  sourceJet A (sourceFace 0 0) [e] [Z]

def independentContinuation {D : Trial} (A : SourceChoices D)
    (X : RawTreeTest D) (c : Fin 2) (moves : List (Fin 2)) : ℝ :=
  D.s * ∫ w, sourceJet A (sourceFace 0 0) moves [X,
    rawIndependentTest D ((A X.arity X.history).independent w)
      (sourcePairTest D c (sourceDefect D))] ∂freeRanks D.s

def oneOriginalCubicIndependent {D : Trial} (A : SourceChoices D) (C : ConnectedAppends D 2)
    (c d e : Fin 2) : ℝ :=
  let α := incidentVariance D / 2
  let X := oneOriginalCenteredProbe D C.base
  α * independentContinuation A X c [d, e] +
    α ^ 2 * withinMoveIntegral (D := D) C.base (fun u =>
      independentContinuation A
        (X.insert (u.apply C.first) (sourcePairTest D c (sourceDefect D))) d [e])

def oneOriginalCubicWithin {D : Trial} (A : SourceChoices D) (C : ConnectedAppends D 2)
    (u : C.FirstChoice) (v : C.SecondChoice u) : ℝ :=
  oneOriginalCubicTail A C u v 0 0 0 / 6 - oneOriginalCubicTail A C u v 0 1 1 / 2

def oneOriginalCubicRestorationWithin {D : Trial} (A : SourceChoices D) (C : ConnectedAppends D 2)
    (u : C.FirstChoice) (v : C.SecondChoice u) : ℝ :=
  let X := C.summand u v
  scalarSourceCumulant D X 0 1 *
    splitSourceJet A 0 false [1] [⟨X.arity, X.history, fun _ => 1, appendRestMoment X false⟩]

def oneOriginalCubicIndependentCorrection {D : Trial} (A : SourceChoices D)
    (C : ConnectedAppends D 2) : ℝ :=
  oneOriginalCubicIndependent A C 0 0 0 / 6 - oneOriginalCubicIndependent A C 0 1 1 / 2

private theorem sourceJet_cons_singleton {D : Trial} (A : SourceChoices D)
    (X : RawTreeTest D) (c : Fin 2) (moves : List (Fin 2)) :
    sourceJet A corner (c :: moves) [X] = incidentVariance D / 2 *
      (withinMoveIntegral (D := D) X.history (fun u =>
        sourceJet A corner moves [cubicInsert X (u.apply (A X.arity X.history)) c]) +
      independentContinuation A X c moves) := by
  simp only [sourceJet.eq_2, differentiateSourceProduct, List.append_nil, add_zero]
  rw [sourceEvaluationFor_split]
  rfl

private theorem jetRankIntegrability (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (moves : List (Fin 2)) (hlen : moves.length ≤ 2) : Marked.JetRankIntegrability A moves := by
  have hb := Marked.boundedSourceJetInsertions_of_normalization A (fun η _ H =>
    (normalizedSource D K tag domain.2.1 domain.2.2 η).2 H.original.depth
      H.original.level H.original.tree H.original.schedule.2.1 H.original.schedule.1
      H.original.schedule.2.2)
  have axis (ms : List (Fin 2)) (hn : ms.length < 4) : Marked.AxisDerivativeLaw A ms := by
    intro η color fs hfs t ht
    let ξ := sourceAxis η color t
    have point := Marked.sourceAxis_coe η color t ht
    simpa only [ξ, point, Marked.sourceAxis_replace] using
      (jets D K tag domain A hA fs hfs ms ξ color hn).2.2
  induction moves using List.reverseRecOn with
  | nil =>
    intro η first X pre post hX _ _
    exact Marked.sourceRows_nil_integrable A hA X hX pre post η first
  | append_singleton ms c ih =>
    have hm : ms.length ≤ 1 := by simpa using hlen
    intro η first X pre post hX hpre hpost
    have hd := Marked.sourceRows_jet_derivative (axis ms (by omega)) (ih (by omega)) hb
      (by omega) η c first X pre post hX hpre hpost (x := (η c : ℝ)) (η c).property
    simpa only [Marked.sourceAxis_value_at] using hd.1

private theorem jetWithinSection (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (X : RawTreeTest D) (hX : 0 < X.arity) (c : Fin 2)
    (moves : List (Fin 2)) (hlen : moves.length ≤ 2) :
    RankedSourceIntegrable D X.history.skeleton (withinMoveSectionTestsV6 (fun u =>
      sourceJet A corner moves [cubicInsert X (u.apply (A X.arity X.history)) c])) := by
  have hi := jetRankIntegrability jets domain A hA moves hlen corner c X [] [] hX
    (by simp [Marked.PositiveFactors]) (by simp [Marked.PositiveFactors])
  simp only [List.nil_append, List.append_nil] at hi
  exact within_section_of_rows X (A X.arity X.history) c _ hi

private theorem within_section_const_mul {D : Trial} {k : ℕ} (H : HistoryTree k)
    (f : WithinMove H.vertices k → ℝ) (b : ℝ)
    (h : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f)) :
    RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 fun u => b * f u) := by
  refine ⟨fun i => (h.1 i).const_mul b, h.2.1.const_mul b, ?_, ?_, integrable_zero _ _ _⟩
  · simpa only [withinMoveSectionTestsV6, mul_left_comm] using h.2.2.1.const_mul b
  · apply (h.2.2.2.1.const_mul b).congr
    exact .of_forall fun z => by
      dsimp only [withinMoveSectionTestsV6]
      split_ifs <;> simp

private theorem within_section_add {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g : WithinMove H.vertices k → ℝ}
    (hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f))
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g)) :
    RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 fun u => f u + g u) := by
  have hn := within_section_const_mul H g (-1) hg
  simpa only [neg_one_mul, sub_neg_eq_add] using within_section_sub H hf hn

private theorem within_integral_add {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g : WithinMove H.vertices k → ℝ}
    (hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f))
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g)) :
    withinMoveIntegral (D := D) H (fun u => f u + g u) =
      withinMoveIntegral (D := D) H f + withinMoveIntegral (D := D) H g :=
  ReservedClassSeven.withinMoveIntegral_add_of_ae H hf hg
    (ReservedClassSeven.WithinMarkedRowsAEV6.of_forall (H := H) (fun _ => rfl))

def OneOriginalCubicFirstSections {D : Trial} (A : SourceChoices D)
    (C : ConnectedAppends D 2) : Prop :=
  ∀ d : Fin 2,
    RankedSourceIntegrable D C.base.skeleton (withinMoveSectionTestsV6 fun u =>
      withinMoveIntegral (D := D) (u.apply C.first).after
        (fun v => oneOriginalCubicTail A C u v 0 d d))

private theorem oneOriginal_jet_eq_within_and_independent
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 2)
    (sections : OneOriginalCubicFirstSections A (oneOriginalSourceAppends A hA H)) (d : Fin 2) :
    let C := oneOriginalSourceAppends A hA H
    sourceJet A corner [0, d, d] [oneOriginalCenteredProbe D H] =
      (incidentVariance D / 2) ^ 2 * C.integral (fun u v => oneOriginalCubicTail A C u v 0 d d) +
        oneOriginalCubicIndependent A C 0 d d := by
  let C := oneOriginalSourceAppends A hA H
  let X := oneOriginalCenteredProbe D H
  let α := incidentVariance D / 2
  let Y (u : WithinMove H.vertices 2) := cubicInsert X (u.apply C.first) 0
  let J (u : WithinMove H.vertices 2) := sourceJet A corner [d,d] [Y u]
  let W (u : WithinMove H.vertices 2) := withinMoveIntegral (D := D) (u.apply C.first).after
    (fun v => oneOriginalCubicTail A C u v 0 d d)
  let B (u : WithinMove H.vertices 2) := independentContinuation A (Y u) d [d]
  have hJ : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 J) :=
    jetWithinSection jets domain A hA X (by change 0 < 2; decide) 0 [d,d] (by simp)
  have hW : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 W) := sections d
  have point (u : WithinMove H.vertices 2) : J u = α * (W u + B u) :=
    sourceJet_cons_singleton A (Y u) d [d]
  have hαB : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 fun u => α * B u) := by
    have he : (fun u => α * B u) = fun u => J u - α * W u := by
      funext u
      rw [point]
      ring
    rw [he]
    exact within_section_sub H hJ (within_section_const_mul H W α hW)
  have balance : withinMoveIntegral (D := D) H J =
      α * withinMoveIntegral (D := D) H W + α * withinMoveIntegral (D := D) H B := by
    rw [show J = (fun u => α * W u + α * B u) from funext fun u => (point u).trans (mul_add _ _ _),
      within_integral_add H (within_section_const_mul H W α hW) hαB,
      withinMoveIntegral_const_mulV4, withinMoveIntegral_const_mulV4]
  dsimp only
  rw [sourceJet_cons_singleton]
  change α * (withinMoveIntegral (D := D) H J + independentContinuation A X 0 [d,d]) =
    α ^ 2 * withinMoveIntegral (D := D) H W +
      (α * independentContinuation A X 0 [d,d] + α ^ 2 * withinMoveIntegral (D := D) H B)
  rw [balance]
  ring

private theorem centeredCubicDerivatives (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (p q : Level) (H : HistoryTree 2) (hH : IsSingleForkOriginal p H.original) :
    let X := oneOriginalCenteredProbe D H
    iteratedDerivWithin 3 (activePureRow D .oneOriginal p q) (Icc 0 1) 0 =
      sourceJet A corner [0,0,0] [X] ∧
    iteratedDerivWithin 2 (activeMixedRow D .oneOriginal p q) (Icc 0 1) 0 =
      sourceJet A corner [0,1,1] [X] := by
  let X := oneOriginalCenteredProbe D H
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let m := originalTestValue D corner H.original P
  have hbase (a b : ℝ) : activeRowValue D .oneOriginal p q a b =
      activeRowRawJet A a b [X] [] [] + (m + 1) := by
    rw [activeRowValue, probeTest_singleFork D p q _ _ hH]
    change originalTestValue D (sourceFace a b) H.original P = _
    have hv := centered_source_test domain H.original (sourceFace a b) P (fun _ => 1) m
    have hX : X.value (sourceFace a b) = originalTestValue D (sourceFace a b) H.original P - m := by
      change originalTestValue D (sourceFace a b) H.original (fun σ => P σ - m) = _
      simpa only [mul_one, source_one domain] using hv
    simp only [activeRowRawJet, sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hX]
    ring
  have hpos : ∀ Y ∈ [X], 0 < Y.arity := by simp [X, oneOriginalCenteredProbe]
  have h := W.K_III_2_2_cubic_split_88eee01748b0.derivatives_of_representation
    jets domain hA [X] [] hpos (by simp) .oneOriginal p q (m + 1) hbase
  have hz (a : Fin 2) (ms : List (Fin 2)) : sourceJet A corner (a :: ms) [] = 0 := by
    rw [sourceJet.eq_2, differentiateSourceProduct.eq_1, mul_zero]
  change _ = sourceJet A corner [0, 0, 0] [X] - sourceJet A corner [0, 0, 0] [] ∧
    _ = sourceJet A corner [0, 1, 1] [X] - sourceJet A corner [0, 1, 1] [] at h
  simpa only [hz, sub_zero] using h

theorem oneOriginalCubicTail_eq_final {D : Trial} (A : SourceChoices D) (C : ConnectedAppends D 2)
    (u : C.FirstChoice) (v : C.SecondChoice u) (c d e : Fin 2) :
    let X := C.summand u v
    let m := originalTestValue D (sourceFace 0 0) C.base.original
      (fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1))
    oneOriginalCubicTail A C u v c d e =
      sourceJet A (sourceFace 0 0) [e] [⟨X.arity, X.history, fun σ =>
        ((probePairAt D X 0 0 σ - m) * probePairAt D X c 1 σ * probePairAt D X d 2 σ) *
          appendRestMoment X false σ⟩] := by
  let U := u.apply C.first
  let V := v.apply (C.second u)
  dsimp only [oneOriginalCubicTail, RawTreeTest.insert, ConnectedAppends.summand]
  congr 2
  apply congrArg (RawTreeTest.mk V.arity V.after)
  funext σ
  have hmeet := pairMeet_keep V U.first U.second
  simp only [insertedTest, oneOriginalCenteredProbe, sourcePairTest,
    probePairAt, ConnectedSummand.pair, appendRestMoment, restoredDefect, Bool.false_eq_true,
    ite_false, Function.comp_apply]
  change (_ * (_ * _ * sourceDefect D (pairMeet U.after.original (U.first, U.second)) _ _)) * _ =
    _ * (sourceDefect D (pairMeet V.after.original (V.keep.spin U.first, V.keep.spin U.second)) _ _ * _)
  rw [hmeet]
  ring

theorem selectedOneOriginal_rawCubic_eq (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (p q : Level) (H : HistoryTree 2) (hH : IsSingleForkOriginal p H.original)
    (sections : OneOriginalCubicFirstSections A (oneOriginalSourceAppends A hA H)) :
    let C := oneOriginalSourceAppends A hA H
    let I := Icc (0 : ℝ) 1
    iteratedDerivWithin 3 (activePureRow D .oneOriginal p q) I 0 / 6 -
      iteratedDerivWithin 2 (activeMixedRow D .oneOriginal p q) I 0 / 2 =
      (incidentVariance D / 2) ^ 2 * C.integral (oneOriginalCubicWithin A C) +
        oneOriginalCubicIndependentCorrection A C := by
  let C := oneOriginalSourceAppends A hA H
  let W (d : Fin 2) (u : C.FirstChoice) (v : C.SecondChoice u) := oneOriginalCubicTail A C u v 0 d d
  have inner (u : C.FirstChoice) (d : Fin 2) :
      RankedSourceIntegrable D (u.apply C.first).after.skeleton (withinMoveSectionTestsV6 (W d u)) :=
    jetWithinSection jets domain A hA (cubicInsert (oneOriginalCenteredProbe D H) (u.apply C.first) 0)
      (Nat.zero_lt_of_lt (u.apply C.first).first.isLt) d [d] (by simp)
  have inner_sub (u : C.FirstChoice) :
      withinMoveIntegral (D := D) (u.apply C.first).after
        (fun v => W 0 u v / 6 - W 1 u v / 2) =
        6⁻¹ * withinMoveIntegral (D := D) (u.apply C.first).after (W 0 u) -
          2⁻¹ * withinMoveIntegral (D := D) (u.apply C.first).after (W 1 u) := by
    simp_rw [div_eq_inv_mul]
    rw [within_integral_sub _ (within_section_const_mul _ _ _ (inner u 0))
      (within_section_const_mul _ _ _ (inner u 1)), withinMoveIntegral_const_mulV4,
      withinMoveIntegral_const_mulV4]
  have hread :
      C.integral (oneOriginalCubicWithin A C) =
        6⁻¹ * C.integral (W 0) - 2⁻¹ * C.integral (W 1) := by
    unfold ConnectedAppends.integral
    change withinMoveIntegral (D := D) C.base (fun u =>
      withinMoveIntegral (D := D) (u.apply C.first).after (fun v => W 0 u v / 6 - W 1 u v / 2)) = _
    simp_rw [inner_sub]
    exact (within_integral_sub C.base (within_section_const_mul C.base _ _ (sections 0))
      (within_section_const_mul C.base _ _ (sections 1))).trans
        (by rw [withinMoveIntegral_const_mulV4, withinMoveIntegral_const_mulV4])
  obtain ⟨hp, hm⟩ := centeredCubicDerivatives jets domain A hA p q H hH
  dsimp only
  rw [hp, hm, oneOriginal_jet_eq_within_and_independent jets domain A hA H sections 0,
    oneOriginal_jet_eq_within_and_independent jets domain A hA H sections 1, hread,
    oneOriginalCubicIndependentCorrection]
  ring

def oneOriginalSelectedQuadratic {D : Trial} (C : ConnectedAppends D 2) (x : ℝ) : ℝ :=
  connectedQuadraticWith D false C 0 1 (fun X =>
    originalTestValue D (sourceFace 0 x) X.history.original (appendRestMoment X false))

def OneOriginalCubicRestorationSections {D : Trial} (C : ConnectedAppends D 2) : Prop :=
  ActiveConnectedSectionsV3 C (fun t u v =>
    let X := C.summand u v
    scalarSourceCumulant D X 0 1 * activeQuadraticRestMomentV3 (D := D) X none t)

private theorem oneOriginalSelectedQuadratic_derivative (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (C : ConnectedAppends D 2)
    (sections : OneOriginalCubicRestorationSections C) :
    HasDerivWithinAt (oneOriginalSelectedQuadratic C)
      (sourcePrefactor D false * C.integral (oneOriginalCubicRestorationWithin A C))
      (Icc 0 1) 0 := by
  have factorization : ProbeRestFactorization D :=
    probeRestFactorization_of_normalizationV3 normalizedSource domain
  have bound (u : C.FirstChoice) (v : C.SecondChoice u) :
      ‖scalarSourceCumulant D (C.summand u v) 0 1‖ ≤ 6 := by
    rw [Real.norm_eq_abs]
    exact activeScalarCumulant_abs_le_sixV3 Marked.normalizedRowLawsV3.1
      Marked.trialVarianceTransportV4 domain _ 0 1
  have data : QuadraticSections C 0 1 (fun _ => none) :=
    ⟨6, by norm_num, bound, sections⟩
  have hd := connectedQuadratic_derivative jets normalizedSource domain hA factorization C
    (by decide) (by decide) false 0 1 (fun _ => none)
    (M := 1) le_rfl (by intro X F h; cases h) data
  exact hd

theorem selectedOneOriginal_compensatedCubic_eq (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (p q : Level) (H : HistoryTree 2) (hH : IsSingleForkOriginal p H.original)
    (sections : OneOriginalCubicFirstSections A (oneOriginalSourceAppends A hA H))
    (restoration : OneOriginalCubicRestorationSections (oneOriginalSourceAppends A hA H)) :
    let C := oneOriginalSourceAppends A hA H
    let I := Icc (0 : ℝ) 1
    iteratedDerivWithin 3 (activePureRow D .oneOriginal p q) I 0 / 6 -
      iteratedDerivWithin 2 (activeMixedRow D .oneOriginal p q) I 0 / 2 -
      derivWithin (oneOriginalSelectedQuadratic C) I 0 =
      (incidentVariance D / 2) ^ 2 * C.integral (oneOriginalCubicWithin A C) +
        oneOriginalCubicIndependentCorrection A C -
        sourcePrefactor D false * C.integral (oneOriginalCubicRestorationWithin A C) := by
  dsimp only
  rw [selectedOneOriginal_rawCubic_eq jets domain A hA p q H hH sections,
    (oneOriginalSelectedQuadratic_derivative jets domain A hA _ restoration).derivWithin
      (uniqueDiffOn_Icc_zero_one 0 (by norm_num))]

end SKUpper.Route
