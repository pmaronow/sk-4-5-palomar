module
public import SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.Assemblies.III.ActiveRowConnectedCornerV3
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.MarkedAdapters.SourceJetAssemblyV2
import all SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open SKUpper.PrivateForkGeometry
open scoped BigOperators Topology

namespace SKUpper.Route

def oneOriginalSourceAppends {D : Trial} (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (H : HistoryTree 2) : ConnectedAppends D 2 where
  base := H
  first := A 2 H
  firstGeometry := (hA 2 H (by decide)).1
  second u :=
    let U := u.apply (A 2 H)
    A U.arity U.after
  secondGeometry u := (hA _ _ (Nat.zero_lt_of_lt (u.apply (A 2 H)).first.isLt)).1

private theorem source_one {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (G : OriginalTree k) (ζ : SourceParameters) :
    originalTestValue D ζ G (fun _ => 1) = 1 := by
  have := (normalizedSource D K tag domain.2.1 domain.2.2 ζ).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  simp [originalTestValue]

private theorem centered_value_zero {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (H : HistoryTree 2) :
    (oneOriginalCenteredProbe D H).value (sourceFace 0 0) = 0 := by
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let ζ := sourceFace 0 0
  have h := centered_source_test domain H.original ζ P (fun _ => 1)
    (originalTestValue D ζ H.original P)
  simpa only [oneOriginalCenteredProbe, RawTreeTest.value, P, ζ, mul_one,
    source_one domain H.original (sourceFace 0 0), sub_self] using h

private theorem centered_mixed_insert_zero {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {H : HistoryTree 2} (U : AddressedAppend H) :
    ((oneOriginalCenteredProbe D H).insert U (sourcePairTest D 1 (sourceDefect D))).value
      (sourceFace 0 0) = 0 := by
  let ζ := sourceFace 0 0
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let Q : SourceTest D U.arity := fun σ => P (σ ∘ U.keep.spin)
  let M := originalTestValue D ζ H.original P
  let F : SourceTest D U.arity := fun σ => sourcePairTest D 1 (sourceDefect D)
    (pairMeet U.after.original (U.first, U.second)) (σ U.first) (σ U.second)
  have hp : ∀ σ τ, (∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) →
      Q σ - M = Q τ - M := by
    intro σ τ h
    simp only [Q, P, Function.comp_apply, sourceProbeFeature, h]
  have hf : ∀ σ τ, (∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) → F σ = F τ := by
    intro σ τ h
    have hne : probeSite D 1 ≠ probeSite D 0 := by
      intro hEq
      have hv := congrArg Fin.val hEq
      change D.N - 1 + 1 = D.N - 1 + 0 at hv
      omega
    have hh := sourceDefect_rest D (pairMeet U.after.original (U.first, U.second)) U.first U.second σ τ h
    simp only [F, sourcePairTest, sourceProbeFeature, h _ _ hne, hh]
  have h := Marked.compensatedSourcePrunedRecordV3
  have hQ : originalTestValue D ζ U.after.original Q = M :=
    Marked.addressed_original_marginal h.2.1 h.2.2.2.1 (by decide) U ζ (admissibleSource domain ζ) P
  have hm := centered_source_test domain U.after.original ζ Q (fun _ => 1) M
  simp only [mul_one, source_one domain, hQ, sub_self] at hm
  change originalTestValue D ζ U.after.original (fun σ => (Q σ - M) * F σ) = 0
  rw [isolated_color_zero_mul domain U.after _ _ hp hf, hm, zero_mul]

private theorem independent_raw_value_color_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (H : HistoryTree 2) :
    (rawIndependentTest D H (sourcePairTest D 0 (sourceDefect D))).value (sourceFace 0 0) =
    (rawIndependentTest D H (sourcePairTest D 1 (sourceDefect D))).value (sourceFace 0 0) := by
  let ζ := sourceFace 0 0
  let P : Fin 2 → SourceTest D 2 := fun c σ =>
    sourceProbeFeature D c (σ 0) * sourceProbeFeature D c (σ 1)
  let F : SourceTest D 2 := fun σ => sourceDefect D (pairMeet H.original (0, 1)) (σ 0) (σ 1)
  have hf : W.K_III_2_2_cubic_split_88eee01748b0.DependsOn (Fin.castAdd 2) F := by
    intro σ τ h
    have hh : sourceRestOverlap D (σ 0) (σ 1) = sourceRestOverlap D (τ 0) (τ 1) :=
      congrArg₂ (overlap (D.N - 1)) (funext (h 0)) (funext (h 1))
    simp only [F, sourceDefect, hh]
  have sep (c : Fin 2) : originalTestValue D ζ H.original (fun σ => P c σ * F σ) =
      originalTestValue D ζ H.original (P c) * originalTestValue D ζ H.original F := by
    apply W.K_III_2_2_cubic_split_88eee01748b0.originalTestValue_mul_corner
      normalizedSource domain H.original _ _ _ hf
    intro σ τ h
    simp only [P, sourceProbeFeature,
      show probeSite D c = Fin.natAdd (D.N - 1) c from rfl, h]
  have same (c : Fin 2) : originalTestValue D ζ H.original (P c) =
      responseProbePairBlock D H.original (fun _ => (0, 1)) {0} := by
    simpa only [zeroProbePairBlock, probePairTest, Finset.prod_singleton, P, sourceProbeFeature]
      using zeroProbePairBlock_eq_response domain H.original c (fun _ => (0, 1)) {0}
  change originalTestValue D ζ H.original (fun σ => P 0 σ * F σ) =
    originalTestValue D ζ H.original (fun σ => P 1 σ * F σ)
  rw [sep 0, sep 1, same 0, same 1]

private def rootPairCharge {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (color : Fin 2) : ℝ :=
  D.s * ∫ w, (rawIndependentTest D (A.independent w)
    (sourcePairTest D color (sourceDefect D))).value (sourceFace 0 0) ∂freeRanks D.s

private theorem rootPairCharge_colors {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) :
    rootPairCharge A 0 = rootPairCharge A 1 := by
  unfold rootPairCharge
  rw [integral_congr_ae (.of_forall fun w => independent_raw_value_color_eq domain (A.independent w))]

private theorem sourceEvaluationFor_split {D : Trial} (X : RawTreeTest D)
    (S : AddressedSource D X.history) (c : Fin 2) (f : List (RawTreeTest D) → ℝ) :
    sourceEvaluationFor X S (sourcePairTest D c (sourceDefect D)) f =
      withinMoveIntegral (D := D) X.history (fun u =>
        f [X.insert (u.apply S) (sourcePairTest D c (sourceDefect D))]) +
      D.s * ∫ w, f [X, rawIndependentTest D (S.independent w)
        (sourcePairTest D c (sourceDefect D))] ∂freeRanks D.s := by
  simp only [sourceEvaluationFor, withinMoveIntegral, rankedSourceEvaluation, WithinMove.apply,
    integral_zero, mul_zero, add_zero]

private theorem singleton_jet_split {D : Trial} (A : SourceChoices D) (X : RawTreeTest D)
    (color : Fin 2) :
    let S := A X.arity X.history
    let ζ := sourceFace 0 0
    sourceJet A ζ [color] [X] = incidentVariance D / 2 *
      (withinMoveIntegral (D := D) X.history (fun u =>
        (X.insert (u.apply S) (sourcePairTest D color (sourceDefect D))).value ζ) +
      X.value ζ * rootPairCharge S color) := by
  simp only [sourceJet, differentiateSourceProduct, List.append_nil, add_zero,
    sourceEvaluationFor_split, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, integral_const_mul, rootPairCharge, mul_left_comm D.s]

private theorem centered_root_jet_split {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (A : SourceChoices D) (H : HistoryTree 2)
    (c d : Fin 2) :
    let X := oneOriginalCenteredProbe D H
    let S := A 2 H
    let ζ := sourceFace 0 0
    sourceJet A ζ [c, d] [X] = incidentVariance D / 2 *
      (withinMoveIntegral (D := D) H (fun u => sourceJet A ζ [d]
        [X.insert (u.apply S) (sourcePairTest D c (sourceDefect D))]) +
      sourceJet A ζ [d] [X] * rootPairCharge S c) := by
  let X := oneOriginalCenteredProbe D H
  let ζ := sourceFace 0 0
  let S := A 2 H
  let hterm (w : ℝ) := rawIndependentTest D (S.independent w) (sourcePairTest D c (sourceDefect D))
  have h (w : ℝ) : sourceJet A ζ [d] [X, hterm w] = sourceJet A ζ [d] [X] * (hterm w).value ζ := by
    rw [Marked.sourceJet_one_cons]
    simp only [sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, show X.value ζ = 0 from centered_value_zero domain H, zero_mul, add_zero]
  change sourceJet A ζ [c, d] [X] = _
  rw [sourceJet.eq_2]
  simp only [differentiateSourceProduct, List.append_nil, add_zero]
  rw [sourceEvaluationFor_split]
  change incidentVariance D / 2 * (_ + D.s * ∫ w, sourceJet A ζ [d] [X, hterm w] ∂freeRanks D.s) = _
  simp_rw [h, integral_const_mul, rootPairCharge, mul_left_comm D.s]
  rfl

private theorem centered_mixed_root_jet_zero {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (A : SourceChoices D) (H : HistoryTree 2) :
    sourceJet A (sourceFace 0 0) [1] [oneOriginalCenteredProbe D H] = 0 := by
  let F := fun u : WithinMove H.vertices 2 =>
    ((oneOriginalCenteredProbe D H).insert (u.apply (A 2 H))
      (sourcePairTest D 1 (sourceDefect D))).value (sourceFace 0 0)
  have hF : F = fun _ => 0 := funext fun u => centered_mixed_insert_zero domain (u.apply (A 2 H))
  rw [singleton_jet_split]
  change incidentVariance D / 2 * (withinMoveIntegral (D := D) H F +
    (oneOriginalCenteredProbe D H).value (sourceFace 0 0) * rootPairCharge (A 2 H) 1) = 0
  rw [hF, centered_value_zero domain H]
  simp [withinMoveIntegral, rankedSourceEvaluation]

private theorem within_section_of_rows {D : Trial} (X : RawTreeTest D)
    (S : AddressedSource D X.history) (color : Fin 2) (f : List (RawTreeTest D) → ℝ)
    (h : RankedSourceIntegrable D X.history.skeleton (Marked.sourceRows X S color f)) :
    RankedSourceIntegrable D X.history.skeleton (withinMoveSectionTestsV6 (fun u =>
      f [X.insert (u.apply S) (sourcePairTest D color (sourceDefect D))])) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, integrable_zero _ _ _⟩

private theorem within_section_sub {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g : WithinMove H.vertices k → ℝ}
    (hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f))
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g)) :
    RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 fun u => f u - g u) := by
  refine ⟨fun i => (hf.1 i).sub (hg.1 i), hf.2.1.sub hg.2.1, ?_, ?_, integrable_zero _ _ _⟩
  · apply (hf.2.2.1.sub hg.2.2.1).congr
    exact .of_forall fun a => (mul_sub _ _ _).symm
  · apply (hf.2.2.2.1.sub hg.2.2.2.1).congr
    apply Filter.Eventually.of_forall
    intro z
    dsimp only [withinMoveSectionTestsV6, Pi.sub_apply]
    split_ifs <;> simp

private theorem within_integral_sub {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g : WithinMove H.vertices k → ℝ}
    (hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f))
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g)) :
    withinMoveIntegral (D := D) H (fun u => f u - g u) =
      withinMoveIntegral (D := D) H f - withinMoveIntegral (D := D) H g := by
  have hh := ReservedClassSeven.withinMoveIntegral_add_of_ae H (within_section_sub H hf hg) hg
    (ReservedClassSeven.WithinMarkedRowsAEV6.of_forall (H := H)
      (show ∀ u, f u = (f u - g u) + g u from fun u => (sub_add_cancel _ _).symm))
  exact eq_sub_of_add_eq hh.symm

private theorem singletonJet_section (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (X : RawTreeTest D)
    (hX : 0 < X.arity) (c d : Fin 2) :
    let S := A X.arity X.history
    let ζ := sourceFace 0 0
    RankedSourceIntegrable D X.history.skeleton (withinMoveSectionTestsV6 (fun u =>
      sourceJet A ζ [d] [X.insert (u.apply S) (sourcePairTest D c (sourceDefect D))])) := by
  let ζ := sourceFace 0 0
  have hBound := Marked.boundedSourceJetInsertions_of_normalization A (fun η _ H =>
    (normalizedSource D K tag domain.2.1 domain.2.2 η).2
      H.original.depth H.original.level H.original.tree H.original.schedule.2.1 H.original.schedule.1
      H.original.schedule.2.2)
  have hRaw := Marked.rawDerivativeV2_of_repeatedSourceJet jets
  have hAxis : Marked.AxisDerivativeLaw A [] := by
    intro η color fs hfs t ht
    simpa only [Marked.sourceAxis_replace, Marked.sourceAxis_coe η color t ht, List.nil_append] using
      Marked.sourceJet_product_derivative_of_raw hRaw D K tag domain A hA fs hfs
        (sourceAxis η color t) color
  have hInt : Marked.JetRankIntegrability A [] := by
    intro η color Y pre post hY _ _
    exact Marked.sourceRows_nil_integrable A hA Y hY pre post η color
  have hw := (Marked.sourceRows_jet_derivative hAxis hInt hBound (by decide)
    ζ d c X [] [] hX (by simp [Marked.PositiveFactors]) (by simp [Marked.PositiveFactors])
    (x := (ζ d : ℝ)) (ζ d).property).1
  simp only [Marked.sourceAxis_value_at, List.nil_append, List.append_nil] at hw
  exact within_section_of_rows X (A X.arity X.history) c _ hw

private theorem singletonValue_section {D : Trial} (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (X : RawTreeTest D) (hX : 0 < X.arity) (c : Fin 2) :
    let S := A X.arity X.history
    let ζ := sourceFace 0 0
    RankedSourceIntegrable D X.history.skeleton (withinMoveSectionTestsV6 (fun u =>
      (X.insert (u.apply S) (sourcePairTest D c (sourceDefect D))).value ζ)) := by
  let ζ := sourceFace 0 0
  have hi := Marked.sourceRows_nil_integrable A hA X hX [] [] ζ c
  simp only [List.nil_append, List.append_nil] at hi
  have hh := within_section_of_rows X (A X.arity X.history) c _ hi
  simpa only [sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hh

theorem centeredOrderedJetPolarized_eq_connected (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 2) :
    let C := oneOriginalSourceAppends A hA H
    let J := fun m => sourceJet A (sourceFace 0 0) m [oneOriginalCenteredProbe D H]
    (J [0, 0] - J [0, 1] - J [1, 0]) / 2 =
      connectedQuadraticWith D false C 0 1 (oneOriginalZeroSourceRest D) := by
  let ζ := sourceFace 0 0
  let X := oneOriginalCenteredProbe D H
  let C := oneOriginalSourceAppends A hA H
  let α := incidentVariance D / 2
  let U := fun u : C.FirstChoice => u.apply C.first
  let X₁ := fun (c : Fin 2) (u : C.FirstChoice) => X.insert (U u) (sourcePairTest D c (sourceDefect D))
  let J₁ := fun (c d : Fin 2) (u : C.FirstChoice) => sourceJet A ζ [d] [X₁ c u]
  let W := fun (c d : Fin 2) (u : C.FirstChoice) (v : C.SecondChoice u) =>
    oneOriginalOrderedWithin D C u v c d
  let pol := fun (u : C.FirstChoice) (v : C.SecondChoice u) => W 0 0 u v - W 0 1 u v - W 1 0 u v
  have h₁ (c d : Fin 2) : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 (J₁ c d)) :=
    singletonJet_section jets domain A hA X (by change 0 < 2; decide) c d
  have h₂ (c d : Fin 2) (u : C.FirstChoice) : RankedSourceIntegrable D (U u).after.skeleton
      (withinMoveSectionTestsV6 (W c d u)) :=
    singletonValue_section A hA (X₁ c u) (Nat.zero_lt_of_lt (U u).first.isLt) d
  have hinner (c d : Fin 2) (u : C.FirstChoice) :
      J₁ c d u = α * (withinMoveIntegral (D := D) (U u).after (W c d u) +
        (X₁ c u).value ζ * rootPairCharge (C.second u) d) := singleton_jet_split A _ d
  have inner (u : C.FirstChoice) : J₁ 0 0 u - J₁ 0 1 u - J₁ 1 0 u =
      α * withinMoveIntegral (D := D) (U u).after (pol u) := by
    simp only [pol]
    rw [within_integral_sub _ (within_section_sub _ (h₂ 0 0 u) (h₂ 0 1 u)) (h₂ 1 0 u),
      within_integral_sub _ (h₂ 0 0 u) (h₂ 0 1 u), hinner 0 0, hinner 0 1, hinner 1 0,
      show (X₁ 1 u).value ζ = 0 from centered_mixed_insert_zero domain (U u),
      ← rootPairCharge_colors domain (C.second u)]
    ring
  have hroot (c d : Fin 2) : sourceJet A ζ [c, d] [X] =
      α * (withinMoveIntegral (D := D) H (J₁ c d) + sourceJet A ζ [d] [X] * rootPairCharge C.first c) :=
    centered_root_jet_split domain A H c d
  have zero : sourceJet A ζ [1] [X] = 0 := centered_mixed_root_jet_zero domain A H
  have outer : withinMoveIntegral (D := D) H (fun u => J₁ 0 0 u - J₁ 0 1 u - J₁ 1 0 u) =
      withinMoveIntegral (D := D) H (J₁ 0 0) - withinMoveIntegral (D := D) H (J₁ 0 1) -
      withinMoveIntegral (D := D) H (J₁ 1 0) := by
    rw [within_integral_sub _ (within_section_sub _ (h₁ 0 0) (h₁ 0 1)) (h₁ 1 0),
      within_integral_sub _ (h₁ 0 0) (h₁ 0 1)]
  change (sourceJet A ζ [0, 0] [X] - sourceJet A ζ [0, 1] [X] - sourceJet A ζ [1, 0] [X]) / 2 = _
  rw [hroot 0 0, hroot 0 1, hroot 1 0, zero, ← rootPairCharge_colors domain C.first]
  have hbalance : _ := congrArg (fun f => withinMoveIntegral (D := D) H f) (funext inner)
  rw [outer, withinMoveIntegral_const_mulV4] at hbalance
  have hpol : C.integral pol = C.integral (fun u v =>
      let Y := C.summand u v
      scalarSourceCumulant D Y 0 1 * oneOriginalZeroSourceRest D Y) := by
    apply congrArg C.integral
    funext u v
    exact oneOriginalOrderedWithin_polarized domain C u v
  unfold connectedQuadraticWith
  change _ = sourcePrefactor D false * C.integral _
  rw [← hpol]
  simp only [sourcePrefactor, Bool.false_eq_true, ite_false, mul_one]
  change _ = incidentVariance D ^ 2 / 8 * (withinMoveIntegral (D := D) H (fun u =>
    withinMoveIntegral (D := D) (U u).after (pol u)))
  dsimp only [α] at hbalance ⊢
  linear_combination (incidentVariance D / 4) * hbalance

private theorem activeTwoJets_eq_centered (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 2) (c d : Fin 2) :
    activeRowRawJet A 0 0 (singleProbeFactorsV3 D H) (singleProbeSubtractedV3 D H) [c, d] =
      sourceJet A (sourceFace 0 0) [c, d] [oneOriginalCenteredProbe D H] := by
  let X := oneOriginalCenteredProbe D H
  let P : SourceTest D 2 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let m := originalTestValue D (sourceFace 0 0) H.original P
  let raw := fun ms ζ => sourceJet A ζ ms (singleProbeFactorsV3 D H) -
    sourceJet A ζ ms (singleProbeSubtractedV3 D H)
  let C := fun ms ζ => sourceJet A ζ ms [X]
  have h0 (ζ : SourceParameters) : C [] ζ = raw [] ζ - m := by
    have h := centered_source_test domain H.original ζ P (fun _ => 1) m
    have hzero : originalTestValue D ζ H.original (fun _ => 0) = 0 := by simp [originalTestValue]
    simpa only [C, raw, X, singleProbeFactorsV3, singleProbeSubtractedV3, sourceJet,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, RawTreeTest.value, mul_one,
      oneOriginalCenteredProbe, P, m, source_one domain, hzero, sub_zero] using h
  have hC (ms : List (Fin 2)) (hlen : ms.length < 4) (ζ : SourceParameters) (color : Fin 2) :
      HasDerivWithinAt (fun x => C ms (sourceAxis ζ color x))
        (C (ms ++ [color]) ζ) (Icc 0 1) (ζ color : ℝ) := by
    simpa only [C, Marked.sourceAxis_value_at] using
      (jets D K tag domain A hA [X] (by simp [X, oneOriginalCenteredProbe]) ms ζ color hlen).2.2
  have hraw (ms : List (Fin 2)) (hlen : ms.length < 4) (ζ : SourceParameters) (color : Fin 2) :
      HasDerivWithinAt (fun x => raw ms (sourceAxis ζ color x))
        (raw (ms ++ [color]) ζ) (Icc 0 1) (ζ color : ℝ) := by
    simpa only [raw, Marked.sourceAxis_value_at, Pi.sub_def] using
      (jets D K tag domain A hA (singleProbeFactorsV3 D H) (by simp [singleProbeFactorsV3])
        ms ζ color hlen).2.2.sub
      (jets D K tag domain A hA (singleProbeSubtractedV3 D H) (by simp [singleProbeSubtractedV3])
        ms ζ color hlen).2.2
  have huniq : UniqueDiffOn ℝ (Icc 0 1 : Set ℝ) := uniqueDiffOn_Icc zero_lt_one
  have hfirst (ζ : SourceParameters) (color : Fin 2) : C [color] ζ = raw [color] ζ := by
    have u := huniq _ (ζ color).property
    have hd := ((hraw [] (by decide) ζ color).sub_const m).congr_of_mem
      (fun t _ => h0 (sourceAxis ζ color t)) (ζ color).property
    exact ((hC [] (by decide) ζ color).derivWithin u).symm.trans (hd.derivWithin u)
  let ζ := sourceFace 0 0
  have u := huniq _ (ζ d).property
  have hd := (hraw [c] (by simp) ζ d).congr_of_mem
    (fun x _ => hfirst (sourceAxis ζ d x) c) (ζ d).property
  exact (hd.derivWithin u).symm.trans ((hC [c] (by simp) ζ d).derivWithin u)

theorem selectedOneOriginal_rawJets_eq_connected (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 2) :
    let C := oneOriginalSourceAppends A hA H
    let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D H) (singleProbeSubtractedV3 D H)
    (J [0, 0] - J [0, 1] - J [1, 0]) / 2 =
      connectedQuadraticWith D false C 0 1 (oneOriginalZeroSourceRest D) := by
  dsimp only
  rw [activeTwoJets_eq_centered jets domain A hA H 0 0,
    activeTwoJets_eq_centered jets domain A hA H 0 1,
    activeTwoJets_eq_centered jets domain A hA H 1 0]
  exact centeredOrderedJetPolarized_eq_connected jets domain A hA H

theorem selectedOneOriginal_activeCorner_eq_connected (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (p q : Level) (H : HistoryTree 2) (hH : IsSingleForkOriginal p H.original)
    (hn : NamedOriginalFork H 0 [.advance]) (hm : H.nextMark = 1) :
    activeRowPrefactor D .oneOriginal *
      (iteratedDerivWithin 2 (activePureRow D .oneOriginal p q) (Icc 0 1) 0 / 2 -
        derivWithin (activeMixedRow D .oneOriginal p q) (Icc 0 1) 0) =
      connectedQuadraticWith D false (oneOriginalSourceAppends A hA H) 0 1 (oneOriginalZeroSourceRest D) := by
  let C : singleForkAppendsChoice D p := ⟨oneOriginalSourceAppends A hA H, hH, hn, hm⟩
  exact (activeCorner_oneOriginal jets normalizedSource domain hA (q := q) C).trans
    (selectedOneOriginal_rawJets_eq_connected jets domain A hA H)

theorem selectedOneOriginal_centeredSplitJets_eq_connected
    (jets : CompensatedSourceRepeatedSourceJetStatement) {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 2) :
    let X : SplitRawTreeTest D := ⟨2, H, (oneOriginalCenteredProbe D H).test, fun _ => 1⟩
    let J := fun m => splitSourceJet A 0 false m [X]
    (J [0, 0] - J [0, 1] - J [1, 0]) / 2 =
      connectedQuadraticWith D false (oneOriginalSourceAppends A hA H) 0 1 (oneOriginalZeroSourceRest D) := by
  let X : SplitRawTreeTest D := ⟨2, H, (oneOriginalCenteredProbe D H).test, fun _ => 1⟩
  have hX : W.K_III_2_2_cubic_split_88eee01748b0.Separated X := by
    constructor
    · intro σ τ h
      simp only [X, oneOriginalCenteredProbe, sourceProbeFeature,
        show probeSite D 0 = Fin.natAdd (D.N - 1) (0 : Fin 2) from rfl, h]
    · intro σ τ h
      rfl
  have hj (m : List (Fin 2)) : splitSourceJet A 0 false m [X] =
      sourceJet A (sourceFace 0 0) m [oneOriginalCenteredProbe D H] := by
    rw [W.K_III_2_2_cubic_split_88eee01748b0.splitJet_eq A
      (W.K_III_2_2_cubic_split_88eee01748b0.cornerFactorization_of_normalization normalizedSource domain)
      m [X] (fun Y hY => (List.mem_singleton.mp hY).symm ▸ hX)]
    have hjoint : W.K_III_2_2_cubic_split_88eee01748b0.joinTest X = oneOriginalCenteredProbe D H := by
      exact congrArg (RawTreeTest.mk 2 H) (funext fun σ => mul_one ((oneOriginalCenteredProbe D H).test σ))
    simp only [List.map_cons, List.map_nil, hjoint]
  change (splitSourceJet A 0 false [0, 0] [X] - splitSourceJet A 0 false [0, 1] [X] -
    splitSourceJet A 0 false [1, 0] [X]) / 2 = _
  rw [hj, hj, hj]
  exact centeredOrderedJetPolarized_eq_connected jets domain A hA H

theorem integral_selectedOneOriginalRawJets (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) {I : Type} [MeasurableSpace I]
    (H : I → HistoryTree 2) {R : ScheduledMoveRows D (.ofConnected (oneOriginalSourceAppends A hA ∘ H))}
    (support : R.Supports (oneOriginalResponseQuadraticReadout (oneOriginalSourceAppends A hA ∘ H)))
    (π : Measure I) [IsFiniteMeasure π] {g : I → ℝ} (hg : Measurable g)
    (bound : ℝ) (hbound : ∀ x, |g x| ≤ bound) :
    let C := oneOriginalSourceAppends A hA ∘ H
    let J := fun x => activeRowRawJet A 0 0 (singleProbeFactorsV3 D (H x)) (singleProbeSubtractedV3 D (H x))
    (∫ x, g x * ((J x [0, 0] - J x [0, 1] - J x [1, 0]) / 2) ∂π) =
      sourcePrefactor D false * ∑ i, ∫ z, g z.1.1 * R.density (oneOriginalResponseQuadraticReadout C) i z
        ∂((π.prod (rankPairLaw D (R.cell i).firstUsage)).prod (rankPairLaw D (R.cell i).secondUsage)) := by
  let C := oneOriginalSourceAppends A hA ∘ H
  let J := fun x => activeRowRawJet A 0 0 (singleProbeFactorsV3 D (H x)) (singleProbeSubtractedV3 D (H x))
  have point (x : I) : g x * ((J x [0, 0] - J x [0, 1] - J x [1, 0]) / 2) =
      sourcePrefactor D false * (g x * (C x).integral (oneOriginalResponseQuadraticReadout C x)) := by
    have hj := selectedOneOriginal_rawJets_eq_connected jets domain A hA (H x)
    change (J x [0, 0] - J x [0, 1] - J x [1, 0]) / 2 = _ at hj
    rw [hj, connectedQuadraticWith, mul_left_comm]
    rfl
  change (∫ x, g x * ((J x [0, 0] - J x [0, 1] - J x [1, 0]) / 2) ∂π) = _
  calc
    _ = ∫ x, sourcePrefactor D false * (g x * (C x).integral (oneOriginalResponseQuadraticReadout C x)) ∂π :=
      integral_congr_ae (.of_forall point)
    _ = sourcePrefactor D false * ∫ x, g x * (C x).integral (oneOriginalResponseQuadraticReadout C x) ∂π :=
      integral_const_mul _ _
    _ = _ := congrArg (sourcePrefactor D false * ·) (support.weighted_integral_connected π hg bound hbound)

end SKUpper.Route
