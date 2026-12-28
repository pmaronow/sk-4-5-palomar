module
public import SKUpper.Assemblies.III.RouteProtectedPolarizedRows
public import SKUpper.Assemblies.III.RouteTaylorPolarizedJets
public import SKUpper.Route.Marked.RestEndpointAgreement
import all SKUpper.Assemblies.III.RouteProtectedPolarizedRows
import all SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.Assemblies.III.RouteTaylorPolarizedJets
import all SKUpper.Assemblies.III.ActiveRowConnectedCornerV3
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.MarkedAdapters.SourceJetAssemblyV2
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import all SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.Main
import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4

@[expose] public section
noncomputable section
open Set FourPapersCommon QuantitativePaper
open SKUpper.PrivateForkGeometry
open SKUpper.W.K_III_2_2_cubic_split_88eee01748b0
open scoped Topology

namespace SKUpper.Route

private theorem centered_base_value {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (P : SourceTest D k)
    (ζ : SourceParameters) (m : ℝ) :
    originalTestValue D ζ H.original (fun σ => P σ - m) = originalTestValue D ζ H.original P - m := by
  simpa only [mul_one, source_one domain] using
    centered_source_test domain H.original ζ P (fun _ => 1) m

private theorem centered_protected_covariance {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (H : HistoryTree 4) (q : Level) (ζ : SourceParameters) :
    (protectedCenteredJoint D H q).value ζ -
      (protectedCenteredProbe D H).value ζ * (protectedCenteredCarriers D H q).value ζ =
    originalTestValue D ζ H.original (fun σ => protectedProbePair D σ * protectedCarriers D q σ) -
      originalTestValue D ζ H.original (protectedProbePair D) *
        originalTestValue D ζ H.original (protectedCarriers D q) := by
  let P := protectedProbePair D
  let G := protectedCarriers D q
  let E := originalTestValue D ζ H.original
  let m := protectedProbeMean D H
  let n := protectedCarrierMean D H q
  have hg : E (fun σ => G σ - n) = E G - n := centered_base_value domain H G ζ n
  have hpg : E (fun σ => P σ * (G σ - n)) = E (fun σ => P σ * G σ) - n * E P := by
    simpa only [mul_comm] using centered_source_test domain H.original ζ G P n
  have hj : E (fun σ => (P σ - m) * (G σ - n)) =
      E (fun σ => P σ * (G σ - n)) - m * E (fun σ => G σ - n) :=
    centered_source_test domain H.original ζ P (fun σ => G σ - n) m
  change E (fun σ => (P σ - m) * (G σ - n)) - E (fun σ => P σ - m) * E (fun σ => G σ - n) =
    E (fun σ => P σ * G σ) - E P * E G
  rw [hj, hpg, hg, show E (fun σ => P σ - m) = E P - m from centered_base_value domain H P ζ m]
  ring

private theorem sourceJet_axis_derivative (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (fs : List (RawTreeTest D))
    (hfs : ∀ X ∈ fs, 0 < X.arity) (ms : List (Fin 2)) (hlen : ms.length < 4)
    (ζ : SourceParameters) (c : Fin 2) :
    HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ c x) ms fs)
      (sourceJet A ζ (ms ++ [c]) fs) (Icc 0 1) (ζ c : ℝ) := by
  simpa only [Marked.sourceAxis_value_at] using (jets D K tag domain A hA fs hfs ms ζ c hlen).2.2

private theorem protected_ordered_jet_centering (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 4)
    (q : Level) (c d : Fin 2) :
    activeRowRawJet A 0 0 (protectedProbeFactorsV3 D H q) (protectedProbeSubtractedV3 D H q) [c, d] =
      sourceJet A (sourceFace 0 0) [c, d] [protectedCenteredJoint D H q] -
      sourceJet A (sourceFace 0 0) [c, d] [protectedCenteredProbe D H, protectedCenteredCarriers D H q] := by
  let a := protectedProbeFactorsV3 D H q
  let b := protectedProbeSubtractedV3 D H q
  let C := [protectedCenteredJoint D H q]
  let B := [protectedCenteredProbe D H, protectedCenteredCarriers D H q]
  let raw := fun (ms : List (Fin 2)) (ζ : SourceParameters) => sourceJet A ζ ms a - sourceJet A ζ ms b
  let centered := fun (ms : List (Fin 2)) (ζ : SourceParameters) => sourceJet A ζ ms C - sourceJet A ζ ms B
  have h0 (ζ : SourceParameters) : raw [] ζ = centered [] ζ := by
    simp only [raw, centered, a, b, B, C, sourceJet.eq_1, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, protectedProbeFactorsV3, protectedProbeSubtractedV3]
    exact (centered_protected_covariance domain H q ζ).symm
  have hDiff (X Y : List (RawTreeTest D))
      (hX : ∀ F ∈ X, 0 < F.arity) (hY : ∀ F ∈ Y, 0 < F.arity)
      (ms : List (Fin 2)) (hlen : ms.length < 4) (ζ : SourceParameters) (color : Fin 2) :
      HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) ms X -
        sourceJet A (sourceAxis ζ color x) ms Y)
        (sourceJet A ζ (ms ++ [color]) X - sourceJet A ζ (ms ++ [color]) Y)
        (Icc 0 1) (ζ color : ℝ) :=
    (sourceJet_axis_derivative jets domain A hA X hX ms hlen ζ color).sub
      (sourceJet_axis_derivative jets domain A hA Y hY ms hlen ζ color)
  have ha : ∀ X ∈ a, 0 < X.arity := by simp [a, protectedProbeFactorsV3]
  have hb : ∀ X ∈ b, 0 < X.arity := by simp [b, protectedProbeSubtractedV3]
  have hc : ∀ X ∈ C, 0 < X.arity := by simp [C, protectedCenteredJoint]
  have hd : ∀ X ∈ B, 0 < X.arity := by simp [B, protectedCenteredProbe, protectedCenteredCarriers]
  have huniq : UniqueDiffOn ℝ (Icc 0 1 : Set ℝ) := uniqueDiffOn_Icc zero_lt_one
  have h1 (ζ : SourceParameters) (color : Fin 2) : raw [color] ζ = centered [color] ζ := by
    have u := huniq _ (ζ color).property
    have hr := (hDiff a b ha hb [] (by decide) ζ color).congr_of_mem
      (fun t _ => (h0 (sourceAxis ζ color t)).symm) (ζ color).property
    exact (hr.derivWithin u).symm.trans ((hDiff C B hc hd [] (by decide) ζ color).derivWithin u)
  let ζ := sourceFace 0 0
  have u := huniq _ (ζ d).property
  have hr := (hDiff a b ha hb [c] (by simp) ζ d).congr_of_mem
    (fun t _ => (h1 (sourceAxis ζ d t) c).symm) (ζ d).property
  exact (hr.derivWithin u).symm.trans ((hDiff C B hc hd [c] (by simp) ζ d).derivWithin u)

private theorem centered_product_two_jets (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (X Y : RawTreeTest D) (hX : 0 < X.arity) (hY : 0 < Y.arity)
    (hX0 : X.value (sourceFace 0 0) = 0) (hY0 : Y.value (sourceFace 0 0) = 0) (c d : Fin 2) :
    let ζ := sourceFace 0 0
    sourceJet A ζ [c, d] [X, Y] =
      sourceJet A ζ [c] [X] * sourceJet A ζ [d] [Y] +
      sourceJet A ζ [d] [X] * sourceJet A ζ [c] [Y] := by
  let ζ := sourceFace 0 0
  have one (η : SourceParameters) (Z : RawTreeTest D) :
      sourceJet A η [] [Z] = Z.value η := by simp [sourceJet]
  have first (η : SourceParameters) : sourceJet A η [c] [X, Y] =
      sourceJet A η [c] [X] * sourceJet A η [] [Y] +
        sourceJet A η [] [X] * sourceJet A η [c] [Y] := by
    rw [Marked.sourceJet_one_cons, one η X]
  have dx (ms : List (Fin 2)) (hlen : ms.length < 4) :=
    sourceJet_axis_derivative jets domain A hA [X] (fun Z hZ => List.mem_singleton.mp hZ ▸ hX)
      ms hlen ζ d
  have dy (ms : List (Fin 2)) (hlen : ms.length < 4) :=
    sourceJet_axis_derivative jets domain A hA [Y] (fun Z hZ => List.mem_singleton.mp hZ ▸ hY)
      ms hlen ζ d
  have hd := ((dx [c] (by simp)).mul (dy [] (by decide))).add
    ((dx [] (by decide)).mul (dy [c] (by simp)))
  have ht := hd.congr_of_mem (fun t _ => first (sourceAxis ζ d t)) (ζ d).property
  have hxy : ∀ Z ∈ [X, Y], 0 < Z.arity := by
    intro Z hZ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl <;> assumption
  have h := sourceJet_axis_derivative jets domain A hA [X, Y] hxy [c] (by simp) ζ d
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) _ (ζ d).property
  have hx : X.value ζ = 0 := hX0
  have hy : Y.value ζ = 0 := hY0
  simpa only [Marked.sourceAxis_value_at, List.nil_append, List.cons_append, one, hx, hy,
    mul_zero, zero_mul, zero_add, add_zero] using
    (h.derivWithin hu).symm.trans (ht.derivWithin hu)

private theorem source_rest_agrees_off_zero {D : Trial} {k : ℕ}
    (σ τ : Fin k → SourceSpin D)
    (h : ∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) :
    ∀ a (i : Fin (D.N - 1)), σ a (Fin.castAdd 2 i) = τ a (Fin.castAdd 2 i) := by
  intro a i
  apply h
  intro hi
  have he := congrArg Fin.val hi
  change i.val = D.N - 1 + 0 at he
  omega

private theorem centered_probe_insert_one_zero {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {H : HistoryTree 4} (U : AddressedAppend H)
    (G : SourceTest D 4) (hG : DependsOn (Fin.castAdd 2) G) :
    let X : RawTreeTest D := ⟨4, H, fun σ => (protectedCenteredProbe D H).test σ * G σ⟩
    (X.insert U (sourcePairTest D 1 (sourceDefect D))).value (sourceFace 0 0) = 0 := by
  let ζ := sourceFace 0 0
  let E := originalTestValue D ζ U.after.original
  let P : SourceTest D U.arity := fun σ =>
    protectedProbePair D (σ ∘ U.keep.spin) - protectedProbeMean D H
  let F : SourceTest D U.arity := fun σ => G (σ ∘ U.keep.spin) *
    sourcePairTest D 1 (sourceDefect D) (pairMeet U.after.original (U.first, U.second))
      (σ U.first) (σ U.second)
  have hm : E P = 0 := by
    change originalTestValue D ζ U.after.original (fun σ => protectedProbePair D (σ ∘ U.keep.spin) -
      protectedProbeMean D H) = 0
    rw [centered_base_value domain U.after _ ζ (protectedProbeMean D H),
      protected_prune_test domain (by decide) U (protectedProbePair D)]
    exact sub_self _
  have hP : ∀ σ τ, (∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) → P σ = P τ := by
    intro σ τ h
    simp only [P, protectedProbePair, Function.comp_apply, sourceProbeFeature, h]
  have hF : ∀ σ τ, (∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) → F σ = F τ := by
    intro σ τ h
    have hg := hG (σ ∘ U.keep.spin) (τ ∘ U.keep.spin)
      (fun a i => source_rest_agrees_off_zero σ τ h (U.keep.spin a) i)
    have hr := restOverlap_dependsOn_rest U.first U.second σ τ (source_rest_agrees_off_zero σ τ h)
    simp only [F, hg, sourcePairTest, sourceProbeFeature, h _ _ (probe_one_ne_zero D), sourceDefect, hr]
  change E (fun σ => (P σ * G (σ ∘ U.keep.spin)) *
    sourcePairTest D 1 (sourceDefect D) (pairMeet U.after.original (U.first, U.second))
      (σ U.first) (σ U.second)) = 0
  simp_rw [mul_assoc]
  exact (isolated_color_zero_mul domain U.after P F hP hF).trans
    (by change E P * E F = 0; rw [hm, zero_mul])

private theorem protected_carriers_insert_colors {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (q : Level) {H : HistoryTree 4} (U : AddressedAppend H) :
    let Y := protectedCenteredCarriers D H q
    (Y.insert U (sourcePairTest D 0 (sourceDefect D))).value (sourceFace 0 0) =
    (Y.insert U (sourcePairTest D 1 (sourceDefect D))).value (sourceFace 0 0) := by
  let ζ := sourceFace 0 0
  let E := originalTestValue D ζ U.after.original
  let P : Fin 2 → SourceTest D U.arity := fun c σ =>
    sourceProbeFeature D c (σ U.first) * sourceProbeFeature D c (σ U.second)
  let F : SourceTest D U.arity := fun σ =>
    (rawProtectedTest D q false (σ (U.keep.spin 2)) (σ (U.keep.spin 3)) -
      protectedCarrierMean D H q) *
      sourceDefect D (pairMeet U.after.original (U.first, U.second)) (σ U.first) (σ U.second)
  have separated (c : Fin 2) : E (fun σ => P c σ * F σ) = E (P c) * E F := by
    apply originalTestValue_mul_corner normalizedSource domain U.after.original
    · intro σ τ h
      simp only [P, sourceProbeFeature, show probeSite D c = Fin.natAdd (D.N - 1) c from rfl, h]
    · intro σ τ h
      simp only [F, protectedRawCarrier_dependsOn_rest q (U.keep.spin 2) (U.keep.spin 3) σ τ h,
        sourceDefect, restOverlap_dependsOn_rest U.first U.second σ τ h]
  have color (c : Fin 2) : E (P c) =
      responseProbePairBlock D U.after.original (fun _ => (U.first, U.second)) {0} := by
    simpa only [zeroProbePairBlock, probePairTest, Finset.prod_singleton, P, sourceProbeFeature]
      using zeroProbePairBlock_eq_response domain U.after.original c (fun _ => (U.first, U.second)) {0}
  have append (c : Fin 2) :
      ((protectedCenteredCarriers D H q).insert U (sourcePairTest D c (sourceDefect D))).value ζ =
        E (fun σ => P c σ * F σ) := by
    change E _ = E _
    apply congrArg E
    funext σ
    simp only [protectedCenteredCarriers, RawTreeTest.insert, insertedTest, sourcePairTest,
      P, F, protectedCarriers, Function.comp_apply, pairMeet]
    ring
  dsimp only
  rw [append 0, append 1, separated 0, separated 1, color 0, color 1]

private theorem centered_first_jet_zero {D : Trial} (A : SourceChoices D) (X : RawTreeTest D)
    (hX : X.value (sourceFace 0 0) = 0)
    (hins : ∀ U : AddressedAppend X.history,
      (X.insert U (sourcePairTest D 1 (sourceDefect D))).value (sourceFace 0 0) = 0) :
    sourceJet A (sourceFace 0 0) [1] [X] = 0 := by
  rw [singleton_jet_split]
  simp only [hins, hX, zero_mul, add_zero]
  simp [withinMoveIntegral, rankedSourceEvaluation]

private theorem centered_root_two_jets {D : Trial}
    (A : SourceChoices D) (X : RawTreeTest D) (hX : X.value (sourceFace 0 0) = 0) (c d : Fin 2) :
    let S := A X.arity X.history
    let ζ := sourceFace 0 0
    sourceJet A ζ [c, d] [X] = incidentVariance D / 2 *
      (withinMoveIntegral (D := D) X.history (fun u => sourceJet A ζ [d]
        [X.insert (u.apply S) (sourcePairTest D c (sourceDefect D))]) +
      sourceJet A ζ [d] [X] * rootPairCharge S c) := by
  let ζ := sourceFace 0 0
  let S := A X.arity X.history
  let Y (w : ℝ) := rawIndependentTest D (S.independent w) (sourcePairTest D c (sourceDefect D))
  have h (w : ℝ) : sourceJet A ζ [d] [X, Y w] = sourceJet A ζ [d] [X] * (Y w).value ζ := by
    rw [Marked.sourceJet_one_cons]
    simp only [sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, show X.value ζ = 0 from hX, zero_mul, add_zero]
  change sourceJet A ζ [c, d] [X] = _
  rw [sourceJet.eq_2]
  simp only [differentiateSourceProduct, List.append_nil, add_zero]
  rw [sourceEvaluationFor_split]
  change incidentVariance D / 2 * (_ + D.s * ∫ w, sourceJet A ζ [d] [X, Y w] ∂freeRanks D.s) = _
  simp_rw [h, MeasureTheory.integral_const_mul, rootPairCharge, mul_left_comm D.s]
  rfl

theorem protectedCenteredProduct_polarized_zero (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 4) (q : Level) :
    let J := fun ms => sourceJet A (sourceFace 0 0) ms
      [protectedCenteredProbe D H, protectedCenteredCarriers D H q]
    J [0, 0] - J [0, 1] - J [1, 0] = 0 := by
  let ζ := sourceFace 0 0
  let X := protectedCenteredProbe D H
  let Y := protectedCenteredCarriers D H q
  have hX : X.value ζ = 0 := (centered_base_value domain H (protectedProbePair D) ζ _).trans (sub_self _)
  have hY : Y.value ζ = 0 := (centered_base_value domain H (protectedCarriers D q) ζ _).trans (sub_self _)
  have px : sourceJet A ζ [1] [X] = 0 := by
    apply centered_first_jet_zero A X hX
    intro U
    change AddressedAppend H at U
    let F := fun P : SourceTest D 4 =>
      ((⟨4, H, P⟩ : RawTreeTest D).insert U (sourcePairTest D 1 (sourceDefect D))).value ζ
    have he : F X.test = F (fun σ => X.test σ * 1) :=
      congrArg F (funext fun σ => (mul_one (X.test σ)).symm)
    exact he.trans (centered_probe_insert_one_zero domain U (fun _ => 1) (fun _ _ _ => rfl))
  have gy : sourceJet A ζ [0] [Y] = sourceJet A ζ [1] [Y] := by
    rw [singleton_jet_split, singleton_jet_split]
    let F := fun (c : Fin 2) (u : WithinMove H.vertices 4) =>
      (Y.insert (u.apply (A 4 H)) (sourcePairTest D c (sourceDefect D))).value ζ
    have hi : F 0 = F 1 := funext fun u => protected_carriers_insert_colors domain q (u.apply (A 4 H))
    change incidentVariance D / 2 * (withinMoveIntegral (D := D) H (F 0) + Y.value ζ * _) =
      incidentVariance D / 2 * (withinMoveIntegral (D := D) H (F 1) + Y.value ζ * _)
    rw [hi]
    simp only [hY, zero_mul, add_zero]
  change sourceJet A ζ [0, 0] [X, Y] - sourceJet A ζ [0, 1] [X, Y] -
    sourceJet A ζ [1, 0] [X, Y] = 0
  have product := centered_product_two_jets jets domain A hA X Y (by change 0 < 4; decide) (by change 0 < 4; decide) hX hY
  rw [product 0 0, product 0 1, product 1 0, px, gy]
  ring

set_option maxHeartbeats 600000 in

theorem protectedCenteredJoint_polarized_eq_connected (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 4) (q : Level) :
    let C := Marked.connectedAppendsOfRealized H (by decide) A hA
    let J := fun ms => sourceJet A (sourceFace 0 0) ms [protectedCenteredJoint D H q]
    activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) =
      protectedPacketRestQuadraticV5 D q C 0 := by
  let ζ := sourceFace 0 0
  let X := protectedCenteredJoint D H q
  let Y := protectedCenteredCarriers D H q
  let C := Marked.connectedAppendsOfRealized H (by decide) A hA
  let α := incidentVariance D / 2
  let U := fun u : C.FirstChoice => u.apply C.first
  let X₁ := fun (c : Fin 2) (u : C.FirstChoice) => X.insert (U u) (sourcePairTest D c (sourceDefect D))
  let J₁ := fun (c d : Fin 2) (u : C.FirstChoice) => sourceJet A ζ [d] [X₁ c u]
  let W := fun (c d : Fin 2) (u : C.FirstChoice) (v : C.SecondChoice u) =>
    protectedOrderedWithin D q C u v c d
  let pol := fun (u : C.FirstChoice) (v : C.SecondChoice u) => W 0 0 u v - W 0 1 u v - W 1 0 u v
  have hY (σ τ : Fin 4 → SourceSpin D) (h : ∀ a (i : Fin (D.N-1)),
      σ a (Fin.castAdd 2 i) = τ a (Fin.castAdd 2 i)) : Y.test σ = Y.test τ := by
    simp only [Y, protectedCenteredCarriers, protectedCarriers, protectedRawCarrier_dependsOn_rest q 2 3 σ τ h]
  have mix (V : AddressedAppend H) :
      (X.insert V (sourcePairTest D 1 (sourceDefect D))).value ζ = 0 :=
    centered_probe_insert_one_zero domain V Y.test hY
  have base : X.value ζ = 0 := by
    have hP0 : (protectedCenteredProbe D H).value ζ = 0 :=
      (centered_base_value domain H (protectedProbePair D) ζ _).trans (sub_self _)
    have hF := originalTestValue_mul_corner normalizedSource domain H.original
      (protectedCenteredProbe D H).test Y.test (by
        intro σ τ h
        simp only [protectedCenteredProbe, protectedProbePair, sourceProbeFeature,
          show probeSite D 0 = Fin.natAdd (D.N - 1) (0 : Fin 2) from rfl, h]) hY
    exact hF.trans (by change (protectedCenteredProbe D H).value ζ * Y.value ζ = 0; rw [hP0, zero_mul])
  have h₁ (c d : Fin 2) : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 (J₁ c d)) :=
    singletonJet_section jets domain A hA X (by change 0 < 4; decide) c d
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
      show (X₁ 1 u).value ζ = 0 from mix (U u), ← rootPairCharge_colors domain (C.second u)]
    ring
  have hroot (c d : Fin 2) : sourceJet A ζ [c, d] [X] =
      α * (withinMoveIntegral (D := D) H (J₁ c d) + sourceJet A ζ [d] [X] * rootPairCharge C.first c) :=
    centered_root_two_jets A X base c d
  have zero : sourceJet A ζ [1] [X] = 0 := centered_first_jet_zero A X base mix
  have outer : withinMoveIntegral (D := D) H (fun u => J₁ 0 0 u - J₁ 0 1 u - J₁ 1 0 u) =
      withinMoveIntegral (D := D) H (J₁ 0 0) - withinMoveIntegral (D := D) H (J₁ 0 1) -
      withinMoveIntegral (D := D) H (J₁ 1 0) := by
    rw [within_integral_sub _ (within_section_sub _ (h₁ 0 0) (h₁ 0 1)) (h₁ 1 0),
      within_integral_sub _ (h₁ 0 0) (h₁ 0 1)]
  let b := activeRowPrefactor D .protectedPair
  change b * ((sourceJet A ζ [0, 0] [X] - sourceJet A ζ [0, 1] [X] -
    sourceJet A ζ [1, 0] [X]) / 2) = _
  rw [hroot 0 0, hroot 0 1, hroot 1 0, zero, ← rootPairCharge_colors domain C.first]
  have hbalance := congrArg (fun f => withinMoveIntegral (D := D) H f) (funext inner)
  rw [outer, withinMoveIntegral_const_mulV4] at hbalance
  have hpol : C.integral pol = C.integral (fun u v =>
      let V := C.summand u v
      scalarSourceCumulant D V 0 1 * restCovarianceAt V.history
        (fun σ => rawProtectedTest D q false (σ (V.original 2)) (σ (V.original 3)))
        (appendRestMoment V false) 0) := by
    apply congrArg C.integral
    funext u v
    exact protectedOrderedWithin_polarized domain q C u v
  rw [protectedPacketRestQuadraticV5, connectedQuadraticWith, ← hpol]
  change _ = incidentVariance D ^ 2 / 8 * b * (withinMoveIntegral (D := D) H (fun u =>
    withinMoveIntegral (D := D) (U u).after (pol u)))
  dsimp only [α] at hbalance ⊢
  linear_combination (b * incidentVariance D / 4) * hbalance

theorem protectedRawJets_eq_connected (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (H : HistoryTree 4) (q : Level) :
    let C := Marked.connectedAppendsOfRealized H (by decide) A hA
    let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D H q) (protectedProbeSubtractedV3 D H q)
    activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) =
      protectedPacketRestQuadraticV5 D q C 0 := by
  let ζ := sourceFace 0 0
  let X := protectedCenteredJoint D H q
  let B := [protectedCenteredProbe D H, protectedCenteredCarriers D H q]
  let Q := fun ms => sourceJet A ζ ms B
  dsimp only
  rw [protected_ordered_jet_centering jets domain A hA H q 0 0,
    protected_ordered_jet_centering jets domain A hA H q 0 1,
    protected_ordered_jet_centering jets domain A hA H q 1 0]
  have hQ : Q [0, 0] - Q [0, 1] - Q [1, 0] = 0 :=
    protectedCenteredProduct_polarized_zero jets domain A hA H q
  have he :
      (sourceJet A ζ [0, 0] [X] - Q [0, 0]) -
        (sourceJet A ζ [0, 1] [X] - Q [0, 1]) -
        (sourceJet A ζ [1, 0] [X] - Q [1, 0]) =
      sourceJet A ζ [0, 0] [X] - sourceJet A ζ [0, 1] [X] - sourceJet A ζ [1, 0] [X] := by
    linear_combination -hQ
  change activeRowPrefactor D .protectedPair * (_ / 2) = _
  rw [he]
  exact protectedCenteredJoint_polarized_eq_connected jets domain A hA H q

theorem protectedActiveCorner_of_polarized (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) {p q : Level}
    (originals : orderedOriginals D p q) (H : HistoryTree 4)
    (ho : IsProtectedOriginal p q H.original) (h₀ : NamedOriginalFork H 0 [.advance])
    (h₁ : NamedOriginalFork H 1 [.advance,.left,.advance]) (hm : H.nextMark = 2) :
    activeRowPrefactor D .protectedPair *
      (iteratedDerivWithin 2 (activePureRow D .protectedPair p q) (Icc 0 1) 0 / 2 -
        derivWithin (activeMixedRow D .protectedPair p q) (Icc 0 1) 0) =
      activeQuadratic D .protectedPair p q 0 := by
  let C : protectedAppendsChoice D p q := ⟨Marked.connectedAppendsOfRealized H (by decide) A hA,
    ho, h₀, h₁, hm⟩
  exact (activeCorner_protectedPair jets normalizedSource domain hA C).trans
    ((protectedRawJets_eq_connected jets domain A hA H q).trans
      (RestEndpoint.restQuadratic_eq_active domain.2.2 originals C 0))

theorem protectedPolarizedReadoutV3 (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) {p q : Level}
    (originals : orderedOriginals D p q) (choice : Nonempty (protectedAppendsChoice D p q)) :
    let C := (Classical.choice choice).val
    let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D C.base q) (protectedProbeSubtractedV3 D C.base q)
    activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) =
      protectedPacketRestQuadraticV5 D q C 0 := by
  let C := Classical.choice choice
  exact (protectedPair_goal_iff_orderedJets jets normalizedSource domain hA p q choice).1
    (protectedActiveCorner_of_polarized jets domain A hA originals C.val.base
      C.property.1 C.property.2.1 C.property.2.2.1 C.property.2.2.2)

theorem activeConnectedQuadraticCornerV3_of_oneOriginalReadout
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (single : ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
      ∀ (p : Level), prescribedOriginal D p →
      ∀ (A : SourceChoices D), RealizedSourceChoices D A →
      ∀ h : Nonempty (singleForkAppendsChoice D p),
        let C := (Classical.choice h).val
        let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D C.base) (singleProbeSubtractedV3 D C.base)
        (J [0, 0] - J [0, 1] - J [1, 0]) / 2 =
          connectedQuadraticWith D false C 0 1 (oneOriginalZeroSourceRest D)) :
    ActiveConnectedQuadraticCornerStatement := by
  apply activeConnectedQuadraticCornerV3_of_polarized_readout appends jets normalizedSource
  intro D K trial domain kind p q originals A hA
  cases kind with
  | oneOriginal => exact single D K trial domain p originals A hA
  | protectedPair => exact protectedPolarizedReadoutV3 jets domain A hA originals

end SKUpper.Route
