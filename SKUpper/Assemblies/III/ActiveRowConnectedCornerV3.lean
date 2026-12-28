module
public import SKUpper.Assemblies.III.ActiveRowMixedCornerAssembly
public import SKUpper.Statements.II.VarianceMapTransport
import all SKUpper.Assemblies.III.ActiveRowRawJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped Topology NNReal
namespace SKUpper

private abbrev unitInterval : Set ℝ := Icc 0 1

private theorem cornerDerivativesOfRawJets
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A)
    {tag : MarkedTest} {p q : Level} {factors subtracted : List (RawTreeTest D)}
    (hf : ∀ X ∈ factors, 0 < X.arity) (hg : ∀ X ∈ subtracted, 0 < X.arity)
    (hval : ∀ x y, activeRowValue D tag p q x y = activeRowRawJet A x y factors subtracted []) :
    iteratedDerivWithin 2 (activePureRow D tag p q) unitInterval 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 0] ∧
      derivWithin (activeMixedRow D tag p q) unitInterval 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 1] ∧
      activeRowRawJet A 0 0 factors subtracted [0, 1] =
        activeRowRawJet A 0 0 factors subtracted [1, 0] := by
  have hI : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  have hzero : (0 : ℝ) ∈ unitInterval := by simp [unitInterval]
  let J := fun moves x y => activeRowRawJet A x y factors subtracted moves
  have hd₀ (moves : List (Fin 2)) (hlen : moves.length < 4) (x y : ℝ) (hx : x ∈ unitInterval) :
      HasDerivWithinAt (fun a => J moves a y) (J (moves ++ [0]) x y) unitInterval x :=
    (sourceJet_deriv_face_zero jets domain hA factors hf moves hlen hx).sub
      (sourceJet_deriv_face_zero jets domain hA subtracted hg moves hlen hx)
  have hfirst (x y : ℝ) (hx : x ∈ unitInterval) :
      derivWithin (fun a => activeRowValue D tag p q a y) unitInterval x = J [0] x y := by
    rw [show (fun a => activeRowValue D tag p q a y) = fun a => J [] a y from
      funext (fun a => hval a y)]
    exact (hd₀ [] (by decide) x y hx).derivWithin (hI x hx)
  have hpure : EqOn (derivWithin (activePureRow D tag p q) unitInterval)
      (fun x => J [0] x 0) unitInterval := fun x hx => hfirst x 0 hx
  have hmix : EqOn (activeMixedRow D tag p q) (fun y => J [0] 0 y) unitInterval :=
    fun y _ => hfirst 0 y hzero
  have hmixedOrders := Marked.mixedCorner_of_physicalSlopes normal
    (Marked.sourceSlopes_of_frozen jets) (Marked.sourceThirdSlopes_of_frozen jets)
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hpure (hpure hzero)]
    exact (hd₀ [0] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · rw [derivWithin_congr hmix (hmix hzero)]
    exact ((sourceJet_deriv_face_one jets domain hA factors hf [0] (by decide) hzero).sub
      (sourceJet_deriv_face_one jets domain hA subtracted hg [0] (by decide) hzero)).derivWithin
        (hI 0 hzero)
  · change sourceJet A (Marked.squareParameters 0 0) [0, 1] factors -
        sourceJet A (Marked.squareParameters 0 0) [0, 1] subtracted =
      sourceJet A (Marked.squareParameters 0 0) [1, 0] factors -
        sourceJet A (Marked.squareParameters 0 0) [1, 0] subtracted
    rw [hmixedOrders D K trial domain A hA factors hf,
      hmixedOrders D K trial domain A hA subtracted hg]

def singleProbeFactorsV3 (D : Trial) (H : HistoryTree 2) : List (RawTreeTest D) :=
  [⟨2, H, fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)⟩]

def singleProbeSubtractedV3 (D : Trial) (H : HistoryTree 2) : List (RawTreeTest D) :=
  [⟨2, H, fun _ => 0⟩]

def protectedProbeFactorsV3 (D : Trial) (H : HistoryTree 4) (q : Level) :
    List (RawTreeTest D) :=
  [⟨4, H, fun σ => (sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)) *
    rawProtectedTest D q false (σ 2) (σ 3)⟩]

def protectedProbeSubtractedV3 (D : Trial) (H : HistoryTree 4) (q : Level) :
    List (RawTreeTest D) :=
  [⟨4, H, fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)⟩,
    ⟨4, H, fun σ => rawProtectedTest D q false (σ 2) (σ 3)⟩]

private theorem activeCorner_oneOriginal (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement) {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {p q : Level} (C : singleForkAppendsChoice D p) :
    let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D C.val.base)
      (singleProbeSubtractedV3 D C.val.base)
    activeRowPrefactor D .oneOriginal *
      (iteratedDerivWithin 2 (activePureRow D .oneOriginal p q) unitInterval 0 / 2 -
        derivWithin (activeMixedRow D .oneOriginal p q) unitInterval 0) =
      (J [0, 0] - J [0, 1] - J [1, 0]) / 2 := by
  have hval (x y : ℝ) : activeRowValue D .oneOriginal p q x y =
      activeRowRawJet A x y (singleProbeFactorsV3 D C.val.base) (singleProbeSubtractedV3 D C.val.base) [] := by
    rw [activeRowValue, probeTest_singleFork D p q _ _ C.property.1]
    simp [singleProbeFactorsV3, singleProbeSubtractedV3, activeRowRawJet, sourceJet,
      RawTreeTest.value, originalTestValue, singleForkProbe]
  have hpos (P : SourceTest D 2) (X : RawTreeTest D)
      (hX : X ∈ [⟨2, C.val.base, P⟩]) : 0 < X.arity := by
    rcases List.mem_singleton.mp hX with rfl
    exact Nat.zero_lt_succ _
  obtain ⟨hp, hm, ho⟩ := cornerDerivativesOfRawJets jets normal domain hA
    (factors := singleProbeFactorsV3 D C.val.base) (subtracted := singleProbeSubtractedV3 D C.val.base)
    (hpos _) (hpos _) hval
  dsimp only
  rw [hp, hm, ← ho, activeRowPrefactor]
  ring

private theorem activeCorner_protectedPair (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement) {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {p q : Level} (C : protectedAppendsChoice D p q) :
    let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D C.val.base q)
      (protectedProbeSubtractedV3 D C.val.base q)
    activeRowPrefactor D .protectedPair *
      (iteratedDerivWithin 2 (activePureRow D .protectedPair p q) unitInterval 0 / 2 -
        derivWithin (activeMixedRow D .protectedPair p q) unitInterval 0) =
      activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) := by
  have hval (x y : ℝ) : activeRowValue D .protectedPair p q x y =
      activeRowRawJet A x y (protectedProbeFactorsV3 D C.val.base q)
        (protectedProbeSubtractedV3 D C.val.base q) [] := by
    rw [activeRowValue, probeTest_protected D p q _ _ C.property.1]
    simp [protectedProbeFactorsV3, protectedProbeSubtractedV3, activeRowRawJet, sourceJet,
      RawTreeTest.value, protectedProbe, protectedClip]
    rfl
  have hf (X : RawTreeTest D) (hX : X ∈ protectedProbeFactorsV3 D C.val.base q) : 0 < X.arity := by
    rcases List.mem_singleton.mp hX with rfl
    exact Nat.zero_lt_succ _
  have hg (X : RawTreeTest D) (hX : X ∈ protectedProbeSubtractedV3 D C.val.base q) :
      0 < X.arity := by
    simp only [protectedProbeSubtractedV3, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl <;> exact Nat.zero_lt_succ _
  obtain ⟨hp, hm, ho⟩ := cornerDerivativesOfRawJets jets normal domain hA hf hg hval
  dsimp only
  rw [hp, hm, ← ho]
  ring

private theorem oneOriginal_goal_iff_orderedJets
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement) {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (p q : Level) (choice : Nonempty (singleForkAppendsChoice D p)) :
    let C := (Classical.choice choice).val
    let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D C.base) (singleProbeSubtractedV3 D C.base)
    (activeRowPrefactor D .oneOriginal *
      (iteratedDerivWithin 2 (activePureRow D .oneOriginal p q) unitInterval 0 / 2 -
        derivWithin (activeMixedRow D .oneOriginal p q) unitInterval 0) =
      activeQuadratic D .oneOriginal p q 0) ↔
    (J [0,0] - J [0,1] - J [1,0]) / 2 =
      connectedQuadraticWith D false C 0 1 (fun X =>
        originalTestValue D (sourceFace 0 0) X.history.original (appendRestMoment X false)) := by
  dsimp only
  rw [activeCorner_oneOriginal jets normal domain hA (Classical.choice choice), activeQuadratic,
    dite_eq_left choice]

private theorem protectedPair_goal_iff_orderedJets
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (normal : RawNormalizationStatement) {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (p q : Level) (choice : Nonempty (protectedAppendsChoice D p q)) :
    let C := (Classical.choice choice).val
    let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D C.base q) (protectedProbeSubtractedV3 D C.base q)
    (activeRowPrefactor D .protectedPair *
      (iteratedDerivWithin 2 (activePureRow D .protectedPair p q) unitInterval 0 / 2 -
        derivWithin (activeMixedRow D .protectedPair p q) unitInterval 0) =
      activeQuadratic D .protectedPair p q 0) ↔
    activeRowPrefactor D .protectedPair * ((J [0,0] - J [0,1] - J [1,0]) / 2) =
      connectedQuadraticWith D true C 0 1 (fun X =>
        restCovarianceAt X.history
          (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
          (appendRestMoment X false) 0) := by
  dsimp only
  rw [activeCorner_protectedPair jets normal domain hA (Classical.choice choice), activeQuadratic,
    dite_eq_left choice]

def ActiveZeroScalarReadoutV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ {k : ℕ} (G : OriginalTree k) (pairs : List (Fin k × Fin k)) (color : Fin 2),
      k ≤ 8 → pairs.length ≤ 3 →
      originalTestValue D (sourceFace 0 0) G (fun σ => (pairs.map fun ab =>
        sourceProbeFeature D color (σ ab.1) * sourceProbeFeature D color (σ ab.2)).prod) =
      ∫ z, (pairs.map fun ab =>
        Paper.spinSign (spinAt (E := VectorBrownianSample 1) (G.labels ab.1) z.2 0) *
        Paper.spinSign (spinAt (E := VectorBrownianSample 1) (G.labels ab.2) z.2 0)).prod
        ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

def ActiveConnectedPolarizedReadoutV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ∀ (A : SourceChoices D), RealizedSourceChoices D A →
        match tag with
        | .oneOriginal => ∀ h : Nonempty (singleForkAppendsChoice D p),
          let C := (Classical.choice h).val
          let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D C.base) (singleProbeSubtractedV3 D C.base)
          (J [0, 0] - J [0, 1] - J [1, 0]) / 2 =
            connectedQuadraticWith D false C 0 1 (fun X =>
              originalTestValue D (sourceFace 0 0) X.history.original (appendRestMoment X false))
        | .protectedPair => ∀ h : Nonempty (protectedAppendsChoice D p q),
          let C := (Classical.choice h).val
          let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D C.base q)
            (protectedProbeSubtractedV3 D C.base q)
          activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) =
            connectedQuadraticWith D true C 0 1 (fun X =>
              restCovarianceAt X.history
                (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
                (appendRestMoment X false) 0)

theorem activeConnectedQuadraticCornerV3_of_polarized_readout
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (readout : ActiveConnectedPolarizedReadoutV3Statement) : ActiveConnectedQuadraticCornerStatement := by
  intro D K trial domain tag p q originals
  obtain ⟨A, hA⟩ := appends.2 D K trial domain
  have h := readout D K trial domain tag p q originals A hA
  cases tag with
  | oneOriginal =>
    have hC := singleForkAppends_nonempty hA appends.1 p
    exact (oneOriginal_goal_iff_orderedJets jets normal domain hA p q hC).2 (h hC)
  | protectedPair =>
    have hC := protectedAppends_nonempty hA appends.1 originals.2.2
    exact (protectedPair_goal_iff_orderedJets jets normal domain hA p q hC).2 (h hC)

theorem scalarSourceCumulant_centeredV3 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (i j : Fin k) :
    let m := scalarPairMoment D X i j
    scalarSourceCumulant D X i j =
      (m {0, 1, 2} - m {0} * m {1, 2}) -
      (m {0, 1} - m {0} * m {1}) * m {2} -
      (m {0, 2} - m {0} * m {2}) * m {1} := by
  unfold scalarSourceCumulant
  dsimp only
  ring

theorem centeredMoments_twoScalarCopiesV3
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (a b c : S → ℝ)
    (habc : Integrable (fun z => a z * b z * c z) μ)
    (hab : Integrable (fun z => a z * b z) μ)
    (hac : Integrable (fun z => a z * c z) μ)
    (hbc : Integrable (fun z => b z * c z) μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    let m := ∫ z, a z ∂μ
    (∫ z : S × S, (a z.1 - m) * b z.1 * c z.1 ∂μ.prod μ) -
      (∫ z : S × S, ((a z.1 - m) * b z.1) * c z.2 ∂μ.prod μ) -
      (∫ z : S × S, ((a z.1 - m) * c z.1) * b z.2 ∂μ.prod μ) =
      (∫ z, a z * b z * c z ∂μ) -
      m * (∫ z, b z * c z ∂μ) -
      (∫ z, a z * b z ∂μ) * (∫ z, c z ∂μ) -
      (∫ z, a z * c z ∂μ) * (∫ z, b z ∂μ) +
      2 * m * (∫ z, b z ∂μ) * (∫ z, c z ∂μ) := by
  let m := ∫ z, a z ∂μ
  have center (f : S → ℝ) (hf : Integrable f μ)
      (haf : Integrable (fun z => a z * f z) μ) :
      (∫ z, (a z - m) * f z ∂μ) = (∫ z, a z * f z ∂μ) - m * (∫ z, f z ∂μ) := by
    simp_rw [sub_mul]
    rw [integral_sub haf (hf.const_mul m), integral_const_mul]
  have same :
      (∫ z : S × S, (a z.1 - m) * b z.1 * c z.1 ∂μ.prod μ) =
        (∫ z, a z * b z * c z ∂μ) - m * (∫ z, b z * c z ∂μ) := by
    simp_rw [mul_assoc]
    rw [integral_fun_fst (fun z => (a z - m) * (b z * c z)), probReal_univ, one_smul]
    exact center (fun z => b z * c z) hbc (by simpa only [mul_assoc] using habc)
  change (∫ z : S × S, (a z.1 - m) * b z.1 * c z.1 ∂μ.prod μ) - _ - _ = _
  rw [same, integral_prod_mul (fun z => (a z - m) * b z) c,
    integral_prod_mul (fun z => (a z - m) * c z) b, center b hb hab, center c hc hac]
  ring

end SKUpper
