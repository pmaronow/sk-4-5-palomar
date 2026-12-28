module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Definitions.Tree
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Assemblies.III.ActiveRowMixedCornerAssembly
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.FiniteStateCascadeOrder
import FourPapersCommon.FinitePiLastProduct
import QuantitativePaper.VectorInterpolationNoise
import OverlapPaper.ReplicaSourceGroupBaseline

noncomputable section
open FourPapersCommon QuantitativePaper MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal Classical
namespace SKUpper

private def ScalarOnly {D : Trial} {k : ℕ} (P : SourceTest D k) : Prop :=
  ∀ σ τ, (∀ a, σ a (probeSite D 0) = τ a (probeSite D 0)) → P σ = P τ

private def RestOnly {D : Trial} {k : ℕ} (P : SourceTest D k) : Prop :=
  ∀ σ τ, (∀ a i, i ≠ probeSite D 0 → σ a i = τ a i) → P σ = P τ

private def SplitRawTreeTest.joined {D : Trial} (X : SplitRawTreeTest D) : RawTreeTest D :=
  ⟨X.arity, X.history, fun σ => X.scalarTest σ * X.restTest σ⟩

private def SplitRawTreeTest.separated {D : Trial} (X : SplitRawTreeTest D) : Prop :=
  ScalarOnly X.scalarTest ∧ RestOnly X.restTest

private theorem sourceDefect_rest (D : Trial) (z : Level) {k : ℕ} (a b : Fin k) :
    RestOnly (fun σ => sourceDefect D z (σ a) (σ b)) := by
  intro σ τ h
  have hsite (i : Fin (D.N - 1)) : (⟨i.val, by omega⟩ : Fin ((D.N - 1) + 2)) ≠ probeSite D 0 := by
    intro e
    have he := congrArg Fin.val e
    simp [probeSite] at he
    omega
  have ha : (fun i : Fin (D.N - 1) => σ a ⟨i.val, by omega⟩) =
      fun i : Fin (D.N - 1) => τ a ⟨i.val, by omega⟩ :=
    funext fun i => h a _ (hsite i)
  have hb : (fun i : Fin (D.N - 1) => σ b ⟨i.val, by omega⟩) =
      fun i : Fin (D.N - 1) => τ b ⟨i.val, by omega⟩ :=
    funext fun i => h b _ (hsite i)
  simp only [sourceDefect, sourceRestOverlap, ha, hb]

private theorem probeProduct_scalar (D : Trial) {k : ℕ} (a b : Fin k) :
    ScalarOnly (fun σ => sourceProbeFeature D 0 (σ a) * sourceProbeFeature D 0 (σ b)) := by
  intro σ τ h
  simp only [sourceProbeFeature, h]

private theorem splitInserted_separated {D : Trial} (X : SplitRawTreeTest D)
    (hX : X.separated) (B : AddressedAppend X.history) : (X.insert B 0 false).separated := by
  unfold SplitRawTreeTest.separated SplitRawTreeTest.insert
  constructor
  · intro σ τ h
    change X.scalarTest (σ ∘ B.keep.spin) * _ = X.scalarTest (τ ∘ B.keep.spin) * _
    have he := hX.1 (σ ∘ B.keep.spin) (τ ∘ B.keep.spin) (fun a => h (B.keep.spin a))
    simp only [he]
    simp [sourcePairTest, sourceProbeFeature, h]
  · intro σ τ h
    change X.restTest (σ ∘ B.keep.spin) * _ = X.restTest (τ ∘ B.keep.spin) * _
    have he := hX.2 (σ ∘ B.keep.spin) (τ ∘ B.keep.spin) (fun a => h (B.keep.spin a))
    simp only [he]
    exact congrArg (X.restTest (τ ∘ B.keep.spin) * ·) (sourceDefect_rest D _ B.first B.second σ τ h)

private theorem splitIndependent_separated (D : Trial) (G : HistoryTree 2) :
    (splitIndependentRawTest D G 0 false).separated := by
  constructor
  · simpa only [splitIndependentRawTest, rawIndependentTest, sourcePairTest, mul_one] using
      (probeProduct_scalar D (0 : Fin 2) 1)
  · exact sourceDefect_rest D _ (0 : Fin 2) 1

private theorem splitInserted_joined {D : Trial} (X : SplitRawTreeTest D)
    (B : AddressedAppend X.history) :
    (X.insert B 0 false).joined = X.joined.insert B (sourcePairTest D 0 (sourceDefect D)) := by
  simp only [SplitRawTreeTest.insert, SplitRawTreeTest.joined, RawTreeTest.insert]
  congr 1
  funext σ
  simp only [insertedTest, sourcePairTest, restoredDefect, Bool.false_eq_true, ite_false, mul_one]
  ring

private theorem splitIndependent_joined (D : Trial) (G : HistoryTree 2) :
    (splitIndependentRawTest D G 0 false).joined =
      rawIndependentTest D G (sourcePairTest D 0 (sourceDefect D)) := by
  simp [splitIndependentRawTest, SplitRawTreeTest.joined, rawIndependentTest, sourcePairTest,
    restoredDefect]

private theorem splitSourceProduct_eq {D : Trial} (A : SourceChoices D)
    (Xs : List (SplitRawTreeTest D)) (hXs : ∀ X ∈ Xs, X.separated)
    (f : List (RawTreeTest D) → ℝ) (g : List (SplitRawTreeTest D) → ℝ)
    (h : ∀ Ys : List (SplitRawTreeTest D), (∀ Y ∈ Ys, Y.separated) →
      f (Ys.map SplitRawTreeTest.joined) = g Ys) :
    differentiateSourceProduct A 0 f (Xs.map SplitRawTreeTest.joined) =
      splitSourceProduct A 0 false g Xs := by
  induction Xs generalizing f g with
  | nil => rfl
  | cons X tail ih =>
    have hX := hXs X (List.mem_cons_self ..)
    have ht (Y) (hY : Y ∈ tail) := hXs Y (List.mem_cons_of_mem _ hY)
    simp only [List.map_cons, differentiateSourceProduct, splitSourceProduct]
    congr 1
    · have hinsert (B : AddressedAppend X.history) :
          f (X.joined.insert B (sourcePairTest D 0 (sourceDefect D)) ::
            tail.map SplitRawTreeTest.joined) = g (X.insert B 0 false :: tail) := by
        rw [← splitInserted_joined, ← List.map_cons]
        apply h
        simpa only [List.forall_mem_cons] using ⟨splitInserted_separated X hX B, ht⟩
      have hind (G : HistoryTree 2) :
          f (X.joined :: rawIndependentTest D G (sourcePairTest D 0 (sourceDefect D)) ::
            tail.map SplitRawTreeTest.joined) = g (X :: splitIndependentRawTest D G 0 false :: tail) := by
        rw [← splitIndependent_joined, ← List.map_cons, ← List.map_cons]
        apply h
        simpa only [List.forall_mem_cons] using ⟨hX, splitIndependent_separated D G, ht⟩
      simp only [sourceEvaluationFor, splitEvaluationFor, List.cons_append,
        List.nil_append, SplitRawTreeTest.joined] at hinsert hind ⊢
      congr 1
      congr
      all_goals
        funext
        simp +contextual only [hinsert, hind]
    · apply ih ht
      intro Ys hYs
      exact h (X :: Ys) (by simpa only [List.forall_mem_cons] using ⟨hX, hYs⟩)

private theorem firstJet_split {D : Trial} (A : SourceChoices D) (x : ℝ)
    (hvalue : ∀ X : SplitRawTreeTest D, X.separated → X.joined.value (sourceFace 0 x) = X.value x)
    (Xs : List (SplitRawTreeTest D)) (hXs : ∀ X ∈ Xs, X.separated) :
    sourceJet A (sourceFace 0 x) [0] (Xs.map SplitRawTreeTest.joined) =
      splitSourceJet A x false [0] Xs := by
  refine congrArg (incidentVariance D / 2 * ·) (splitSourceProduct_eq A Xs hXs _ _ ?_)
  intro Ys hYs
  simp only [sourceJet, splitSourceJet, List.map_map, Function.comp_def]
  exact congrArg List.prod (List.map_congr_left (fun Y hY => hvalue Y (hYs Y hY)))

private theorem singleForkSchedule_antitone (p : Level) : Antitone (singleForkSchedule p) := by
  intro i j hij
  obtain rfl | i := i
  · simp [singleForkSchedule]
    exact le_top
  obtain rfl | i := i
  · rcases j with _ | j
    · omega
    rcases j with _ | j
    · rfl
    exact bot_le
  obtain _ | _ | j := j
  · omega
  · omega
  · rfl

private theorem protectedSchedule_antitone {p q : Level} (hqp : q ≤ p) :
    Antitone (protectedSchedule p q) := by
  intro i j hij
  obtain rfl | rfl | rfl | i := i
  · exact le_top
  · obtain _ | _ | _ | j := j
    · omega
    · rfl
    · exact hqp
    · exact bot_le
  · obtain _ | _ | _ | j := j
    · omega
    · omega
    · rfl
    · exact bot_le
  · obtain _ | _ | _ | j := j
    · omega
    · omega
    · omega
    · rfl

private def singleForkOriginal (p : Level) : OriginalTree 2 :=
  ⟨2, singleForkTree, singleForkSchedule p, ⟨singleForkSchedule_antitone p, rfl, rfl⟩,
    singleForkLabels⟩

private def protectedOriginal (p q : Level) (hqp : q ≤ p) : OriginalTree 4 :=
  ⟨3, protectedTree, protectedSchedule p q, ⟨protectedSchedule_antitone hqp, rfl, rfl⟩,
    protectedLabels⟩

private def connectedAppendsOfRealized {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ConnectedAppends D k where
  base := H
  first := A k H
  firstGeometry := (hA k H hk).1
  second u := A (u.apply (A k H)).arity (u.apply (A k H)).after
  secondGeometry u :=
    let B := u.apply (A k H)
    (hA B.arity B.after (Nat.zero_lt_of_lt B.first.isLt)).1

private theorem singleForkAppends_nonempty {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    (p : Level) : Nonempty (singleForkAppendsChoice D p) := by
  obtain ⟨H, horiginal, hnext, hmarks, _⟩ :=
    hprescribed 2 1 (singleForkOriginal p) (fun _ => [.advance]) (by decide)
      (fun _ => ⟨1, rfl⟩)
  exact ⟨⟨connectedAppendsOfRealized hA H (by decide),
    ⟨singleForkSchedule_antitone p, horiginal⟩, hmarks 0, hnext⟩⟩

private theorem protectedAppends_nonempty {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    {p q : Level} (hqp : q ≤ p) : Nonempty (protectedAppendsChoice D p q) := by
  let paths : Fin 2 → List FieldStep := ![[.advance], [.advance, .left, .advance]]
  have hpaths (i : Fin 2) :
      ∃ d, fieldNodeDepth (protectedOriginal p q hqp).tree (paths i) = some d := by
    fin_cases i
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨H, horiginal, hnext, hmarks, _⟩ :=
    hprescribed 4 2 (protectedOriginal p q hqp) paths (by decide) hpaths
  exact ⟨⟨connectedAppendsOfRealized hA H (by decide),
    ⟨protectedSchedule_antitone hqp, horiginal⟩, hmarks 0, hmarks 1, hnext⟩⟩

private def singleForkProbe (D : Trial) : SourceTest D 2 :=
  fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def protectedProbe (D : Trial) : SourceTest D 4 :=
  fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def protectedClipTest (D : Trial) (q : Level) : SourceTest D 4 :=
  fun σ => rawProtectedTest D q false (σ 2) (σ 3)

private theorem probeTest_singleFork (D : Trial) (p q : Level) (ζ : SourceParameters)
    (G : OriginalTree 2) (hG : IsSingleForkOriginal p G) :
    probeTest D .oneOriginal p q ζ = originalTestValue D ζ G (singleForkProbe D) := by
  obtain ⟨_, rfl⟩ := hG
  have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
      singleForkSchedule p := by
    funext j
    obtain rfl | rfl | j := j <;> rfl
  unfold probeTest
  rw [hs]
  rfl

private theorem probeTest_protected (D : Trial) (p q : Level) (ζ : SourceParameters)
    (G : OriginalTree 4) (hG : IsProtectedOriginal p q G) :
    probeTest D .protectedPair p q ζ =
      originalTestValue D ζ G (fun σ => protectedProbe D σ * protectedClipTest D q σ) -
        originalTestValue D ζ G (protectedProbe D) * originalTestValue D ζ G (protectedClipTest D q) := by
  obtain ⟨_, rfl⟩ := hG
  rfl

private theorem sourceAxis_face_zero (a b x : ℝ) :
    sourceAxis (sourceFace a b) 0 x = sourceFace x b := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem protectedClip_rest (D : Trial) (q : Level) : RestOnly (protectedClipTest D q) := by
  intro σ τ h
  have he := sourceDefect_rest D q (2 : Fin 4) 3 σ τ h
  have hover : sourceRestOverlap D (σ 2) (σ 3) = sourceRestOverlap D (τ 2) (τ 3) := by
    simpa only [sourceDefect, sub_left_inj] using he
  simp only [protectedClipTest, rawProtectedTest, Bool.false_eq_true, ite_false, hover]

private theorem mixed_of_splitValues
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (splitValues : ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
      sourceTestDomain D K trial → ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ X : SplitRawTreeTest D, X.separated → X.joined.value (sourceFace 0 x) = X.value x) :
    ActiveMixedFirstSplitStatement := by
  classical
  intro D K trial hD tag p q horiginal x hx
  obtain ⟨B, hB⟩ := appends.2 D K trial hD
  have hchoices : Nonempty (realizedChoices D) := ⟨⟨B, hB⟩⟩
  let A := (Classical.choice hchoices).val
  have hA : RealizedSourceChoices D A := (Classical.choice hchoices).property
  have slope (Xs : List (SplitRawTreeTest D))
      (hp : ∀ X ∈ Xs, 0 < X.arity) (hs : ∀ X ∈ Xs, X.separated) :
      HasDerivWithinAt (fun t => sourceJet A (sourceFace t x) [] (Xs.map SplitRawTreeTest.joined))
        (splitSourceJet A x false [0] Xs) (Icc 0 1) 0 := by
    have hpos : ∀ X ∈ Xs.map SplitRawTreeTest.joined, 0 < X.arity := by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
      exact hp Y hY
    have h := Marked.sourceSlopes_of_frozen jets D K trial hD A hA
      (Xs.map SplitRawTreeTest.joined) hpos [] (sourceFace 0 x) 0 (by simp)
    have hzero : ((sourceFace 0 x 0 : Level) : ℝ) = 0 := by
      change (sourceParameter 0 : ℝ) = 0
      simp [sourceParameter]
    simpa only [List.nil_append, firstJet_split A x (splitValues D K trial hD x hx) Xs hs,
      sourceAxis_face_zero, hzero] using h
  have hunique := uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one)
  unfold activeSplitCorner chooseSourceValue
  rw [dite_eq_left hchoices]
  change derivWithin (fun t => activeRowValue D tag p q t x) (Icc 0 1) 0 = _
  cases tag with
  | oneOriginal =>
    have hchoice := singleForkAppends_nonempty hA appends.1 p
    simp only [dite_eq_left hchoice]
    let H := (Classical.choice hchoice).val.base
    have hH : IsSingleForkOriginal p H.original := (Classical.choice hchoice).property.1
    let X : SplitRawTreeTest D := ⟨2, H, singleForkProbe D, fun _ => 1⟩
    have hX : X.separated := ⟨probeProduct_scalar D 0 1, fun _ _ _ => rfl⟩
    have hd := (slope [X] (by simp [X]) (by simpa only [List.forall_mem_singleton] using hX))
    change _ = splitSourceJet A x false [0] [X]
    rw [← hd.derivWithin hunique]
    congr 1
    funext t
    rw [activeRowValue, probeTest_singleFork D p q _ H.original hH]
    simp [X, sourceJet, SplitRawTreeTest.joined, RawTreeTest.value]
  | protectedPair =>
    have hchoice := protectedAppends_nonempty hA appends.1 horiginal.2.2
    simp only [dite_eq_left hchoice]
    let H := (Classical.choice hchoice).val.base
    have hH : IsProtectedOriginal p q H.original := (Classical.choice hchoice).property.1
    let X : SplitRawTreeTest D := ⟨4, H, protectedProbe D, protectedClipTest D q⟩
    let Y : SplitRawTreeTest D := ⟨4, H, protectedProbe D, fun _ => 1⟩
    let Z : SplitRawTreeTest D := ⟨4, H, fun _ => 1, protectedClipTest D q⟩
    have hProbe : ScalarOnly (protectedProbe D) := probeProduct_scalar D 0 1
    have hX : X.separated := ⟨hProbe, protectedClip_rest D q⟩
    have hY : Y.separated := ⟨hProbe, fun _ _ _ => rfl⟩
    have hZ : Z.separated := ⟨fun _ _ _ => rfl, protectedClip_rest D q⟩
    have hd1 := slope [X] (by simp [X]) (by simpa only [List.forall_mem_singleton] using hX)
    have hd2 := slope [Y, Z] (by simp [Y, Z]) (by simpa only [List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true] using ⟨hY, hZ⟩)
    change _ = splitSourceJet A x false [0] [X] - splitSourceJet A x false [0] [Y, Z]
    rw [← (hd1.sub hd2).derivWithin hunique]
    congr 1
    funext t
    rw [activeRowValue, probeTest_protected D p q _ H.original hH]
    simp [X, Y, Z, sourceJet, SplitRawTreeTest.joined, RawTreeTest.value]

namespace InactiveProbe

open SpinGlass.AT

private def rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) : Field m →L[ℝ] Field m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => Real.sqrt (v i : ℝ) * z i)
      map_add' := by
        intro z w
        ext i
        simp [mul_add]
      map_smul' := by
        intro c z
        ext i
        simp [mul_left_comm] }

@[simp] private theorem rowGaussianDiagonal_apply {m : ℕ} (v : Fin m → ℝ≥0)
    (z : Field m) (i : Fin m) :
    rowGaussianDiagonal v z i = Real.sqrt (v i : ℝ) * z i := rfl

private def rowGaussianEnergy (m : ℕ) : Field m →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun σ => ∑ i, x i * Paper.spinSign (σ i))
      map_add' := by
        intro x y
        ext σ
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext σ
        simp [Finset.mul_sum, mul_assoc] }

@[simp] private theorem rowGaussianEnergy_apply {m : ℕ} (x : Field m) (σ : Configuration m) :
    rowGaussianEnergy m x σ = ∑ i, x i * Paper.spinSign (σ i) := rfl

private theorem map_rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) :
    (stdGaussian (Field m)).map (fun z => WithLp.ofLp (rowGaussianDiagonal v z)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hscale (i : Fin m) :
      (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v i : ℝ) * z) = gaussianReal 0 (v i) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt (v i).coe_nonneg]
  let D : (Fin m → ℝ) → (Fin m → ℝ) := fun z i => Real.sqrt (v i : ℝ) * z i
  have hD : Measurable D := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  change (stdGaussian (Field m)).map (D ∘ WithLp.ofLp) = _
  rw [← Measure.map_map hD (WithLp.measurable_ofLp 2 _), stdGaussian_map_ofLp]
  simpa only [hscale, D] using
    (Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (f := fun i (z : ℝ) => Real.sqrt (v i : ℝ) * z) (fun _ => by fun_prop))

private theorem map_rowWienerIncrement {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map
      (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable)]
  simp_rw [(Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _).map_eq]

private theorem rowWienerLogAverage_eq_gaussian {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (mass : ℝ) (F : (Fin m → ℝ) → ℝ) (hF : Measurable F) :
    OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
        (fun w => F (edgeField R a x w b)) =
      OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass
        (fun z => F (x + WithLp.ofLp
          (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal) z))) := by
  let v : Fin m → ℝ≥0 := fun i => (R.clock i b - R.clock i a).toNNReal
  let W : VectorBrownianSample m → (Fin m → ℝ) :=
    fun w i => Paper.canonicalBrownian (v i) (w i)
  let G : Field m → (Fin m → ℝ) := fun z => WithLp.ofLp (rowGaussianDiagonal v z)
  have hW : Measurable W :=
    Measurable.of_eval fun i => (Paper.measurable_canonicalBrownian (v i)).comp
      (measurable_pi_apply i)
  have hG : Measurable G :=
    (WithLp.measurable_ofLp 2 _).comp (rowGaussianDiagonal v).continuous.measurable
  have h : Measurable (fun z : Fin m → ℝ => F (x + z)) :=
    hF.comp (measurable_const.add measurable_id)
  change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass (fun w => F (x + W w)) =
    OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass (fun z => F (x + G z))
  rw [← OverlapPaper.sourceLogAverage_map _ W hW mass _ h, map_rowWienerIncrement,
    ← map_rowGaussianDiagonal, OverlapPaper.sourceLogAverage_map _ G hG mass _ h]

private def rowGaussianInput {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Field m →L[ℝ] FiniteStateField (Configuration m) :=
  (rowGaussianEnergy m).comp (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal))

private theorem markedGridPotential_eq_finiteStateGaussianTerminalCascade {m : ℕ}
    (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x =
      finiteStateGaussianTerminalCascade (rowEnergy R g 0)
        (fun l => Paper.parisiCDF R.μ (q (l + 1)))
        (fun l => rowGaussianInput R (q (l + 1)) (q l)) j
        (rowGaussianEnergy m (WithLp.toLp 2 x)) := by
  induction j generalizing x with
  | zero =>
    simp [markedGridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
      gtStateLogPartition, gtStatePartition, rowEnergy]
  | succ j ih =>
    let mass := Paper.parisiCDF R.μ (q (j + 1))
    let a := q (j + 1)
    let b := q j
    let F := markedGridPotential R g q j
    change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
      (fun w => F (edgeField R a x w b)) = _
    rw [rowWienerLogAverage_eq_gaussian R a b x mass F (measurable_markedGridPotential R g q j)]
    unfold finiteStateGaussianTerminalCascade
    rw [finiteStateGaussianCascade]
    unfold finiteStateGaussianStep
    congr 1
    funext z
    dsimp only [F, a, b]
    rw [ih]
    congr 1
    rw [rowGaussianInput, ContinuousLinearMap.comp_apply, ← map_add]
    rfl

private theorem rowGaussianInput_single {m : ℕ} (R : CascadeRow m) (a b : Level)
    (i : Fin m) (σ : Configuration m) :
    rowGaussianInput R a b (EuclideanSpace.single i 1) σ =
      Real.sqrt ((R.clock i b - R.clock i a).toNNReal : ℝ) * Paper.spinSign (σ i) := by
  rw [rowGaussianInput, ContinuousLinearMap.comp_apply, rowGaussianEnergy_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem rowGaussianInput_covariance {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (rowGaussianInput R a b) σ τ =
      ∑ i, (R.clock i b - R.clock i a) * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro i _
  have hi := sub_nonneg.mpr (hc i hab)
  rw [rowGaussianInput_single, rowGaussianInput_single, Real.coe_toNNReal _ hi]
  calc
    _ = (Real.sqrt (R.clock i b - R.clock i a)) ^ 2 *
          Paper.spinSign (σ i) * Paper.spinSign (τ i) := by ring
    _ = _ := by rw [Real.sq_sqrt hi]

private theorem rowGaussianStep_split {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    (mass : ℝ) (F : FiniteStateField (Configuration m) → ℝ) {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    finiteStateGaussianStep mass (rowGaussianInput R a b)
        (finiteStateGaussianStep mass (rowGaussianInput R b c) F) =
      finiteStateGaussianStep mass (rowGaussianInput R a c) F := by
  funext H
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ F hF H
  intro σ τ
  rw [rowGaussianInput_covariance R hc (hab.trans hbc),
    rowGaussianInput_covariance R hc hab, rowGaussianInput_covariance R hc hbc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem gridPotential_eq_markedGridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x = markedGridPotential R g (rowGridLevel a n) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, markedGridPotential, rowGridLevel, ih]
    rfl

private theorem gaussianStep_mass_mono {m : ℕ} (A : Field m →L[ℝ] FiniteStateField (Configuration m))
    (F : FiniteStateField (Configuration m) → ℝ) {L : ℝ≥0} (hF : LipschitzWith L F)
    (H : FiniteStateField (Configuration m)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    finiteStateGaussianStep a A F H ≤ finiteStateGaussianStep b A F H := by
  have hb : 0 < b := ha.trans_le hab
  let f (c : ℝ) (z : Field m) := Real.exp (c * F (H + A z))
  have hf (c : ℝ) : Integrable (f c) (stdGaussian (Field m)) :=
    integrable_exp_finiteStateGaussian_lipschitz F hF A H c
  have hp (c : ℝ) : 0 < ∫ z, f c z ∂stdGaussian (Field m) := integral_exp_pos (hf c)
  have he (z : Field m) : f b z ^ (a / b) = f a z := by
    rw [show f b z = Real.exp (b * F (H + A z)) from rfl, ← Real.exp_mul]
    congr 1
    field_simp
  have hj := (Real.concaveOn_rpow (div_nonneg ha.le hb.le) ((div_le_one hb).2 hab)).le_map_integral
    (Real.continuous_rpow_const (div_nonneg ha.le hb.le)).continuousOn isClosed_Ici
    (Eventually.of_forall (fun z : Field m => show 0 ≤ f b z from (Real.exp_pos _).le)) (hf b)
    (by simpa only [Function.comp_def, he] using hf a)
  have hj' : (∫ z, f a z ∂stdGaussian (Field m)) ≤
      (∫ z, f b z ∂stdGaussian (Field m)) ^ (a / b) := by
    simpa only [Function.comp_def, he] using hj
  have hh := Real.log_le_log (hp a) hj'
  rw [Real.log_rpow (hp b)] at hh
  simp only [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, ha.ne', hb.ne', ite_false]
  change Real.log (∫ z, f a z ∂stdGaussian (Field m)) / a ≤
    Real.log (∫ z, f b z ∂stdGaussian (Field m)) / b
  apply (div_le_iff₀ ha).2
  exact hh.trans_eq (by ring)

private theorem grid_antitone (a : Level) (n : ℕ) : Antitone (rowGridLevel a n) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem grid_double (a : Level) (n j : ℕ) :
    rowGridLevel a (2 * n) (2 * j) = rowGridLevel a n j := by
  unfold rowGridLevel
  congr 1
  push_cast
  by_cases h : (n : ℝ) = 0
  · simp [h]
  · field_simp

private theorem finiteStateGaussianTerminalCascade_zero_eq {m : ℕ}
    (V : Configuration m → ℝ)
    (c₁ c₂ : ℕ → ℝ)
    (A₁ A₂ : ℕ → (Field m →L[ℝ] FiniteStateField (Configuration m)))
    (H : FiniteStateField (Configuration m)) :
    finiteStateGaussianTerminalCascade V c₁ A₁ 0 H =
      finiteStateGaussianTerminalCascade V c₂ A₂ 0 H := by
  simp only [finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]

private theorem finiteStateGaussianTerminalCascade_succ {m : ℕ}
    (V : Configuration m → ℝ)
    (c : ℕ → ℝ)
    (A : ℕ → (Field m →L[ℝ] FiniteStateField (Configuration m)))
    (j : ℕ) :
    finiteStateGaussianTerminalCascade V c A (j + 1) =
      finiteStateGaussianStep (c j) (A j) (finiteStateGaussianTerminalCascade V c A j) := rfl

private theorem terminalCascade_double_le {m : ℕ}
    (V : Configuration m → ℝ)
    (c : Level → ℝ) (hcpos : ∀ q, 0 < c q) (hcmono : Monotone c)
    (A : Level → Level → (Field m →L[ℝ] FiniteStateField (Configuration m)))
    (hsplit : ∀ {a b d : Level}, a ≤ b → b ≤ d → ∀ (mass : ℝ)
      (F : FiniteStateField (Configuration m) → ℝ), LipschitzWith 1 F →
      finiteStateGaussianStep mass (A a b) (finiteStateGaussianStep mass (A b d) F) =
        finiteStateGaussianStep mass (A a d) F)
    (g₁ g₂ : ℕ → Level) (hg₂ : Antitone g₂) (hpair : ∀ j, g₂ (2 * j) = g₁ j)
    (j : ℕ) (H : FiniteStateField (Configuration m)) :
    finiteStateGaussianTerminalCascade V (fun k => c (g₁ (k + 1))) (fun k => A (g₁ (k + 1)) (g₁ k)) j H ≤
      finiteStateGaussianTerminalCascade V (fun k => c (g₂ (k + 1))) (fun k => A (g₂ (k + 1)) (g₂ k)) (2 * j) H := by
  let U₁ := finiteStateGaussianTerminalCascade V (fun k => c (g₁ (k + 1))) (fun k => A (g₁ (k + 1)) (g₁ k))
  let U₂ := finiteStateGaussianTerminalCascade V (fun k => c (g₂ (k + 1))) (fun k => A (g₂ (k + 1)) (g₂ k))
  have hlip₁ (k : ℕ) : LipschitzWith 1 (U₁ k) :=
    finiteStateGaussianTerminalCascade_lipschitz V _ (fun _ => (hcpos _).le) _ k
  have hlip₂ (k : ℕ) : LipschitzWith 1 (U₂ k) :=
    finiteStateGaussianTerminalCascade_lipschitz V _ (fun _ => (hcpos _).le) _ k
  have hstep₁ (k : ℕ) : U₁ (k + 1) =
      finiteStateGaussianStep (c (g₁ (k + 1))) (A (g₁ (k + 1)) (g₁ k)) (U₁ k) :=
    finiteStateGaussianTerminalCascade_succ V _ _ k
  have hstep₂ (k : ℕ) : U₂ (k + 1) =
      finiteStateGaussianStep (c (g₂ (k + 1))) (A (g₂ (k + 1)) (g₂ k)) (U₂ k) :=
    finiteStateGaussianTerminalCascade_succ V _ _ k
  change U₁ j H ≤ U₂ (2 * j) H
  induction j generalizing H with
  | zero =>
    rw [Nat.mul_zero]
    exact le_of_eq (finiteStateGaussianTerminalCascade_zero_eq V
      (fun k => c (g₁ (k + 1))) (fun k => c (g₂ (k + 1)))
      (fun k => A (g₁ (k + 1)) (g₁ k)) (fun k => A (g₂ (k + 1)) (g₂ k)) H)
  | succ j ih =>
    let l := g₂ (2 * j + 2)
    let r := g₂ (2 * j)
    let t := g₂ (2 * j + 1)
    have hlt : l ≤ t := hg₂ (by omega)
    have htr : t ≤ r := hg₂ (by omega)
    have hl : l = g₁ (j + 1) := by
      dsimp only [l]
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, hpair]
    have hr : r = g₁ j := hpair j
    have hsingle : U₁ (j + 1) H = finiteStateGaussianStep (c l) (A l r) (U₁ j) H := by
      rw [hl, hr]
      exact congrFun (hstep₁ j) H
    have hdouble : U₂ (2 * (j + 1)) H =
        finiteStateGaussianStep (c l) (A l t)
          (finiteStateGaussianStep (c t) (A t r) (U₂ (2 * j))) H := by
      have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      have h2 : (2 * j + 1) + 1 = 2 * j + 2 := by omega
      rw [h1, hstep₂ (2 * j + 1), hstep₂ (2 * j), h2]
    let P := finiteStateGaussianStep (c l) (A t r) (U₁ j)
    let Q := finiteStateGaussianStep (c t) (A t r) (U₂ (2 * j))
    have hP : LipschitzWith 1 P :=
      finiteStateGaussianStep_lipschitz _ (hlip₁ j) (c l) (hcpos l).le (A t r)
    have hQ : LipschitzWith 1 Q :=
      finiteStateGaussianStep_lipschitz _ (hlip₂ (2 * j)) (c t) (hcpos t).le (A t r)
    have hPQ (Y) : P Y ≤ Q Y :=
      (finiteStateGaussianStep_mono (c l) (hcpos l).le (A t r) _ _
        (hlip₁ j) (hlip₂ (2 * j)) ih Y).trans
        (gaussianStep_mass_mono (A t r) _ (hlip₂ (2 * j)) Y (hcpos l) (hcmono hlt))
    calc
      U₁ (j + 1) H = finiteStateGaussianStep (c l) (A l r) (U₁ j) H := hsingle
      _ = finiteStateGaussianStep (c l) (A l t) P H :=
        (congrFun (hsplit hlt htr (c l) (U₁ j) (hlip₁ j)) H).symm
      _ ≤ finiteStateGaussianStep (c l) (A l t) Q H :=
        finiteStateGaussianStep_mono (c l) (hcpos l).le (A l t) P Q hP hQ hPQ H
      _ = U₂ (2 * (j + 1)) H := hdouble.symm

private theorem dyadicPotential_monotone {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    Monotone (fun n : ℕ => gridPotential R g a (2 ^ n) (2 ^ n) x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [gridPotential_eq_markedGridPotential, markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    gridPotential_eq_markedGridPotential, markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    pow_succ']
  exact terminalCascade_double_le (rowEnergy R g 0)
    (fun q => Paper.parisiCDF R.μ q)
    (fun q => hs.trans_le (scalarFloor_cdf_lower hμ q.property.1))
    (fun _ _ h => Paper.parisiCDF_monotone R.μ h)
    (rowGaussianInput R)
    (fun hab hbc mass F hF => rowGaussianStep_split R hc hab hbc mass F hF)
    (rowGridLevel a (2 ^ n)) (rowGridLevel a (2 * 2 ^ n))
    (grid_antitone a (2 * 2 ^ n)) (grid_double a (2 ^ n))
    (2 ^ n) (rowGaussianEnergy m (WithLp.toLp 2 x))

private theorem dyadicPotential_bddAbove {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    BddAbove (range (fun n : ℕ => gridPotential R g a (2 ^ n) (2 ^ n) x)) := by
  use rowAnnealedTail R g a x
  rintro _ ⟨n, rfl⟩
  have hk : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : rowGridLevel a (2 ^ n) (2 ^ n) = a := by
    unfold rowGridLevel
    rw [mul_div_cancel_right₀ _ (by exact_mod_cast hk), sub_sub_cancel, projIcc_val]
  simpa only [he] using gridPotential_le_rowAnnealedTail R hc g a (2 ^ n) (2 ^ n) x

private theorem dyadicPotential_tendsto_monotone {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun n : ℕ => gridPotential R g a (2 ^ n) (2 ^ n) x) atTop (𝓝 (rowPotential R g a x)) := by
  have h := tendsto_atTop_ciSup
    (dyadicPotential_monotone R hc hs hμ g a x)
    (dyadicPotential_bddAbove R hc g a x)
  unfold rowPotential
  rw [h.limUnder_eq]
  exact h

private def scalarVec {n : ℕ} {E : Type*} (i : Fin (n + 1)) (z : Fin (n + 1) → E) : Fin 1 → E :=
  fun _ => z i

private def restVec {n : ℕ} {E : Type*} (i : Fin (n + 1)) (z : Fin (n + 1) → E) : Fin n → E :=
  fun j => z (i.succAbove j)

private def splitVec {n : ℕ} {E : Type*} [MeasurableSpace E] (i : Fin (n + 1)) :
    (Fin (n + 1) → E) ≃ᵐ (Fin 1 → E) × (Fin n → E) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => E) i).trans
    ((MeasurableEquiv.funUnique (Fin 1) E).symm.prodCongr (MeasurableEquiv.refl _))

@[simp] private theorem splitVec_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    (i : Fin (n + 1)) (v : Fin (n + 1) → E) :
    splitVec i v = (scalarVec i v, restVec i v) := rfl

private theorem measurePreserving_splitVec {n : ℕ} {E : Type*} [MeasurableSpace E]
    (P : Measure E) [SigmaFinite P] (i : Fin (n + 1)) :
    MeasurePreserving (splitVec i) (Measure.pi (fun _ : Fin (n + 1) => P))
      ((Measure.pi (fun _ : Fin 1 => P)).prod (Measure.pi (fun _ : Fin n => P))) := by
  exact (((measurePreserving_funUnique P (Fin 1)).symm
    (MeasurableEquiv.funUnique (Fin 1) E)).prod
    (MeasurePreserving.id (Measure.pi (fun _ : Fin n => P)))).comp
      (measurePreserving_piFinSuccAbove (fun _ => P) i)

private def restEdge {n : ℕ} (i : Fin (n + 1)) : Edge n ↪ Edge (n + 1) :=
  { toFun := fun e => ⟨(i.succAbove e.val.1, i.succAbove e.val.2),
      i.strictMono_succAbove e.property⟩
    inj' := fun _ _ h => Subtype.ext (Prod.ext
      (i.succAbove_right_injective (congrArg (fun e : Edge (n + 1) => e.val.1) h))
      (i.succAbove_right_injective (congrArg (fun e : Edge (n + 1) => e.val.2) h))) }

private def scalarRow {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1)) : CascadeRow 1 :=
  ⟨R.μ, R.s, fun _ => 0, fun _ => 0, fun _ => R.clock i⟩

private def restRow {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1)) : CascadeRow n :=
  ⟨R.μ, R.s, R.bondVar ∘ restEdge i, R.bondShift ∘ restEdge i, R.clock ∘ i.succAbove⟩

private def restDisorder {n : ℕ} (i : Fin (n+1)) (g : Couplings (n+1)) : Couplings n :=
  g ∘ restEdge i

private def Isolated {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1)) : Prop :=
  ∀ e : Edge (n+1), e.val.1 = i ∨ e.val.2 = i → R.bondVar e = 0 ∧ R.bondShift e = 0

private theorem isolated_energy {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) (σ : Configuration (n+1)) :
    rowEnergy R g x σ =
      rowEnergy (scalarRow R i) 0 (scalarVec i x) (scalarVec i σ) +
      rowEnergy (restRow R i) (restDisorder i g) (restVec i x) (restVec i σ) := by
  classical
  have hfield : (∑ j, x j * Paper.spinSign (σ j)) =
      x i * Paper.spinSign (σ i) + ∑ j : Fin n, x (i.succAbove j) * Paper.spinSign (σ (i.succAbove j)) :=
    Fin.sum_univ_succAbove _ i
  let b (e : Edge (n+1)) := (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
    Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  have hb : (∑ e : Edge (n+1), b e) = ∑ e : Edge n, b (restEdge i e) := by
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hz : e.val.1 = i ∨ e.val.2 = i := by
      by_contra! h
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq h.1
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq h.2
      have huv : u < v := by
        apply i.strictMono_succAbove.lt_iff_lt.mp
        rw [hu, hv]
        exact e.property
      exact he (Finset.mem_map.mpr ⟨⟨(u,v),huv⟩, Finset.mem_univ _, Subtype.ext (Prod.ext hu hv)⟩)
    simp [b, (hi e hz).1, (hi e hz).2]
  unfold rowEnergy at *
  simp only [hfield, scalarRow, scalarVec, Fin.sum_univ_one, Real.sqrt_zero, Pi.zero_apply,
    zero_mul, add_zero, Finset.sum_const_zero]
  change (_ + _) + (∑ e, b e) = _ + (_ + ∑ e, b (restEdge i e))
  rw [hb, add_assoc]
  rfl

private theorem isolated_partition {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (∑ σ : Configuration (n+1), Real.exp (rowEnergy R g x σ)) =
      (∑ s : Configuration 1, Real.exp (rowEnergy (scalarRow R i) 0 (scalarVec i x) s)) *
      (∑ t : Configuration n, Real.exp (rowEnergy (restRow R i) (restDisorder i g) (restVec i x) t)) := by
  classical
  trans (∑ z : Configuration 1 × Configuration n,
      Real.exp (rowEnergy (scalarRow R i) 0 (scalarVec i x) z.1) *
        Real.exp (rowEnergy (restRow R i) (restDisorder i g) (restVec i x) z.2))
  · apply Fintype.sum_equiv (splitVec i).toEquiv
    intro σ
    rw [isolated_energy R i hi, Real.exp_add]
    rfl
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

private theorem grid_exp_integrable {m : ℕ} (R : CascadeRow m)
    (hclock : ∀ i, Monotone (R.clock i)) (g : Couplings m)
    (u : Level) (n j : ℕ) (a : Level) (x : Fin m → ℝ) (c : ℝ) (hc : c ∈ Icc 0 1) :
    Integrable (fun w => Real.exp (c * gridPotential R g u n j
        (edgeField R a x w (rowGridLevel u n j)))) (vectorBrownianMeasure m) := by
  let b := rowGridLevel u n j
  by_cases h : a ≤ b
  · apply ((rowAnnealed_brownian_tail R hclock g a b h x).1).mono'
    · have harg : Measurable (fun w : VectorBrownianSample m => (g,u,edgeField R a x w b)) :=
        measurable_const.prodMk (measurable_const.prodMk
          ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)))
      have hfun : Measurable (fun w => gridPotential R g u n j (edgeField R a x w b)) :=
        (Marked.measurable_gridPotential R (fun i => (hclock i).measurable) n j).comp harg
      exact (hfun.const_mul c).exp.aestronglyMeasurable
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left
          (gridPotential_le_rowAnnealedTail R hclock g u n j _) hc.1).trans
          (mul_le_of_le_one_left (rowAnnealedTail_nonneg R hclock g b _) hc.2)
  · have he (w : VectorBrownianSample m) : edgeField R a x w b = x := by
      funext i
      have hneg := sub_nonpos.mpr (hclock i (le_of_not_ge h))
      simp [edgeField, Real.toNNReal_of_nonpos hneg]
    change Integrable (fun w => Real.exp (c * gridPotential R g u n j (edgeField R a x w b))) _
    simp only [he]
    exact integrable_const _

private theorem isolated_grid {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (hclock : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s)
    (hμ : R.μ ∈ scalarFloor R.s) (g : Couplings (n+1))
    (a : Level) (N j : ℕ) (x : Fin (n+1) → ℝ) :
    gridPotential R g a N j x =
      gridPotential (scalarRow R i) 0 a N j (scalarVec i x) +
      gridPotential (restRow R i) (restDisorder i g) a N j (restVec i x) := by
  let S := scalarRow R i
  let Q := restRow R i
  let f := restDisorder i g
  induction j generalizing x with
  | zero =>
    simp only [gridPotential, isolated_partition R i hi g x]
    exact Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  | succ j ih =>
    let l := rowGridLevel a N (j+1)
    let r := rowGridLevel a N j
    let c := Paper.parisiCDF R.μ l
    let Fs (w : VectorBrownianSample 1) := Real.exp
      (c * gridPotential S 0 a N j (edgeField S l (scalarVec i x) w r))
    let Fr (w : VectorBrownianSample n) := Real.exp
      (c * gridPotential Q f a N j (edgeField Q l (restVec i x) w r))
    have hc : 0 < c := hs.trans_le (scalarFloor_cdf_lower hμ l.property.1)
    have hsplit (w : VectorBrownianSample (n+1)) :
        Real.exp (c * gridPotential R g a N j (edgeField R l x w r)) =
          Fs (scalarVec i w) * Fr (restVec i w) := by
      rw [ih, mul_add, Real.exp_add]
      rfl
    have hI : (∫ w, Real.exp (c * gridPotential R g a N j (edgeField R l x w r))
          ∂vectorBrownianMeasure (n+1)) =
        (∫ w, Fs w ∂vectorBrownianMeasure 1) * (∫ w, Fr w ∂vectorBrownianMeasure n) := by
      simp only [hsplit]
      let e : VectorBrownianSample (n+1) ≃ᵐ
          VectorBrownianSample 1 × VectorBrownianSample n := splitVec i
      have he : MeasurePreserving e (vectorBrownianMeasure (n+1))
          ((vectorBrownianMeasure 1).prod (vectorBrownianMeasure n)) :=
        measurePreserving_splitVec Paper.canonicalBrownianMeasure i
      calc
        _ = ∫ z, Fs z.1 * Fr z.2 ∂(vectorBrownianMeasure 1).prod (vectorBrownianMeasure n) :=
          he.integral_comp' _
        _ = _ := integral_prod_mul Fs Fr
    have hmem : c ∈ Icc (0 : ℝ) 1 := ⟨hc.le, Paper.parisiCDF_le_one _ _⟩
    have hsI : 0 < ∫ w, Fs w ∂vectorBrownianMeasure 1 :=
      integral_exp_pos (grid_exp_integrable S (fun _ => hclock i) 0 a N j l _ c hmem)
    have hrI : 0 < ∫ w, Fr w ∂vectorBrownianMeasure n :=
      integral_exp_pos (grid_exp_integrable Q (fun k => hclock (i.succAbove k)) f a N j l _ c hmem)
    change (if c = 0 then _ else
      Real.log (∫ w, Real.exp (c * gridPotential R g a N j (edgeField R l x w r))
        ∂vectorBrownianMeasure (n+1)) / c) =
      (if c = 0 then _ else Real.log (∫ w, Fs w ∂vectorBrownianMeasure 1) / c) +
      (if c = 0 then _ else Real.log (∫ w, Fr w ∂vectorBrownianMeasure n) / c)
    simp only [ite_eq_right hc.ne']
    rw [hI, Real.log_mul hsI.ne' hrI.ne', add_div]

private theorem isolated_potential {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (hclock : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s)
    (hμ : R.μ ∈ scalarFloor R.s) (g : Couplings (n+1)) (a : Level) (x : Fin (n+1) → ℝ) :
    rowPotential R g a x =
      rowPotential (scalarRow R i) 0 a (scalarVec i x) +
      rowPotential (restRow R i) (restDisorder i g) a (restVec i x) := by
  apply tendsto_nhds_unique (dyadicPotential_tendsto_monotone R hclock hs hμ g a x)
  refine Filter.Tendsto.congr' (.of_forall fun k => (isolated_grid R i hi hclock hs hμ g a _ _ x).symm) ?_
  exact (dyadicPotential_tendsto_monotone (scalarRow R i) (fun _ => hclock i) hs hμ 0 a _).add
    (dyadicPotential_tendsto_monotone (restRow R i) (fun k => hclock (i.succAbove k)) hs hμ _ a _)

private theorem sourceTestDomain_positiveTime {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem monotoneOn_gapInterpolation {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  let E := fun x => if x ∈ A then f x else f (l x) + (x - l x) / (r x - l x) * (f (r x) - f (l x))
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f (l x) ≤ E x ∧ E x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [E, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      simp only [E, ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  change MonotoneOn E (Icc 0 1)
  intro x hx y hy hxy
  by_cases h : ∃ a ∈ A, a ∈ Icc x y
  · obtain ⟨a, ha, haxy⟩ := h
    have hxle : r x ≤ a := (hr x hx).2 ⟨ha, haxy.1⟩
    have hyle : a ≤ l y := (hl y hy).2 ⟨ha, haxy.2⟩
    exact (hspan x hx).2.trans ((hf (hr x hx).1.1 (hl y hy).1.1 (hxle.trans hyle)).trans
      (hspan y hy).1)
  · have hxA : x ∉ A := fun h' => h ⟨x, h', le_rfl, hxy⟩
    have hyA : y ∉ A := fun h' => h ⟨y, h', hxy, le_rfl⟩
    have hL : A ∩ Iic x = A ∩ Iic y := by
      refine le_antisymm (fun a ha => ⟨ha.1, ha.2.trans hxy⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, h', ha.2⟩)⟩
    have hR : A ∩ Ici y = A ∩ Ici x := by
      refine le_antisymm (fun a ha => ⟨ha.1, hxy.trans ha.2⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, ha.2, h'⟩)⟩
    have hl' : l x = l y := congrArg sSup hL
    have hr' : r y = r x := congrArg sInf hR
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [E, ite_eq_right hxA, ite_eq_right hyA, ← hl', hr']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · rfl
  have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
  have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
  by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
  · simp [anchorMean, h₀, h₁]
  · simp [anchorMean, h₀, h₁, hy₀, (hmem _).1]
  · simp [anchorMean, h₀, h₁, hx₁, (hmem _).2]
  · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
      hmono (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)

private theorem extendedMean_monotone (D : Trial) (hρ : 0 < D.ρ) : Monotone (extendedMean D) := by
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hm := monotoneOn_gapInterpolation hcompact (by simp [clockAnchors]) (by simp [clockAnchors])
    ((anchorMean_monotoneOn D hρ).mono hsub)
  exact fun q r hqr => hm q.property r.property hqr

private theorem bind_withDensity_pair {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (f : A → ℝ≥0∞) (g : A × B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).bind (fun a => (ν.withDensity (fun b => g (a,b))).map (Prod.mk a)) =
      (μ.prod ν).withDensity (fun z => f z.1 * g z) := by
  let Q := fun a => (ν.withDensity (fun b => g (a,b))).map (Prod.mk a)
  have hQ_apply (a : A) (S : Set (A × B)) (hS : MeasurableSet S) :
      Q a S = ∫⁻ b, S.indicator g (a,b) ∂ν := by
    have hm : Measurable (Prod.mk a : B → A × B) := measurable_const.prodMk measurable_id
    unfold Q
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), ← lintegral_indicator (hm hS)]
    apply lintegral_congr
    intro b
    rfl
  have hQ : Measurable Q := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [hQ_apply _ S hS]
    exact (hg.indicator hS).lintegral_prod_right'
  change (μ.withDensity f).bind Q = _
  apply Measure.ext
  intro S hS
  have hm : Measurable (fun a => Q a S) := (Measure.measurable_coe hS).comp hQ
  have hprod : Measurable (fun z : A × B => f z.1 * g z) := (hf.comp measurable_fst).mul hg
  rw [Measure.bind_apply hS hQ.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hf hm,
    withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_prod _ (hprod.indicator hS).aemeasurable]
  apply lintegral_congr
  intro a
  have hsection : Measurable (fun b : B => S.indicator g (a,b)) :=
    (hg.indicator hS).comp (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply, hQ_apply a S hS, ← lintegral_const_mul _ hsection]
  apply lintegral_congr
  intro b
  by_cases h : (a,b) ∈ S <;> simp [h]

private theorem sourceClock_monotone (D : Trial) (hρ : 0 < D.ρ) (ζ : SourceParameters)
    (i : Fin ((D.N - 1) + 2)) : Monotone ((twoProbeRow D ζ).clock i) := by
  intro a b hab
  have hfield : fieldSpeed D.β D.ρ * (a : ℝ) ≤ fieldSpeed D.β D.ρ * (b : ℝ) :=
    mul_le_mul_of_nonneg_left hab (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hext := extendedMean_monotone D hρ hab
  simp only [twoProbeRow]
  have hp (c : Fin 2) : (1 - (ζ c : ℝ)) * incidentVariance D * extendedMean D a ≤
      (1 - (ζ c : ℝ)) * incidentVariance D * extendedMean D b :=
    mul_le_mul_of_nonneg_left hext
      (mul_nonneg (sub_nonneg.mpr (ζ c).property.2) (Marked.incidentVariance_nonneg D))
  split_ifs
  · simpa only [add_zero] using hfield
  · exact add_le_add hfield (hp 0)
  · exact add_le_add hfield (hp 1)

private theorem sourceFace_first (x : ℝ) : sourceFace 0 x 0 = 0 := by
  change sourceParameter 0 = 0
  unfold sourceParameter
  exact Set.projIcc_of_mem _ (left_mem_Icc.mpr zero_le_one)

private theorem sourceFace_isolated (D : Trial) (x : ℝ) :
    Isolated (twoProbeRow D (sourceFace 0 x)) (probeSite D 0) := by
  intro e he
  constructor
  · have ip : (probeSite D 0).val = D.N - 1 := by simp [probeSite]
    have hlt : e.val.1.val < e.val.2.val := e.property
    rcases he with he | he
    · have hval := congrArg Fin.val he
      rw [ip] at hval
      simp [twoProbeRow, show ¬ e.val.2.val < D.N - 1 by omega,
        show ¬ e.val.1.val < D.N - 1 by omega]
    · have hval := congrArg Fin.val he
      rw [ip] at hval
      simp [twoProbeRow, hval, show e.val.1.val < D.N - 1 by omega, sourceFace_first]
  · rfl

private theorem sourceFace_scalarRow (D : Trial) (x : ℝ) :
    scalarRow (twoProbeRow D (sourceFace 0 x)) (probeSite D 0) =
      scalarRow (twoProbeRow D (sourceFace 0 0)) (probeSite D 0) := by
  simp [scalarRow, twoProbeRow, probeSite, sourceFace_first]

private abbrev TreeRecord (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T

private def recordWeight {m j : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) : TreeRecord m T → ℝ≥0∞ :=
  match T with
  | .leaf => gibbsDensity R (g,x)
  | .fork S U => fun z => recordWeight R g q S x z.1 * recordWeight R g q U x z.2
  | @FiniteTerminalGenealogy.advance d U => fun z =>
    rowEdgeDensity R (g,q (d+1),q d,x) z.1 *
      recordWeight R g q U (edgeField R (q (d+1)) x z.1 (q d)) z.2
termination_by structural T

private theorem measurable_terminal_density {m : ℕ} (R : CascadeRow m) :
    Measurable (Function.uncurry (gibbsDensity R)) := by
  apply measurable_from_prod_countable_left
  intro σ
  unfold gibbsDensity
  exact ((measurable_rowEnergy R σ).exp.div
    (Finset.measurable_sum _ fun τ _ => (measurable_rowEnergy R τ).exp)).ennreal_ofReal

set_option maxHeartbeats 600000 in
private theorem measurable_recordWeight {m j : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    {A : Type*} [MeasurableSpace A] {g : A → Couplings m}
    {x : A → Fin m → ℝ} {w : A → TreeRecord m T}
    (hg : Measurable g) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => recordWeight R (g p) q T (x p) (w p)) := by
  induction T generalizing x with
  | leaf =>
    have hw' : Measurable (w : A → Configuration m) := hw
    have harg : Measurable (fun p : A => ((g p, x p), (w p : Configuration m))) :=
      (hg.prodMk hx).prodMk hw'
    have h := (measurable_terminal_density R).comp harg
    change Measurable (fun p => gibbsDensity R (g p, x p) (w p))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  | fork S T ihS ihT =>
    change Measurable (fun p => recordWeight R (g p) q S (x p) (w p).1 *
      recordWeight R (g p) q T (x p) (w p).2)
    exact (ihS hx (measurable_fst.comp hw)).mul (ihT hx (measurable_snd.comp hw))
  | @advance d U ih =>
    let a := q (d+1)
    let b := q d
    have hw1 : Measurable (fun p => (w p).1) := measurable_fst.comp hw
    have hw2 : Measurable (fun p => (w p).2) := measurable_snd.comp hw
    have hpar : Measurable (fun p => ((g p,a,b,x p),(w p).1)) :=
      (hg.prodMk (measurable_const.prodMk (measurable_const.prodMk hx))).prodMk hw1
    have h₁ : Measurable (fun p => rowEdgeDensity R (g p,a,b,x p) (w p).1) :=
      (measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp hpar
    have henter : Measurable (fun p => edgeField R a (x p) (w p).1 b) :=
      (measurable_edgeField_fixed R a b).comp (hx.prodMk hw1)
    change Measurable (fun p => rowEdgeDensity R (g p,a,b,x p) (w p).1 *
      recordWeight R (g p) q U (edgeField R a (x p) (w p).1 b) (w p).2)
    exact h₁.mul (ih henter hw2)

private theorem measurable_recordWeight_fixed {m j : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (g : Couplings m) (x : Fin m → ℝ) : Measurable (recordWeight R g q T x) :=
  measurable_recordWeight R hc q T (g := fun _ => g) (x := fun _ => x)
    measurable_const measurable_const measurable_id

private theorem finite_reference {m j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf =>
    change IsFiniteMeasure (Measure.count : Measure (Configuration m))
    infer_instance
  | fork S T ihS ihT =>
    change IsFiniteMeasure ((referenceContinuation m S).prod (referenceContinuation m T))
    infer_instance
  | advance U ih =>
    change IsFiniteMeasure ((vectorBrownianMeasure m).prod (referenceContinuation m U))
    infer_instance

private theorem treeContinuation_weight {m j : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) :
    treeContinuation R g q T x = (referenceContinuation m T).withDensity
      (recordWeight R g q T x) := by
  induction T generalizing x with
  | leaf => rfl
  | fork S T ihS ihT =>
    have := finite_reference (m := m) S
    have := finite_reference (m := m) T
    rw [treeContinuation, ihS, ihT, prod_withDensity
      (measurable_recordWeight_fixed R hc q S g x)
      (measurable_recordWeight_fixed R hc q T g x)]
    rfl
  | @advance d U ih =>
    have := finite_reference (m := m) U
    let a := q (d+1)
    let b := q d
    let f := rowEdgeDensity R (g,a,b,x)
    let F := fun z : VectorBrownianSample m × TreeRecord m U =>
      recordWeight R g q U (edgeField R a x z.1 b) z.2
    have harg : Measurable (fun w : VectorBrownianSample m => ((g,a,b,x),w)) :=
      measurable_const.prodMk measurable_id
    have hf : Measurable f := (measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp harg
    have hF : Measurable F := measurable_recordWeight R hc q U measurable_const
      ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_fst)) measurable_snd
    rw [treeContinuation]
    change ((vectorBrownianMeasure m).withDensity f).bind (fun w =>
      (treeContinuation R g q U (edgeField R a x w b)).map (Prod.mk w)) = _
    simp_rw [ih]
    exact bind_withDensity_pair _ _ f F hf hF

private def rootWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)

private theorem rootWeight_measurable {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) : Measurable (rootWeight R) := by
  have harg : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  exact ((((Marked.measurable_rowPotential R hc).comp harg).const_mul R.s).exp.div_const _).ennreal_ofReal

private theorem rawLaw_weight {m j : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    rawLaw R q T = ((couplingLaw m).prod (referenceContinuation m T)).withDensity
      (fun z => rootWeight R z.1 * recordWeight R z.1 q T 0 z.2) := by
  have := finite_reference (m := m) T
  let F := fun z : Couplings m × TreeRecord m T => recordWeight R z.1 q T 0 z.2
  have hF : Measurable F :=
    measurable_recordWeight R hc q T (x := fun _ => 0) measurable_fst measurable_const measurable_snd
  change ((couplingLaw m).withDensity (rootWeight R)).bind
    (fun g => (treeContinuation R g q T 0).map (Prod.mk g)) = _
  simp_rw [treeContinuation_weight R hc]
  exact bind_withDensity_pair _ _ _ F (rootWeight_measurable R hc) hF

private def exchangeMiddle (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl A).prodCongr <|
      MeasurableEquiv.prodAssoc.symm.trans <|
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc).trans
      MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_exchangeMiddle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure A) (Q : Measure B) (S : Measure C) (U : Measure D)
    [SFinite P] [SFinite Q] [SFinite S] [SFinite U] :
    MeasurePreserving (exchangeMiddle A B C D) ((P.prod Q).prod (S.prod U)) ((P.prod S).prod (Q.prod U)) := by
  have hmid :=
    (measurePreserving_prodAssoc S Q U).comp
      (((Measure.measurePreserving_swap (μ := Q) (ν := S)).prod (MeasurePreserving.id U)).comp
        ((measurePreserving_prodAssoc Q S U).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc P S (Q.prod U)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id P).prod hmid).comp (measurePreserving_prodAssoc P Q (S.prod U)))

private def splitRecord {n : ℕ} (i : Fin (n+1)) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    TreeRecord (n+1) T ≃ᵐ TreeRecord 1 T × TreeRecord n T :=
  match T with
  | .leaf => splitVec i
  | .fork S U => ((splitRecord i S).prodCongr (splitRecord i U)).trans (exchangeMiddle _ _ _ _)
  | .advance U => ((splitVec i).prodCongr (splitRecord i U)).trans (exchangeMiddle _ _ _ _)
termination_by structural T

private theorem count_config_pi (m : ℕ) :
    (Measure.count : Measure (Configuration m)) = Measure.pi (fun _ : Fin m => (Measure.count : Measure Bool)) := by
  apply Measure.ext_of_singleton
  intro a
  nth_rw 2 [← Set.univ_pi_singleton a]
  rw [Measure.pi_pi]
  simp

private theorem splitRecord_reference {n : ℕ} (i : Fin (n+1)) {j : ℕ}
    (T : FiniteTerminalGenealogy j) :
    MeasurePreserving (splitRecord i T) (referenceContinuation (n+1) T)
      ((referenceContinuation 1 T).prod (referenceContinuation n T)) := by
  induction T with
  | leaf =>
    change MeasurePreserving (splitVec i) Measure.count (Measure.count.prod Measure.count)
    simp_rw [count_config_pi]
    apply measurePreserving_splitVec
  | fork S U hS hU =>
    have := finite_reference (m := n+1) S
    have := finite_reference (m := n+1) U
    have := finite_reference (m := 1) S
    have := finite_reference (m := 1) U
    have := finite_reference (m := n) S
    have := finite_reference (m := n) U
    refine (measurePreserving_exchangeMiddle _ _ _ _).comp (hS.prod hU)
  | advance U hU =>
    have := finite_reference (m := n+1) U
    have := finite_reference (m := 1) U
    have := finite_reference (m := n) U
    refine (measurePreserving_exchangeMiddle _ _ _ _).comp
      ((measurePreserving_splitVec Paper.canonicalBrownianMeasure i).prod hU)

private theorem grid_lower {m : ℕ} (R : CascadeRow m)
    (hm : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (u : Level) (n j : ℕ) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ gridPotential R g u n j x := by
  classical
  induction j generalizing x with
  | zero =>
    let σ : Configuration m := fun i => if 0 ≤ x i then true else false
    have hf : 0 ≤ ∑ i, x i * Paper.spinSign (σ i) := by
      apply Finset.sum_nonneg
      intro i _
      by_cases h : 0 ≤ x i
      · simp [σ, h, Paper.spinSign]
      · simpa [σ, h, Paper.spinSign] using (lt_of_not_ge h).le
    have hb : -rowBondAbsSum R g ≤
        ∑ e : Edge m, (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
          Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) := by
      rw [rowBondAbsSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro e _
      have hh := neg_abs_le ((Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
        Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
      simpa only [abs_mul, Paper.abs_spinSign, mul_one] using hh
    have he : -rowBondAbsSum R g ≤ rowEnergy R g x σ := by
      unfold rowEnergy
      linarith
    rw [gridPotential, ← Real.log_exp (-rowBondAbsSum R g)]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_le_exp.mpr he).trans
      (Finset.single_le_sum (fun τ _ => (Real.exp_pos (rowEnergy R g x τ)).le)
        (Finset.mem_univ σ)))
  | succ j ih =>
    let a := rowGridLevel u n (j+1)
    let b := rowGridLevel u n j
    let c := Paper.parisiCDF R.μ a
    let f := fun w => Real.exp (c * gridPotential R g u n j (edgeField R a x w b))
    have hc : 0 < c := hs.trans_le (scalarFloor_cdf_lower hμ a.property.1)
    have hf : Integrable f (vectorBrownianMeasure m) :=
      grid_exp_integrable R hm g u n j a x c ⟨hc.le, Paper.parisiCDF_le_one _ _⟩
    have h : Real.exp (c * (-rowBondAbsSum R g)) ≤ ∫ w, f w ∂vectorBrownianMeasure m := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const _) hf (fun w =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih _) hc.le))
    unfold gridPotential
    change _ ≤ if c = 0 then _ else Real.log (∫ w, f w ∂vectorBrownianMeasure m) / c
    rw [ite_eq_right hc.ne', le_div_iff₀ hc]
    simpa only [Real.log_exp, mul_comm c] using Real.log_le_log (Real.exp_pos _) h

private theorem pathPotential_integrable {m : ℕ} (R : CascadeRow m)
    (hm : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Integrable (fun r => rowPotential R g r (edgeField R a x w r))
      ((QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)) := by
  have hb (i : Fin m) : ∃ C : ℝ, ∀ r : Level, |edgeField R a x w r i| ≤ C := by
    let t : ℝ≥0 := (R.clock i 1 - R.clock i 0).toNNReal
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (Paper.continuous_canonicalBrownian (w i)).continuousOn
    refine ⟨|x i| + C, fun r => ?_⟩
    have ht : (R.clock i r - R.clock i a).toNNReal ∈ Icc 0 t := by
      exact ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub (hm i r.property.2) (hm i a.property.1))⟩
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (by simpa only [Real.norm_eq_abs] using hC _ ht))
  choose C hC using hb
  let B := (∑ i, C i) + rowBondAbsSum R g
  have hE (r : Level) (σ : Configuration m) : rowEnergy R g (edgeField R a x w r) σ ≤ B := by
    simp only [rowEnergy, B, rowBondAbsSum]
    apply add_le_add
    · exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans
        (by simpa only [abs_mul, Paper.abs_spinSign, mul_one] using hC i r)
    · exact Finset.sum_le_sum fun e _ => by
        simpa only [abs_mul, Paper.abs_spinSign, mul_one] using
          le_abs_self ((Real.sqrt (R.bondVar e) * g e + R.bondShift e) *
            Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
  let U := Real.log (1 + ∑ _σ : Configuration m, Real.exp B) +
    (∑ i, (R.clock i 1 - R.clock i 0))/2
  have hUpper (r : Level) : rowAnnealedTail R g r (edgeField R a x w r) ≤ U := by
    apply add_le_add
    · apply Real.log_le_log (by positivity)
      exact add_le_add le_rfl (Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (hE r σ))
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => sub_le_sub_left (hm i r.property.1) _) (by norm_num)
  have hbound (r : Level) : -rowBondAbsSum R g ≤ rowPotential R g r (edgeField R a x w r) ∧
      rowPotential R g r (edgeField R a x w r) ≤ U := by
    have ht := dyadicPotential_tendsto_monotone R hm hs hμ g r (edgeField R a x w r)
    refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (.of_forall fun k => grid_lower R hm hs hμ g r _ _ _), ?_⟩
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro k
    have he : rowGridLevel r (2 ^ k) (2 ^ k) = r := by
      unfold rowGridLevel
      rw [mul_div_cancel_right₀ _ (by positivity), sub_sub_cancel, projIcc_val]
    have hb := gridPotential_le_rowAnnealedTail R hm g r (2 ^ k) (2 ^ k) (edgeField R a x w r)
    rw [he] at hb
    exact hb.trans (hUpper r)
  have hclock : ∀ i, Measurable (R.clock i) := fun i => (hm i).measurable
  have hpath : Measurable (fun r : Level => edgeField R a x w r) :=
    (measurable_edgeField R hclock).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  apply (integrable_const (max (rowBondAbsSum R g) U)).mono'
    (((Marked.measurable_rowPotential R hclock).comp
      (measurable_const.prodMk (measurable_id.prodMk hpath))).aestronglyMeasurable)
  exact Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (hbound r).1, (hbound r).2.trans (le_max_right _ _)⟩

private theorem isolated_edgeDensity {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (hclock : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s)
    (hμ : R.μ ∈ scalarFloor R.s) (g : Couplings (n+1)) (a b : Level)
    (x : Fin (n+1) → ℝ) (w : VectorBrownianSample (n+1)) :
    rowEdgeDensity R (g,a,b,x) w =
      rowEdgeDensity (scalarRow R i) (0,a,b,scalarVec i x) (scalarVec i w) *
      rowEdgeDensity (restRow R i) (restDisorder i g,a,b,restVec i x) (restVec i w) := by
  have hS : ∀ j, Monotone ((scalarRow R i).clock j) := fun _ => hclock i
  have hQ : ∀ j, Monotone ((restRow R i).clock j) := fun j => hclock (i.succAbove j)
  have hIntS := pathPotential_integrable (scalarRow R i) hS hs hμ
    0 a b (scalarVec i x) (scalarVec i w)
  have hIntQ := pathPotential_integrable (restRow R i) hQ hs hμ
    (restDisorder i g) a b (restVec i x) (restVec i w)
  have hfieldS (r : Level) : scalarVec i (edgeField R a x w r) =
      edgeField (scalarRow R i) a (scalarVec i x) (scalarVec i w) r := rfl
  have hfieldQ (r : Level) : restVec i (edgeField R a x w r) =
      edgeField (restRow R i) a (restVec i x) (restVec i w) r := rfl
  simp only [rowEdgeDensity, isolated_potential R i hi hclock hs hμ g,
    hfieldS, hfieldQ]
  have hμS : (scalarRow R i).μ = R.μ := rfl
  have hμQ : (restRow R i).μ = R.μ := rfl
  have hsS : (scalarRow R i).s = R.s := rfl
  have hsQ : (restRow R i).s = R.s := rfl
  simp only [hμS, hμQ, hsS, hsQ] at hIntS hIntQ ⊢
  split_ifs with h
  · simp
  rw [integral_add hIntS hIntQ, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem isolated_gibbsDensity {n : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) (σ : Configuration (n+1)) :
    gibbsDensity R (g,x) σ =
      gibbsDensity (scalarRow R i) (0,scalarVec i x) (scalarVec i σ) *
      gibbsDensity (restRow R i) (restDisorder i g,restVec i x) (restVec i σ) := by
  simp only [gibbsDensity, isolated_energy R i hi g x σ, isolated_partition R i hi g x, Real.exp_add]
  rw [← ENNReal.ofReal_mul (by positivity), mul_div_mul_comm]

private theorem isolated_recordWeight {n j : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (hclock : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s)
    (hμ : R.μ ∈ scalarFloor R.s) (g : Couplings (n+1))
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (x : Fin (n+1) → ℝ) (w : TreeRecord (n+1) T) :
    recordWeight R g q T x w =
      recordWeight (scalarRow R i) 0 q T (scalarVec i x) (splitRecord i T w).1 *
      recordWeight (restRow R i) (restDisorder i g) q T (restVec i x) (splitRecord i T w).2 := by
  induction T generalizing x with
  | leaf => exact isolated_gibbsDensity R i hi g x w
  | fork S U hS hU =>
    change _ * _ = (_ * _) * (_ * _)
    rw [hS x w.1, hU x w.2]
    ac_rfl
  | @advance d U ih =>
    change _ * _ = (_ * _) * (_ * _)
    rw [isolated_edgeDensity R i hi hclock hs hμ, ih]
    ac_rfl

private def splitRaw {n j : ℕ} (i : Fin (n+1)) (T : FiniteTerminalGenealogy j) :
    Couplings (n+1) × TreeRecord (n+1) T ≃ᵐ TreeRecord 1 T × (Couplings (n+1) × TreeRecord n T) :=
  ((MeasurableEquiv.refl _).prodCongr (splitRecord i T)).trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc

private theorem splitRaw_reference {n j : ℕ} (i : Fin (n+1)) (T : FiniteTerminalGenealogy j) :
    MeasurePreserving (splitRaw i T) ((couplingLaw (n+1)).prod (referenceContinuation (n+1) T))
    ((referenceContinuation 1 T).prod ((couplingLaw (n+1)).prod (referenceContinuation n T))) := by
  have h1 := finite_reference (m := 1) T
  have hn := finite_reference (m := n) T
  have hfull := finite_reference (m := n+1) T
  let μ := couplingLaw (n+1)
  let ν := referenceContinuation 1 T
  let τ := referenceContinuation n T
  exact (measurePreserving_prodAssoc ν μ τ).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id τ)).comp
      (((measurePreserving_prodAssoc μ ν τ).symm _).comp
        ((MeasurePreserving.id μ).prod (splitRecord_reference i T))))

private theorem map_withDensity_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) {f : A → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    setLIntegral_map hs (hf.comp e.symm.measurable) e.measurable]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

private def scalarMeasure {j : ℕ} (S : CascadeRow 1) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) : Measure (TreeRecord 1 T) :=
  (referenceContinuation 1 T).withDensity (recordWeight S 0 q T 0)

private def restWeight {n j : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (z : Couplings (n+1) × TreeRecord n T) : ℝ≥0∞ :=
  rootWeight R z.1 * recordWeight (restRow R i) (restDisorder i z.1) q T 0 z.2

private theorem measurable_restWeight {n j : ℕ} (R : CascadeRow (n+1))
    (hc : ∀ i, Measurable (R.clock i)) (i : Fin (n+1))
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) : Measurable (restWeight R i q T) :=
  ((rootWeight_measurable R hc).comp measurable_fst).mul (measurable_recordWeight
    (restRow R i) (fun j => hc (i.succAbove j)) q T
    ((Measurable.of_eval fun e => measurable_pi_apply (restEdge i e)).comp measurable_fst)
    measurable_const measurable_snd)

private def restMeasure {n j : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) : Measure (Couplings (n+1) × TreeRecord n T) :=
  ((couplingLaw (n+1)).prod (referenceContinuation n T)).withDensity (restWeight R i q T)

private theorem rawLaw_factor {n j : ℕ} (R : CascadeRow (n+1)) (i : Fin (n+1))
    (hi : Isolated R i) (hm : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s)
    (hμ : R.μ ∈ scalarFloor R.s) (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    (rawLaw R q T).map (splitRaw i T) =
      (scalarMeasure (scalarRow R i) q T).prod (restMeasure R i q T) := by
  have h1 := finite_reference (m := 1) T
  have hn := finite_reference (m := n) T
  have hc (j) : Measurable (R.clock j) := (hm j).measurable
  have hf : Measurable (fun z : Couplings (n+1) × TreeRecord (n+1) T =>
      rootWeight R z.1 * recordWeight R z.1 q T 0 z.2) :=
    ((rootWeight_measurable R hc).comp measurable_fst).mul
      (measurable_recordWeight R hc q T measurable_fst measurable_const measurable_snd)
  unfold scalarMeasure restMeasure
  rw [rawLaw_weight R hc, map_withDensity_equiv _ _ hf, (splitRaw_reference i T).map_eq,
    prod_withDensity (measurable_recordWeight_fixed (scalarRow R i) (fun _ => hc i) q T 0 0)
      (measurable_restWeight R hc i q T)]
  congr 1
  funext y
  obtain ⟨z, rfl⟩ := (splitRaw i T).surjective y
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [isolated_recordWeight R i hi hm hs hμ]
  change _ = _ * (_ * _)
  ac_rfl

private theorem observation_split {n j : ℕ} (i : Fin (n+1)) (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) (w : TreeRecord (n+1) T) :
    let σ := spinAt (E := VectorBrownianSample (n+1)) (S := Configuration (n+1)) a w
    (scalarVec i σ, restVec i σ) =
      (spinAt (E := VectorBrownianSample 1) (S := Configuration 1) a (splitRecord i T w).1,
        spinAt (E := VectorBrownianSample n) (S := Configuration n) a (splitRecord i T w).2) := by
  induction T with
  | leaf => rfl
  | fork S U hS hU => cases a with
    | inl a => exact hS a w.1
    | inr a => exact hU a w.2
  | advance U ih => exact ih a w.2

private def scalarReadout {D : Trial} {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) (w : TreeRecord 1 G.tree) :=
  P (fun a => (probeSite D 0).insertNth
    (spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (G.labels a) w 0) (fun _ => false))

private def restReadout {D : Trial} {k : ℕ} (G : OriginalTree k) (Q : SourceTest D k)
    (w : Couplings ((D.N-1)+2) × TreeRecord ((D.N-1)+1) G.tree) :=
  Q (fun a => (probeSite D 0).insertNth false (spinAt
    (E := VectorBrownianSample ((D.N-1)+1)) (S := Configuration ((D.N-1)+1)) (G.labels a) w.2))

private def scalarMoment {D : Trial} {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) : ℝ :=
  ∫ w, scalarReadout G P w ∂scalarMeasure
    (scalarRow (twoProbeRow D (sourceFace 0 0)) (probeSite D 0)) G.level G.tree

private def restMoment {D : Trial} {k : ℕ} (G : OriginalTree k) (x : ℝ) (Q : SourceTest D k) : ℝ :=
  ∫ w, restReadout G Q w ∂restMeasure (twoProbeRow D (sourceFace 0 x))
    (probeSite D 0) G.level G.tree

private theorem isolated_original_factor {D : Trial} (hρ : 0 < D.ρ)
    {k : ℕ} (G : OriginalTree k) (x : ℝ) (P Q : SourceTest D k)
    (hP : ScalarOnly P) (hQ : RestOnly Q) :
    originalTestValue D (sourceFace 0 x) G (fun σ => P σ * Q σ) =
      scalarMoment G P * restMoment G x Q := by
  let R := twoProbeRow D (sourceFace 0 x)
  let i := probeSite D 0
  let e := splitRaw i G.tree
  let σ (w : TreeRecord ((D.N-1)+2) G.tree) (a : Fin k) : SourceSpin D :=
    spinAt (E := VectorBrownianSample ((D.N-1)+2)) (S := SourceSpin D) (G.labels a) w
  have hmp : MeasurePreserving e (rawLaw R G.level G.tree)
      ((scalarMeasure (scalarRow R i) G.level G.tree).prod (restMeasure R i G.level G.tree)) :=
    ⟨e.measurable, rawLaw_factor R i (sourceFace_isolated D x) (sourceClock_monotone D hρ _)
      D.floorRange.1 D.profile.property _ _⟩
  have hp (w : Couplings ((D.N-1)+2) × TreeRecord ((D.N-1)+2) G.tree) :
      P (σ w.2) = scalarReadout G P (e w).1 := by
    apply hP
    intro a
    simp only [Fin.insertNth_apply_same]
    exact congrFun (congrArg Prod.fst (observation_split i G.tree (G.labels a) w.2)) 0
  have hq (w : Couplings ((D.N-1)+2) × TreeRecord ((D.N-1)+2) G.tree) :
      Q (σ w.2) = restReadout G Q (e w).2 := by
    apply hQ
    intro a u hu
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
    simp only [Fin.insertNth_apply_succAbove]
    exact congrFun (congrArg Prod.snd (observation_split i G.tree (G.labels a) w.2)) j
  have h1 := finite_reference (m := 1) G.tree
  have hn := finite_reference (m := (D.N-1)+1) G.tree
  have sfin1 : SFinite (scalarMeasure (scalarRow R i) G.level G.tree) := by
    unfold scalarMeasure
    infer_instance
  have sfin2 : SFinite (restMeasure R i G.level G.tree) := by
    unfold restMeasure
    infer_instance
  unfold originalTestValue scalarMoment restMoment
  change (∫ w, P (σ w.2) * Q (σ w.2) ∂rawLaw R G.level G.tree) = _
  simp only [hp, hq]
  rw [hmp.integral_comp' (fun z => scalarReadout G P z.1 * restReadout G Q z.2),
    integral_prod_mul, show scalarRow R i = scalarRow (twoProbeRow D (sourceFace 0 0)) i
      from sourceFace_scalarRow D x]

private theorem splitValues_of_normalization (norm : RawNormalizationStatement) :
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ X : SplitRawTreeTest D, X.separated →
        X.joined.value (sourceFace 0 x) = X.value x := by
  intro D K trial hD x _ X hX
  let G := X.history.original
  have hρ := sourceTestDomain_positiveTime hD
  have h1 (k : ℕ) : ScalarOnly (D := D) (k := k) (fun _ => 1) := fun _ _ _ => rfl
  have h2 (k : ℕ) : RestOnly (D := D) (k := k) (fun _ => 1) := fun _ _ _ => rfl
  have hnorm := (norm D K trial hD.2.1 hD.2.2 (sourceFace 0 0)).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have e₁ := isolated_original_factor hρ G x X.scalarTest X.restTest hX.1 hX.2
  have e₂ := isolated_original_factor hρ G 0 X.scalarTest (fun _ => 1) hX.1 (h2 _)
  have e₃ := isolated_original_factor hρ G x (fun _ => 1) X.restTest (h1 _) hX.2
  have e₄ := isolated_original_factor hρ G 0 (fun _ => (1 : ℝ))
    (fun _ => 1) (h1 _) (h2 _)
  change originalTestValue D (sourceFace 0 x) G (fun σ => X.scalarTest σ * X.restTest σ) =
    originalTestValue D (sourceFace 0 0) G X.scalarTest *
      originalTestValue D (sourceFace 0 x) G X.restTest
  simp only [mul_one, one_mul] at e₂ e₃ e₄
  change (∫ _w, (1 : ℝ) ∂rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree) =
    _ at e₄
  simp only [integral_const, probReal_univ, one_smul] at e₄
  rw [e₁, e₂, e₃]
  linear_combination (scalarMoment G X.scalarTest * restMoment G x X.restTest) * e₄

end InactiveProbe
end SKUpper

public theorem SKUpper.W.K_III_2_2_first_split_0c9d8e3292b8.main :
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement →
    SKUpper.CompensatedSourceRepeatedSourceJetStatement →
    SKUpper.RawNormalizationStatement →
    SKUpper.RowPotentialJointContinuityStatement →
    SKUpper.ActiveMixedFirstSplitStatement := by
  intro appends jets norm _
  exact SKUpper.mixed_of_splitValues appends jets (SKUpper.InactiveProbe.splitValues_of_normalization norm)
