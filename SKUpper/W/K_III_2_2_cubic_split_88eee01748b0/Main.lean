module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.ActiveRowMixedCornerAssembly
public import SKUpper.Marked.ContinuationDensityConvergence
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.Marked.ComparisonRootGrid
import SKUpper.Marked.Clocks
import all SKUpper.Marked.Continuation
import all SKUpper.Marked.ContinuationDensityEnvelope
import SKUpper.Marked.Potential
import QuantitativePaper.VectorInterpolationNoise
import OverlapPaper.ReplicaSourceGroupBaseline
import FourPapersCommon.GenericFiniteStateCascadeC1
import FourPapersCommon.FiniteStateCascadeOrder
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import Mathlib.Probability.Kernel.Composition.WithDensity

public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open FiniteTerminalGenealogy
open scoped BigOperators ENNReal NNReal Topology Classical

namespace SKUpper.W.K_III_2_2_cubic_split_88eee01748b0

private def DependsOn {D : Trial} {k n : ℕ} (sites : Fin n → Fin ((D.N-1)+2))
    (P : SourceTest D k) : Prop :=
  ∀ σ τ, (∀ i j, σ i (sites j) = τ i (sites j)) → P σ = P τ

private def Separated {D : Trial} (X : SplitRawTreeTest D) : Prop :=
  DependsOn (Fin.natAdd (D.N-1) : Fin 2 → _) X.scalarTest ∧
    DependsOn (Fin.castAdd 2 : Fin (D.N-1) → _) X.restTest

private def joinTest {D : Trial} (X : SplitRawTreeTest D) : RawTreeTest D :=
  ⟨X.arity, X.history, fun σ => X.scalarTest σ * X.restTest σ⟩

private def CornerFactorization (D : Trial) : Prop :=
  ∀ (X : SplitRawTreeTest D), Separated X →
    (joinTest X).value (sourceFace 0 0) = X.value 0

private theorem separated_insert {D : Trial} (X : SplitRawTreeTest D)
    (hX : Separated X) (B : AddressedAppend X.history) (color : Fin 2) :
    Separated (X.insert B color false) := by
  constructor
  · change DependsOn _ (insertedTest B X.scalarTest _)
    intro σ τ h
    unfold insertedTest sourcePairTest sourceProbeFeature
    simp only [show probeSite D color = Fin.natAdd (D.N-1) color from rfl]
    exact congrArg₂ (· * ·) (hX.1 _ _ (fun i j => h (B.keep.spin i) j))
      (by rw [h B.first color, h B.second color])
  · intro σ τ h
    have hh (a b : Fin B.arity) : sourceRestOverlap D (σ a) (σ b) =
        sourceRestOverlap D (τ a) (τ b) :=
      congrArg₂ (overlap (D.N-1)) (funext (h a)) (funext (h b))
    simp only [SplitRawTreeTest.insert, insertedTest, restoredDefect, Bool.false_eq_true, ite_false,
      sourceDefect, hh, Function.comp_def]
    rw [hX.2 _ _ (fun i j => h (B.keep.spin i) j)]

private theorem separated_independent (D : Trial) (G : HistoryTree 2) (color : Fin 2) :
    Separated (splitIndependentRawTest D G color false) := by
  constructor
  · dsimp only [splitIndependentRawTest, rawIndependentTest, DependsOn]
    intro σ τ h
    change Paper.spinSign (σ 0 (Fin.natAdd (D.N-1) color)) *
      Paper.spinSign (σ 1 (Fin.natAdd (D.N-1) color)) * 1 = _
    rw [h 0 color, h 1 color]
    rfl
  · dsimp only [splitIndependentRawTest, rawIndependentTest, DependsOn]
    intro σ τ h
    change sourceRestOverlap D (σ 0) (σ 1) - _ = _
    rw [show sourceRestOverlap D (σ 0) (σ 1) = sourceRestOverlap D (τ 0) (τ 1) from
      congrArg₂ (overlap (D.N-1)) (funext (h 0)) (funext (h 1))]
    rfl

private theorem join_insert {D : Trial} (X : SplitRawTreeTest D)
    (B : AddressedAppend X.history) (color : Fin 2) :
    joinTest (X.insert B color false) = (joinTest X).insert B
      (sourcePairTest D color (sourceDefect D)) := by
  apply congrArg (RawTreeTest.mk B.arity B.after)
  funext σ
  simp only [joinTest, SplitRawTreeTest.insert, insertedTest,
    sourcePairTest, restoredDefect, Bool.false_eq_true, ite_false, mul_one]
  ring

private theorem join_independent (D : Trial) (G : HistoryTree 2) (color : Fin 2) :
    joinTest (splitIndependentRawTest D G color false) =
      rawIndependentTest D G (sourcePairTest D color (sourceDefect D)) := by
  apply congrArg (RawTreeTest.mk 2 G)
  funext σ
  simp [splitIndependentRawTest, rawIndependentTest, sourcePairTest, restoredDefect]

private theorem splitProduct_eq {D : Trial} (A : SourceChoices D) (color : Fin 2)
    (r : List (SplitRawTreeTest D) → ℝ) (s : List (RawTreeTest D) → ℝ)
    (hr : ∀ xs, (∀ X ∈ xs, Separated X) → r xs = s (xs.map joinTest))
    (xs : List (SplitRawTreeTest D)) (hxs : ∀ X ∈ xs, Separated X) :
    splitSourceProduct A color false r xs =
      differentiateSourceProduct A color s (xs.map joinTest) := by
  induction xs generalizing r s with
  | nil => rfl
  | cons X xs ih =>
    have hX := hxs X (List.mem_cons_self ..)
    have ht Y (hY : Y ∈ xs) := hxs Y (List.mem_cons_of_mem _ hY)
    have ins (B : AddressedAppend X.history) :
        r ([X.insert B color false] ++ xs) =
          s ([(joinTest X).insert B (sourcePairTest D color (sourceDefect D))] ++
            xs.map joinTest) := by
      rw [hr _ (fun Y hY => by
        rcases List.mem_cons.mp hY with rfl | hY
        · exact separated_insert X hX B color
        · exact ht Y hY)]
      simp only [List.map_append, List.map_cons, List.map_nil, join_insert]
    have indep (w : ℝ) :
        r ([X, splitIndependentRawTest D ((A X.arity X.history).independent w) color false] ++ xs) =
          s ([joinTest X, rawIndependentTest D ((A X.arity X.history).independent w)
            (sourcePairTest D color (sourceDefect D))] ++ xs.map joinTest) := by
      rw [hr _ (fun Y hY => by
        rcases List.mem_cons.mp hY with rfl | hY
        · exact hX
        rcases List.mem_cons.mp hY with rfl | hY
        · exact separated_independent D _ color
        · exact ht Y hY)]
      simp only [List.map_append, List.map_cons, List.map_nil, join_independent]
    simp only [List.map_cons, splitSourceProduct, differentiateSourceProduct]
    rw [ih (fun ys => r (X :: ys)) (fun ys => s (joinTest X :: ys))
      (fun ys hys => hr _ (fun Y hY => by
      rcases List.mem_cons.mp hY with rfl | hY
      · exact hX
      · exact hys Y hY)) ht]
    congr 1
    simp only [splitEvaluationFor, sourceEvaluationFor, ins, indep, joinTest]
    rfl

private theorem splitJet_eq {D : Trial} (A : SourceChoices D) (hf : CornerFactorization D)
    (moves : List (Fin 2)) (xs : List (SplitRawTreeTest D)) (hxs : ∀ X ∈ xs, Separated X) :
    splitSourceJet A 0 false moves xs = sourceJet A (sourceFace 0 0) moves (xs.map joinTest) := by
  induction moves generalizing xs with
  | nil =>
    simp only [splitSourceJet, sourceJet, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun X hx => (hf X (hxs X hx)).symm)
  | cons color moves ih =>
    simp only [splitSourceJet, sourceJet]
    rw [splitProduct_eq A color _ _ ih xs hxs]

private theorem separated_pair {D : Trial} {k : ℕ} (H : HistoryTree k) (i j : Fin k)
    (P : SourceTest D k) (hp : DependsOn (Fin.castAdd 2 : Fin (D.N-1) → _) P) :
    Separated ⟨k, H, fun σ => sourceProbeFeature D 0 (σ i) * sourceProbeFeature D 0 (σ j), P⟩ := by
  refine ⟨?_, hp⟩
  intro σ τ h
  dsimp only
  simp only [sourceProbeFeature, show probeSite D 0 = Fin.natAdd (D.N-1) 0 from rfl]
  rw [h i 0, h j 0]

private theorem protected_dependsOnlyOnRest (D : Trial) (q : Level) :
    DependsOn (Fin.castAdd 2 : Fin (D.N-1) → _)
      (fun σ : Fin 4 → SourceSpin D => rawProtectedTest D q false (σ 2) (σ 3)) := by
  intro σ τ h
  have hh : sourceRestOverlap D (σ 2) (σ 3) = sourceRestOverlap D (τ 2) (τ 3) :=
    congrArg₂ (overlap (D.N-1)) (funext (h 2)) (funext (h 3))
  simp only [rawProtectedTest, Bool.false_eq_true, ite_false, hh]

private theorem local_singleForkSchedule_antitone (p : Level) : Antitone (singleForkSchedule p) := by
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

private theorem local_protectedSchedule_antitone {p q : Level} (hqp : q ≤ p) :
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

private def local_singleForkOriginal (p : Level) : OriginalTree 2 :=
  ⟨2, singleForkTree, singleForkSchedule p, ⟨local_singleForkSchedule_antitone p, rfl, rfl⟩,
    singleForkLabels⟩

private def local_protectedOriginal (p q : Level) (hqp : q ≤ p) : OriginalTree 4 :=
  ⟨3, protectedTree, protectedSchedule p q, ⟨local_protectedSchedule_antitone hqp, rfl, rfl⟩,
    protectedLabels⟩

private def local_connectedAppendsOfRealized {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ConnectedAppends D k where
  base := H
  first := A k H
  firstGeometry := (hA k H hk).1
  second u := A (u.apply (A k H)).arity (u.apply (A k H)).after
  secondGeometry u :=
    let B := u.apply (A k H)
    (hA B.arity B.after (Nat.zero_lt_of_lt B.first.isLt)).1

private theorem local_singleForkAppends_nonempty {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    (p : Level) : Nonempty (singleForkAppendsChoice D p) := by
  obtain ⟨H, horiginal, hnext, hmarks, _⟩ :=
    hprescribed 2 1 (local_singleForkOriginal p) (fun _ => [.advance]) (by decide)
      (fun _ => ⟨1, rfl⟩)
  exact ⟨⟨local_connectedAppendsOfRealized hA H (by decide),
    ⟨local_singleForkSchedule_antitone p, horiginal⟩, hmarks 0, hnext⟩⟩

private theorem local_protectedAppends_nonempty {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    {p q : Level} (hqp : q ≤ p) : Nonempty (protectedAppendsChoice D p q) := by
  let paths : Fin 2 → List FieldStep := ![[.advance], [.advance, .left, .advance]]
  have hpaths (i : Fin 2) :
      ∃ d, fieldNodeDepth (local_protectedOriginal p q hqp).tree (paths i) = some d := by
    fin_cases i
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨H, horiginal, hnext, hmarks, _⟩ :=
    hprescribed 4 2 (local_protectedOriginal p q hqp) paths (by decide) hpaths
  exact ⟨⟨local_connectedAppendsOfRealized hA H (by decide),
    ⟨local_protectedSchedule_antitone hqp, horiginal⟩, hmarks 0, hmarks 1, hnext⟩⟩

private def local_singleForkProbe (D : Trial) : SourceTest D 2 :=
  fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def local_protectedProbe (D : Trial) : SourceTest D 4 :=
  fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def local_protectedClip (D : Trial) (q : Level) : SourceTest D 4 :=
  fun σ => rawProtectedTest D q false (σ 2) (σ 3)

private theorem local_probeTest_singleFork (D : Trial) (p q : Level) (ζ : SourceParameters)
    (G : OriginalTree 2) (hG : IsSingleForkOriginal p G) :
    probeTest D .oneOriginal p q ζ = originalTestValue D ζ G (local_singleForkProbe D) := by
  obtain ⟨_, rfl⟩ := hG
  have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
      singleForkSchedule p := by
    funext j
    obtain rfl | rfl | j := j <;> rfl
  unfold probeTest
  rw [hs]
  rfl

private theorem local_probeTest_protected (D : Trial) (p q : Level) (ζ : SourceParameters)
    (G : OriginalTree 4) (hG : IsProtectedOriginal p q G) :
    probeTest D .protectedPair p q ζ =
      originalTestValue D ζ G (fun σ => local_protectedProbe D σ * local_protectedClip D q σ) -
        originalTestValue D ζ G (local_protectedProbe D) * originalTestValue D ζ G (local_protectedClip D q) := by
  obtain ⟨_, rfl⟩ := hG
  rfl

private theorem local_sourceAxis_face_zero (a b x : ℝ) :
    sourceAxis (sourceFace a b) 0 x = sourceFace x b := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem local_sourceAxis_face_one (a b y : ℝ) :
    sourceAxis (sourceFace a b) 1 y = sourceFace a y := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem local_sourceJet_deriv_face_zero {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hjet : CompensatedSourceRepeatedSourceJetStatement) (hdomain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => sourceJet A (sourceFace x b) moves factors)
      (sourceJet A (sourceFace a b) (moves ++ [0]) factors) (Icc 0 1) a := by
  have hd := (hjet D K trial hdomain A hA factors hpos moves (sourceFace a b) 0 hmoves).2.2
  have hpoint : ((sourceFace a b 0 : Level) : ℝ) = a := by
    change (sourceParameter a : ℝ) = a
    exact congrArg Subtype.val (Set.projIcc_of_mem _ ha)
  simpa only [local_sourceAxis_face_zero, hpoint] using hd

private theorem local_sourceJet_deriv_face_one {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hjet : CompensatedSourceRepeatedSourceJetStatement) (hdomain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {a b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y => sourceJet A (sourceFace a y) moves factors)
      (sourceJet A (sourceFace a b) (moves ++ [1]) factors) (Icc 0 1) b := by
  have hd := (hjet D K trial hdomain A hA factors hpos moves (sourceFace a b) 1 hmoves).2.2
  have hpoint : ((sourceFace a b 1 : Level) : ℝ) = b := by
    change (sourceParameter b : ℝ) = b
    exact congrArg Subtype.val (Set.projIcc_of_mem _ hb)
  simpa only [local_sourceAxis_face_one, hpoint] using hd

private theorem derivatives_of_representation {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (hD : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors subtracted : List (RawTreeTest D))
    (hf : ∀ X ∈ factors, 0 < X.arity) (hs : ∀ X ∈ subtracted, 0 < X.arity)
    (tag : MarkedTest) (p q : Level) (offset : ℝ)
    (hbase : ∀ a b, activeRowValue D tag p q a b = activeRowRawJet A a b factors subtracted [] + offset) :
    iteratedDerivWithin 3 (activePureRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0,0,0] ∧
      iteratedDerivWithin 2 (activeMixedRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0,1,1] := by
  let I := Icc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  let J := fun m a b => activeRowRawJet A a b factors subtracted m
  have d₀ (m : List (Fin 2)) (hm : m.length < 4) (a b : ℝ) (ha : a ∈ I) :
      HasDerivWithinAt (fun x => J m x b) (J (m ++ [0]) a b) I a :=
    (local_sourceJet_deriv_face_zero jets hD hA factors hf m hm ha).sub
      (local_sourceJet_deriv_face_zero jets hD hA subtracted hs m hm ha)
  have d₁ (m : List (Fin 2)) (hm : m.length < 4) (a b : ℝ) (hb : b ∈ I) :
      HasDerivWithinAt (fun x => J m a x) (J (m ++ [1]) a b) I b :=
    (local_sourceJet_deriv_face_one jets hD hA factors hf m hm hb).sub
      (local_sourceJet_deriv_face_one jets hD hA subtracted hs m hm hb)
  have d (a b : ℝ) (ha : a ∈ I) :
      derivWithin (fun x => activeRowValue D tag p q x b) I a = J [0] a b := by
    rw [show (fun x => activeRowValue D tag p q x b) = fun x => J [] x b + offset
      from funext fun x => hbase x b]
    exact ((d₀ [] (by decide) a b ha).add_const offset).derivWithin (hu a ha)
  have hp₁ : EqOn (derivWithin (activePureRow D tag p q) I) (fun x => J [0] x 0) I :=
    fun x hx => d x 0 hx
  have hp₂ : EqOn (iteratedDerivWithin 2 (activePureRow D tag p q) I) (fun x => J [0,0] x 0) I := by
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hp₁ (hp₁ hx)]
    exact (d₀ [0] (by decide) x 0 hx).derivWithin (hu x hx)
  have hm₁ : EqOn (activeMixedRow D tag p q) (fun x => J [0] 0 x) I := fun x _ => d 0 x h0
  have hm₂ : EqOn (derivWithin (activeMixedRow D tag p q) I) (fun x => J [0,1] 0 x) I := by
    intro x hx
    rw [derivWithin_congr hm₁ (hm₁ hx)]
    exact (d₁ [0] (by decide) 0 x hx).derivWithin (hu x hx)
  change iteratedDerivWithin 3 _ I 0 = J [0,0,0] 0 0 ∧
    iteratedDerivWithin 2 _ I 0 = J [0,1,1] 0 0
  constructor
  · rw [iteratedDerivWithin_succ, derivWithin_congr hp₂ (hp₂ h0)]
    exact (d₀ [0,0] (by decide) 0 0 h0).derivWithin (hu 0 h0)
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hm₂ (hm₂ h0)]
    exact (d₁ [0,1] (by decide) 0 0 h0).derivWithin (hu 0 h0)

set_option maxHeartbeats 800000 in
private theorem cubic_of_factorization
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hD : sourceTestDomain D K trial) (hf : CornerFactorization D)
    {tag : MarkedTest} {p q : Level} (horiginal : activeOriginalDomain D tag p q) :
    iteratedDerivWithin 3 (activePureRow D tag p q) (Icc 0 1) 0 =
        activeSplitCorner D tag p q [0,0,0] 0 false ∧
      iteratedDerivWithin 2 (activeMixedRow D tag p q) (Icc 0 1) 0 =
        activeSplitCorner D tag p q [0,1,1] 0 false := by
  have hchoice : Nonempty (realizedChoices D) := by
    obtain ⟨A, hA⟩ := appends.2 D K trial hD
    exact ⟨⟨A, hA⟩⟩
  let A := (Classical.choice hchoice).val
  have hA : RealizedSourceChoices D A := (Classical.choice hchoice).property
  cases tag with
  | oneOriginal =>
    have hc := local_singleForkAppends_nonempty hA appends.1 p
    let H := (Classical.choice hc).val.base
    let X : SplitRawTreeTest D := ⟨2, H, local_singleForkProbe D, fun _ => 1⟩
    have hX : Separated X := separated_pair H 0 1 _ (fun _ _ _ => rfl)
    have hpos : ∀ Y ∈ [joinTest X], 0 < Y.arity := fun Y h => by
      rcases List.mem_singleton.mp h with rfl
      exact Nat.succ_pos _
    have base (a b : ℝ) :
        activeRowValue D .oneOriginal p q a b = activeRowRawJet A a b [joinTest X] [] [] + 1 := by
      rw [activeRowValue, local_probeTest_singleFork D p q _ H.original (Classical.choice hc).property.1]
      simp [activeRowRawJet, sourceJet, joinTest, RawTreeTest.value, X]
    obtain ⟨hp, hm⟩ := derivatives_of_representation jets hD hA [joinTest X] [] hpos
      (by simp) .oneOriginal p q 1 base
    have hj (c : Fin 2) (m : List (Fin 2)) :
        activeRowRawJet A 0 0 [joinTest X] [] (c :: m) =
          splitSourceJet A 0 false (c :: m) [X] := by
      have hz : sourceJet A (sourceFace 0 0) (c :: m) [] = 0 := by
        rw [sourceJet, differentiateSourceProduct, mul_zero]
      rw [activeRowRawJet, hz, sub_zero]
      exact (splitJet_eq A hf (c :: m) [X] (fun Y h => List.mem_singleton.mp h ▸ hX)).symm
    constructor
    · rw [hp, hj]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl
    · rw [hm, hj]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl
  | protectedPair =>
    have hc := local_protectedAppends_nonempty hA appends.1 horiginal.2.2
    let H := (Classical.choice hc).val.base
    let X : SplitRawTreeTest D := ⟨4, H, local_protectedProbe D, local_protectedClip D q⟩
    let Y : SplitRawTreeTest D := ⟨4, H, local_protectedProbe D, fun _ => 1⟩
    let Z : SplitRawTreeTest D := ⟨4, H, fun _ => 1, local_protectedClip D q⟩
    have hclip := protected_dependsOnlyOnRest D q
    have hX : Separated X := separated_pair H 0 1 _ hclip
    have hY : Separated Y := separated_pair H 0 1 _ (fun _ _ _ => rfl)
    have hZ : Separated Z := ⟨fun _ _ _ => rfl, hclip⟩
    have hj (m : List (Fin 2)) :
        splitSourceJet A 0 false m [X] = sourceJet A (sourceFace 0 0) m [joinTest X] :=
      splitJet_eq A hf m [X] (fun Y h => List.mem_singleton.mp h ▸ hX)
    have hs (m : List (Fin 2)) : splitSourceJet A 0 false m [Y,Z] =
        sourceJet A (sourceFace 0 0) m [joinTest Y, joinTest Z] := splitJet_eq A hf m [Y,Z] (fun W h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hY
      · exact hZ)
    have hpos : ∀ W ∈ [joinTest X], 0 < W.arity := fun W h => by
      rcases List.mem_singleton.mp h with rfl
      exact Nat.succ_pos _
    have hposs : ∀ W ∈ [joinTest Y, joinTest Z], 0 < W.arity := by
      intro W h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Nat.succ_pos _
    obtain ⟨hp, hm⟩ := derivatives_of_representation jets hD hA _ _ hpos hposs
      .protectedPair p q 0 (fun a b => by
        rw [activeRowValue, local_probeTest_protected D p q _ H.original (Classical.choice hc).property.1]
        simp [activeRowRawJet, sourceJet, joinTest, RawTreeTest.value, X, Y, Z])
    constructor
    · rw [hp, activeRowRawJet, ← hj, ← hs]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl
    · rw [hm, activeRowRawJet, ← hj, ← hs]
      simp only [activeSplitCorner, chooseSourceValue, dite_eq_left hchoice, dite_eq_left hc]
      rfl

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

private theorem step_mass_mono {S J : Type} [Fintype S] [Fintype J] {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ d)
    (L : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    {F : FiniteStateField S → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F)
    (x : FiniteStateField S) :
    finiteStateGaussianStep c L F x ≤ finiteStateGaussianStep d L F x := by
  have hd := hc.trans_le hcd
  let P := stdGaussian (FiniteStateGaussianInput J)
  let U (z : FiniteStateGaussianInput J) := F (x + L z)
  have hI (t : ℝ) : Integrable (fun z => Real.exp (t * U z)) P :=
    integrable_exp_finiteStateGaussian_lipschitz F hF L x t
  have hpos (t : ℝ) : 0 < ∫ z, Real.exp (t * U z) ∂P := integral_exp_pos (hI t)
  have hθ : 0 ≤ c / d := div_nonneg hc.le hd.le
  have hθ' : c / d ≤ 1 := (div_le_one hd).2 hcd
  have he (z : FiniteStateGaussianInput J) : Real.exp (d * U z) ^ (c/d) =
      Real.exp (c * U z) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hJ := (Real.concaveOn_rpow hθ hθ').le_map_integral
    (Real.continuous_rpow_const hθ).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun z => (Real.exp_pos (d * U z)).le)) (hI d)
    (by simpa only [Function.comp_def, he] using hI c)
  change (∫ z, Real.exp (d*U z) ^ (c/d) ∂P) ≤ _ at hJ
  simp_rw [he] at hJ
  have hlog := Real.log_le_log (hpos c) hJ
  rw [Real.log_rpow (hpos d)] at hlog
  simp only [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, hc.ne', hd.ne', ite_false]
  change Real.log (∫ z, Real.exp (c * U z) ∂P) / c ≤
    Real.log (∫ z, Real.exp (d * U z) ∂P) / d
  rw [div_le_iff₀ hc]
  convert hlog using 1
  ring

private theorem marked_eq_uniform {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g (rowGridLevel a k) j x = gridPotential R g a k j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [markedGridPotential, gridPotential, ih, rowGridLevel]

private def energyGrid {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (k j : ℕ) : FiniteStateField (Configuration m) → ℝ :=
  finiteStateGaussianTerminalCascade (rowEnergy R g 0)
    (fun l => Paper.parisiCDF R.μ (rowGridLevel a k (l+1)))
    (fun l => rowGaussianInput R (rowGridLevel a k (l+1)) (rowGridLevel a k l)) j

private theorem energyGrid_lipschitz {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) : LipschitzWith 1 (energyGrid R g a k j) :=
  finiteStateGaussianCascade_lipschitz _ (finiteStateGaussianTerminal_lipschitz _)
    _ (fun _ => Paper.parisiCDF_nonneg _ _) _ _

private theorem double_level (a : Level) (k j : ℕ) :
    rowGridLevel a (2*k) (2*j) = rowGridLevel a k j := by
  unfold rowGridLevel
  push_cast
  congr 1
  rw [show (1-(a : ℝ))*(2*(j : ℝ)) = 2*((1-(a : ℝ))*(j : ℝ)) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem finiteStateGaussianTerminalCascade_zero_eq {m : ℕ}
    (E : Configuration m → ℝ)
    (m₁ m₂ : ℕ → ℝ)
    (L₁ L₂ : ℕ → Field m →L[ℝ] FiniteStateField (Configuration m))
    (H : FiniteStateField (Configuration m)) :
    finiteStateGaussianTerminalCascade E m₁ L₁ 0 H =
      finiteStateGaussianTerminalCascade E m₂ L₂ 0 H := by
  simp only [finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]

private theorem energyGrid_zero_eq {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k₁ k₂ : ℕ) (H : FiniteStateField (Configuration m)) :
    energyGrid R g a k₁ 0 H = energyGrid R g a k₂ 0 H := by
  rw [energyGrid, energyGrid]
  exact finiteStateGaussianTerminalCascade_zero_eq _ _ _ _ _ H

private theorem finiteStateGaussianTerminalCascade_succ {m : ℕ}
    (E : Configuration m → ℝ)
    (ms : ℕ → ℝ)
    (Ls : ℕ → Field m →L[ℝ] FiniteStateField (Configuration m))
    (j : ℕ) (H : FiniteStateField (Configuration m)) :
    finiteStateGaussianTerminalCascade E ms Ls (j + 1) H =
      finiteStateGaussianStep (ms j) (Ls j)
        (finiteStateGaussianTerminalCascade E ms Ls j) H := by
  simp only [finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]

private theorem energyGrid_succ {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (H : FiniteStateField (Configuration m)) :
    energyGrid R g a k (j + 1) H =
      finiteStateGaussianStep
        (Paper.parisiCDF R.μ (rowGridLevel a k (j + 1)))
        (rowGaussianInput R (rowGridLevel a k (j + 1)) (rowGridLevel a k j))
        (energyGrid R g a k j) H := by
  rw [energyGrid, energyGrid]
  exact finiteStateGaussianTerminalCascade_succ _ _ _ j H

private theorem energyGrid_coarse_step {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (H : FiniteStateField (Configuration m)) :
    energyGrid R g a k (j + 1) H =
      finiteStateGaussianStep
        (Paper.parisiCDF R.μ (rowGridLevel a (2 * k) (2 * (j + 1))))
        (rowGaussianInput R (rowGridLevel a (2 * k) (2 * (j + 1))) (rowGridLevel a (2 * k) (2 * j)))
        (energyGrid R g a k j) H := by
  rw [energyGrid_succ, double_level a k (j + 1), double_level a k j]

private theorem energyGrid_fine_step {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (H : FiniteStateField (Configuration m)) :
    energyGrid R g a (2 * k) (2 * (j + 1)) H =
      finiteStateGaussianStep
        (Paper.parisiCDF R.μ (rowGridLevel a (2 * k) (2 * (j + 1))))
        (rowGaussianInput R (rowGridLevel a (2 * k) (2 * (j + 1))) (rowGridLevel a (2 * k) (2 * j + 1)))
        (finiteStateGaussianStep
          (Paper.parisiCDF R.μ (rowGridLevel a (2 * k) (2 * j + 1)))
          (rowGaussianInput R (rowGridLevel a (2 * k) (2 * j + 1)) (rowGridLevel a (2 * k) (2 * j)))
          (energyGrid R g a (2 * k) (2 * j))) H := by
  have hn : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  have h1 : energyGrid R g a (2 * k) (2 * (j + 1)) H =
      finiteStateGaussianStep
        (Paper.parisiCDF R.μ (rowGridLevel a (2 * k) (2 * (j + 1))))
        (rowGaussianInput R (rowGridLevel a (2 * k) (2 * (j + 1))) (rowGridLevel a (2 * k) (2 * j + 1)))
        (energyGrid R g a (2 * k) (2 * j + 1)) H := by
    rw [hn]
    exact energyGrid_succ R g a (2 * k) (2 * j + 1) H
  have h2 : energyGrid R g a (2 * k) (2 * j + 1) =
      finiteStateGaussianStep
        (Paper.parisiCDF R.μ (rowGridLevel a (2 * k) (2 * j + 1)))
        (rowGaussianInput R (rowGridLevel a (2 * k) (2 * j + 1)) (rowGridLevel a (2 * k) (2 * j)))
        (energyGrid R g a (2 * k) (2 * j)) :=
    funext fun Y => energyGrid_succ R g a (2 * k) (2 * j) Y
  rw [h1, h2]

private theorem gaussianStep_refine_step {m : ℕ}
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (L₁ L₂ L₁₂ : Field m →L[ℝ] FiniteStateField (Configuration m))
    (F G : FiniteStateField (Configuration m) → ℝ)
    (hF : LipschitzWith 1 F) (hG : LipschitzWith 1 G) (hFG : ∀ Y, F Y ≤ G Y)
    (hsplit : finiteStateGaussianStep c L₁ (finiteStateGaussianStep c L₂ F) =
      finiteStateGaussianStep c L₁₂ F)
    (H : FiniteStateField (Configuration m)) :
    finiteStateGaussianStep c L₁₂ F H ≤
      finiteStateGaussianStep c L₁ (finiteStateGaussianStep d L₂ G) H := by
  rw [← hsplit]
  apply finiteStateGaussianStep_mono c hc.le L₁
  · exact finiteStateGaussianStep_lipschitz F hF c hc.le L₂
  · exact finiteStateGaussianStep_lipschitz G hG d (hc.le.trans hcd) L₂
  · intro Y
    exact (finiteStateGaussianStep_mono c hc.le L₂ F G hF hG hFG Y).trans
      (step_mass_mono hc hcd L₂ hG Y)

private theorem local_rowGridLevel_antitone (a : Level) (k : ℕ) :
    Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have h₁ : 0 ≤ 1-(a:ℝ) := sub_nonneg.mpr a.property.2
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h h₁) (Nat.cast_nonneg _)) _

private theorem energyGrid_refine {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hc : ∀ i, Monotone (R.clock i)) (hmass : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (a : Level) (k j : ℕ) (H : FiniteStateField (Configuration m)) :
    energyGrid R g a k j H ≤ energyGrid R g a (2*k) (2*j) H := by
  induction j generalizing H with
  | zero =>
    rw [Nat.mul_zero]
    exact (energyGrid_zero_eq R g a k (2*k) H).le
  | succ j ih =>
    let l := rowGridLevel a (2*k) (2*(j+1))
    let u := rowGridLevel a (2*k) (2*j+1)
    let r := rowGridLevel a (2*k) (2*j)
    have hlu : l ≤ u := local_rowGridLevel_antitone a _ (by omega)
    have hur : u ≤ r := local_rowGridLevel_antitone a _ (by omega)
    have hF : LipschitzWith 1 (energyGrid R g a k j) := energyGrid_lipschitz R g a k j
    have hG : LipschitzWith 1 (energyGrid R g a (2*k) (2*j)) :=
      energyGrid_lipschitz R g a (2*k) (2*j)
    rw [energyGrid_coarse_step R g a k j H, energyGrid_fine_step R g a k j H]
    exact gaussianStep_refine_step
      (hmass l) (Paper.parisiCDF_monotone _ hlu)
      (rowGaussianInput R l u) (rowGaussianInput R u r) (rowGaussianInput R l r)
      (energyGrid R g a k j) (energyGrid R g a (2*k) (2*j)) hF hG ih
      (rowGaussianStep_split R hc hlu hur (Paper.parisiCDF R.μ l) (energyGrid R g a k j) hF) H

private theorem dyadic_tendsto {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hc : ∀ i, Monotone (R.clock i)) (hmass : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun j : ℕ => gridPotential R g a (2^j) (2^j) x) atTop (𝓝 (rowPotential R g a x)) := by
  let f (j : ℕ) := gridPotential R g a (2^j) (2^j) x
  have hmono : Monotone f := monotone_nat_of_le_succ fun j => by
    simp only [f, pow_succ', ← marked_eq_uniform,
      markedGridPotential_eq_finiteStateGaussianTerminalCascade]
    exact energyGrid_refine R g hc hmass a (2^j) (2^j) _
  have hb : BddAbove (range f) := by
    refine ⟨rowAnnealedTail R g a x, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hself : rowGridLevel a (2^j) (2^j) = a := by
      unfold rowGridLevel
      have h : ((2^j : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero j (Nat.succ_ne_zero 1))
      rw [mul_div_cancel_right₀ _ h, sub_sub_cancel]
      exact Set.projIcc_of_mem _ a.property
    have hj := gridPotential_le_rowAnnealedTail R hc g a (2^j) (2^j) x
    rw [hself] at hj
    exact hj
  have ht := tendsto_atTop_ciSup hmono hb
  change Tendsto f atTop (𝓝 (limUnder atTop f))
  rw [ht.limUnder_eq]
  exact ht

private def cornerRow (D : Trial) : CascadeRow ((D.N-1)+2) :=
  twoProbeRow D (sourceFace 0 0)

private def restRow (D : Trial) : CascadeRow (D.N-1) where
  μ := D.profile.val
  s := D.s
  bondVar := fun _ => D.β^2 * oldTime D / D.N
  bondShift := fun _ => 0
  clock := fun _ q => fieldSpeed D.β D.ρ * (q : ℝ)

private def probeRow (D : Trial) : CascadeRow 2 where
  μ := D.profile.val
  s := D.s
  bondVar := fun _ => 0
  bondShift := fun _ => 0
  clock := fun _ q => fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q

private def restCoords {n : ℕ} {α : Type*} (x : Fin (n+2) → α) : Fin n → α :=
  fun i => x (Fin.castAdd 2 i)

private def probeCoords {n : ℕ} {α : Type*} (x : Fin (n+2) → α) : Fin 2 → α :=
  fun i => x (Fin.natAdd n i)

private def restEdge (n : ℕ) : Edge n ↪ Edge (n+2) where
  toFun e := ⟨(Fin.castAdd 2 e.1.1, Fin.castAdd 2 e.1.2), e.2⟩
  inj' e f h := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (congrArg (fun b : Edge (n+2) => b.1.1.val) h)
    · exact Fin.ext (congrArg (fun b : Edge (n+2) => b.1.2.val) h)

private def restDisorder (D : Trial) (g : Couplings ((D.N-1)+2)) : Couplings (D.N-1) :=
  fun e => g (restEdge _ e)

private theorem cornerRestClock (D : Trial) (i : Fin (D.N-1)) :
    (cornerRow D).clock (Fin.castAdd 2 i) = (restRow D).clock i := by
  funext q
  simp [cornerRow, restRow, twoProbeRow, i.isLt]

private theorem cornerProbeClock (D : Trial) (i : Fin 2) :
    (cornerRow D).clock (Fin.natAdd (D.N-1) i) = (probeRow D).clock i := by
  funext q
  have hz : sourceParameter 0 = 0 := Set.projIcc_of_mem _ (by simp)
  fin_cases i <;> simp [cornerRow, probeRow, twoProbeRow, sourceFace, hz, Fin.natAdd]

private theorem restClock_mono (D : Trial) (i : Fin (D.N-1)) :
    Monotone ((restRow D).clock i) :=
  fun _ _ h => mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) D.timeRange.1)

private theorem probeClock_mono (D : Trial) (hρ : 0 < D.ρ) (i : Fin 2) :
    Monotone ((probeRow D).clock i) := fun _ _ h =>
  add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) D.timeRange.1))
    (mul_le_mul_of_nonneg_left (extendedMean_monotone D hρ h) (Marked.incidentVariance_nonneg D))

private theorem cornerClock_mono (D : Trial) (hρ : 0 < D.ρ) (i : Fin ((D.N-1)+2)) :
    Monotone ((cornerRow D).clock i) :=
  Fin.addCases (fun i => cornerRestClock D i ▸ restClock_mono D i)
    (fun i => cornerProbeClock D i ▸ probeClock_mono D hρ i) i

private theorem trialMass_pos (D : Trial) (q : Level) : 0 < Paper.parisiCDF D.profile.val q :=
  D.floorRange.1.trans_le (scalarFloor_cdf_lower D.profile.property q.property.1)

private theorem cornerEnergy_split (D : Trial) (g : Couplings ((D.N-1)+2))
    (x : Fin ((D.N-1)+2) → ℝ) (σ : SourceSpin D) :
    rowEnergy (cornerRow D) g x σ =
      rowEnergy (restRow D) (restDisorder D g) (restCoords x) (restCoords σ) +
        rowEnergy (probeRow D) 0 (probeCoords x) (probeCoords σ) := by
  classical
  have hz : sourceParameter 0 = 0 := Set.projIcc_of_mem _ (by simp)
  unfold rowEnergy
  rw [Fin.sum_univ_add]
  simp only [probeRow, Real.sqrt_zero, zero_mul, Finset.sum_const_zero, add_zero]
  suffices h : (∑ e : Edge ((D.N-1)+2),
      (Real.sqrt ((cornerRow D).bondVar e) * g e + (cornerRow D).bondShift e) *
        Paper.spinSign (σ e.1.1) * Paper.spinSign (σ e.1.2)) =
      ∑ e : Edge (D.N-1), (Real.sqrt ((restRow D).bondVar e) * restDisorder D g e +
      (restRow D).bondShift e) * Paper.spinSign (restCoords σ e.1.1) *
        Paper.spinSign (restCoords σ e.1.2) by
    rw [h]
    unfold restCoords probeCoords
    ring
  let emb := restEdge (D.N-1)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro e _
    have he : ((emb e).1.2 : ℕ) < D.N-1 := e.1.2.isLt
    simp only [cornerRow, twoProbeRow, he, ite_eq_left, restRow, restDisorder, restCoords, add_zero]
    rfl
  · intro e _ he
    have h : ¬ e.1.2.val < D.N-1 := by
      intro ht
      have ht' : e.1.1.val < D.N-1 := (show e.1.1.val < e.1.2.val from e.2).trans ht
      let er : Edge (D.N-1) := ⟨(⟨e.1.1.val, ht'⟩, ⟨e.1.2.val, ht⟩), e.2⟩
      exact he (Finset.mem_map.mpr ⟨er, Finset.mem_univ er, rfl⟩)
    have hzero (i : Fin 2) : (sourceFace 0 0 i : ℝ) = 0 := by
      fin_cases i <;> simp [sourceFace, hz]
    simp [cornerRow, twoProbeRow, h, hzero]

private def splitPi (n k : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin (n+k) → α) ≃ᵐ ((Fin n → α) × (Fin k → α)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+k) => α) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => α))

private theorem splitPi_apply {n k : ℕ} {α : Type*} [MeasurableSpace α]
    (x : Fin (n+k) → α) :
    splitPi n k α x = (fun i => x (Fin.castAdd k i), fun i => x (Fin.natAdd n i)) := rfl

private theorem splitWiener (n k : ℕ) :
    MeasurePreserving (splitPi n k Paper.BrownianSample) (vectorBrownianMeasure (n+k))
      ((vectorBrownianMeasure n).prod (vectorBrownianMeasure k)) := by
  unfold splitPi vectorBrownianMeasure
  exact (measurePreserving_sumPiEquivProdPi (fun _ => Paper.canonicalBrownianMeasure)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (n+k) => Paper.canonicalBrownianMeasure) finSumFinEquiv).symm

private theorem cornerEdge_rest (D : Trial) (a b : Level) (x : Fin ((D.N-1)+2) → ℝ)
    (w : VectorBrownianSample ((D.N-1)+2)) :
    restCoords (edgeField (cornerRow D) a x w b) =
      edgeField (restRow D) a (restCoords x) (restCoords w) b := by
  funext i
  simp only [restCoords, edgeField, cornerRestClock]

private theorem cornerEdge_probe (D : Trial) (a b : Level) (x : Fin ((D.N-1)+2) → ℝ)
    (w : VectorBrownianSample ((D.N-1)+2)) :
    probeCoords (edgeField (cornerRow D) a x w b) =
      edgeField (probeRow D) a (probeCoords x) (probeCoords w) b := by
  funext i
  simp only [probeCoords, edgeField, cornerProbeClock]

private def partition {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :=
  ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)

private theorem partition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    0 < partition R g x := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem cornerPartition_split (D : Trial) (g : Couplings ((D.N-1)+2))
    (x : Fin ((D.N-1)+2) → ℝ) :
    partition (cornerRow D) g x =
      partition (restRow D) (restDisorder D g) (restCoords x) *
        partition (probeRow D) 0 (probeCoords x) := by
  classical
  let e := splitPi (D.N-1) 2 Bool
  unfold partition
  symm
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv e.toEquiv.symm _ _ (fun s => by
    have h := e.apply_symm_apply s
    rw [splitPi_apply] at h
    rw [cornerEnergy_split, Real.exp_add]
    exact congrArg₂ (· * ·)
      (congrArg (fun t => Real.exp (rowEnergy (restRow D) (restDisorder D g) (restCoords x) t))
        (congrArg Prod.fst h).symm)
      (congrArg (fun t => Real.exp (rowEnergy (probeRow D) 0 (probeCoords x) t))
        (congrArg Prod.snd h).symm))

private theorem integrable_gridExp {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hc : ∀ i, Monotone (R.clock i)) (s : Level) (k j : ℕ) (a : Level)
    (ha : a ≤ rowGridLevel s k j) (x : Fin m → ℝ) {c : ℝ} (hm : c ∈ Icc 0 1) :
    Integrable (fun w => Real.exp (c * gridPotential R g s k j
        (edgeField R a x w (rowGridLevel s k j)))) (vectorBrownianMeasure m) := by
  refine (rowAnnealed_brownian_tail R hc g a _ ha x).1.mono' ?_ (.of_forall fun w => ?_)
  · have hfield := (measurable_edgeField_fixed R a (rowGridLevel s k j)).comp
      ((measurable_const (a := x)).prodMk measurable_id)
    have h := (Marked.measurable_gridPotential R (fun i => (hc i).measurable) k j).comp
      ((measurable_const (a := g)).prodMk ((measurable_const (a := s)).prodMk hfield))
    have h' : Measurable (fun w => gridPotential R g s k j
        (edgeField R a x w (rowGridLevel s k j))) :=
      h
    exact (h'.const_mul c).exp.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc
      _ ≤ c * rowAnnealedTail R g (rowGridLevel s k j) (edgeField R a x w (rowGridLevel s k j)) :=
        mul_le_mul_of_nonneg_left (gridPotential_le_rowAnnealedTail R hc g s k j _) hm.1
      _ ≤ _ := mul_le_of_le_one_left (rowAnnealedTail_nonneg R hc g _ _) hm.2

private theorem cornerGrid_split (D : Trial) (hρ : 0 < D.ρ) (g : Couplings ((D.N-1)+2))
    (a : Level) (k j : ℕ) (x : Fin ((D.N-1)+2) → ℝ) :
    gridPotential (cornerRow D) g a k j x =
      gridPotential (restRow D) (restDisorder D g) a k j (restCoords x) +
        gridPotential (probeRow D) 0 a k j (probeCoords x) := by
  induction j generalizing x with
  | zero =>
    change Real.log (partition (cornerRow D) g x) =
      Real.log (partition (restRow D) (restDisorder D g) (restCoords x)) +
        Real.log (partition (probeRow D) 0 (probeCoords x))
    rw [cornerPartition_split, Real.log_mul (partition_pos _ _ _).ne' (partition_pos _ _ _).ne']
  | succ j ih =>
    let l := rowGridLevel a k (j+1)
    let r := rowGridLevel a k j
    let c := Paper.parisiCDF D.profile.val l
    have hm : c ∈ Icc (0 : ℝ) 1 := ⟨(trialMass_pos D l).le, Paper.parisiCDF_le_one _ _⟩
    have hle : l ≤ r := local_rowGridLevel_antitone a k (Nat.le_succ j)
    have hn : c ≠ 0 := (trialMass_pos D l).ne'
    let F (w : VectorBrownianSample (D.N-1)) := Real.exp (c * gridPotential (restRow D)
      (restDisorder D g) a k j (edgeField (restRow D) l (restCoords x) w r))
    let G (w : VectorBrownianSample 2) := Real.exp (c * gridPotential (probeRow D)
      0 a k j (edgeField (probeRow D) l (probeCoords x) w r))
    have hF : Integrable F (vectorBrownianMeasure _) :=
      integrable_gridExp _ _ (restClock_mono D) a k j l hle _ hm
    have hG : Integrable G (vectorBrownianMeasure _) :=
      integrable_gridExp _ _ (probeClock_mono D hρ) a k j l hle _ hm
    have hI : (∫ w, Real.exp (c * gridPotential (cornerRow D) g a k j
        (edgeField (cornerRow D) l x w r)) ∂vectorBrownianMeasure ((D.N-1)+2)) =
        (∫ w, F w ∂vectorBrownianMeasure (D.N-1)) * ∫ w, G w ∂vectorBrownianMeasure 2 := by
      simp only [ih, cornerEdge_rest, cornerEdge_probe, mul_add, Real.exp_add]
      change (∫ w, F (restCoords w) * G (probeCoords w) ∂vectorBrownianMeasure _) = _
      let e := splitPi (D.N-1) 2 Paper.BrownianSample
      calc
        _ = ∫ w, F w.1 * G w.2 ∂(vectorBrownianMeasure (D.N-1)).prod (vectorBrownianMeasure 2) :=
          (splitWiener (D.N-1) 2).integral_comp e.measurableEmbedding _
        _ = _ := integral_prod_mul F G
    have hpF : 0 < ∫ w, F w ∂vectorBrownianMeasure (D.N-1) := integral_exp_pos hF
    have hpG : 0 < ∫ w, G w ∂vectorBrownianMeasure 2 := integral_exp_pos hG
    simp only [gridPotential]
    change (if c = 0 then _ else _) = (if c = 0 then _ else _) + (if c = 0 then _ else _)
    simp only [hn, ite_false]
    change Real.log (∫ w, Real.exp (c * gridPotential (cornerRow D) g a k j
        (edgeField (cornerRow D) l x w r)) ∂vectorBrownianMeasure ((D.N-1)+2)) / c =
      Real.log (∫ w, F w ∂vectorBrownianMeasure (D.N-1)) / c +
        Real.log (∫ w, G w ∂vectorBrownianMeasure 2) / c
    rw [hI, Real.log_mul hpF.ne' hpG.ne', add_div]

private theorem cornerPotential_split (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) :
    rowPotential (cornerRow D) g a x =
      rowPotential (restRow D) (restDisorder D g) a (restCoords x) +
        rowPotential (probeRow D) 0 a (probeCoords x) := by
  refine tendsto_nhds_unique
    (dyadic_tendsto _ _ (cornerClock_mono D hρ) (trialMass_pos D) a x) ?_
  simpa only [cornerGrid_split D hρ] using
    (dyadic_tendsto (restRow D) (restDisorder D g) (restClock_mono D)
      (trialMass_pos D) a (restCoords x)).add
      (dyadic_tendsto (probeRow D) (0 : Couplings 2) (probeClock_mono D hρ)
        (trialMass_pos D) a (probeCoords x))

private theorem local_markedGridPotential_terminal_lower {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (q : ℕ → Level) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ markedGridPotential R g q 0 x := by
  classical
  let σ : Configuration m := fun i => if 0 ≤ x i then true else false
  have hf : 0 ≤ ∑ i, x i * Paper.spinSign (σ i) := by
    apply Finset.sum_nonneg
    intro i _
    by_cases h : 0 ≤ x i
    · simp [σ, h, Paper.spinSign]
    · have h' := (lt_of_not_ge h).le
      simp [σ, h, Paper.spinSign, h']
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
  rw [markedGridPotential, ← Real.log_exp (-rowBondAbsSum R g)]
  apply Real.log_le_log (Real.exp_pos _)
  exact (Real.exp_le_exp.mpr he).trans
    (Finset.single_le_sum (fun τ _ => (Real.exp_pos (rowEnergy R g x τ)).le)
      (Finset.mem_univ σ))

private theorem grid_lower {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hc : ∀ i, Monotone (R.clock i)) (hmass : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ gridPotential R g a k j x := by
  induction j generalizing x with
  | zero => exact local_markedGridPotential_terminal_lower R g (rowGridLevel a k) x
  | succ j ih =>
    let l := rowGridLevel a k (j+1)
    let r := rowGridLevel a k j
    let c := Paper.parisiCDF R.μ l
    let f (w : VectorBrownianSample m) :=
      Real.exp (c * gridPotential R g a k j (edgeField R l x w r))
    have hi : Integrable f (vectorBrownianMeasure m) :=
      integrable_gridExp R g hc a k j l (local_rowGridLevel_antitone a k (Nat.le_succ j)) x
        ⟨(hmass l).le, Paper.parisiCDF_le_one _ _⟩
    have hI : Real.exp (c * -rowBondAbsSum R g) ≤ ∫ w, f w ∂vectorBrownianMeasure m := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const _) hi
          (fun w => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih _) (hmass l).le))
    have hlog := Real.log_le_log (Real.exp_pos _) hI
    rw [Real.log_exp] at hlog
    rw [gridPotential]
    change _ ≤ if c = 0 then _ else Real.log (∫ w, f w ∂vectorBrownianMeasure m) / c
    rw [ite_eq_right (hmass l).ne', le_div_iff₀ (hmass l), mul_comm]
    exact hlog

private theorem potential_bounds {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hc : ∀ i, Monotone (R.clock i)) (hmass : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (a : Level) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ rowPotential R g a x ∧ rowPotential R g a x ≤ rowAnnealedTail R g 0 x := by
  have ht := dyadic_tendsto R g hc hmass a x
  constructor
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      (fun j => grid_lower R g hc hmass a _ _ x)
  · apply le_of_tendsto_of_tendsto' ht tendsto_const_nhds
    intro j
    apply (gridPotential_le_rowAnnealedTail R hc g a (2^j) (2^j) x).trans
    unfold rowAnnealedTail
    gcongr
    exact hc _ (bot_le : (0 : Level) ≤ rowGridLevel a (2^j) (2^j))

private theorem potential_along_edge_integrable {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hc : ∀ i, Monotone (R.clock i)) (hmass : ∀ q : Level, 0 < Paper.parisiCDF R.μ q)
    (a : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m)
    (ν : Measure Level) [IsFiniteMeasure ν] :
    Integrable (fun b => rowPotential R g b (edgeField R a x w b)) ν := by
  let y := fun b => edgeField R a x w b
  have hy : Measurable y := (measurable_edgeField R (fun i => (hc i).measurable)).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hmeas : Measurable (fun b : Level => rowPotential R g b (y b)) :=
    (Marked.measurable_rowPotential R (fun i => (hc i).measurable)).comp
      ((measurable_const (a := g)).prodMk (measurable_id.prodMk hy))
  have hB (i : Fin m) : ∃ C, ∀ t ∈ Icc 0 (R.clock i 1 - R.clock i a).toNNReal,
      ‖Paper.canonicalBrownian t (w i)‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      (Paper.continuous_canonicalBrownian (w i)).continuousOn
  choose C hC using hB
  let B (i : Fin m) := ‖x i‖ + C i
  let S : Set (Fin m → ℝ) := univ.pi (fun i => Icc (-B i) (B i))
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem (b : Level) : y b ∈ S := by
    apply mem_univ_pi.mpr
    intro i
    have hb := hC i (R.clock i b - R.clock i a).toNNReal
      ⟨bot_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hc i b.property.2) _)⟩
    apply abs_le.mp
    change |x i + Paper.canonicalBrownian (R.clock i b - R.clock i a).toNNReal (w i)| ≤ B i
    apply (abs_add_le _ _).trans
    simpa only [B, Real.norm_eq_abs] using add_le_add (le_refl (|x i|)) hb
  have hcont : Continuous (rowAnnealedTail R g 0) := by
    unfold rowAnnealedTail rowEnergy
    apply Continuous.add _ continuous_const
    apply Continuous.log
    · fun_prop
    · intro z
      positivity
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max (rowBondAbsSum R g) M) (.of_forall fun b => ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨hl, hu⟩ := potential_bounds R g hc hmass b (y b)
  exact ⟨(neg_le_neg (le_max_left _ _)).trans hl,
    hu.trans ((le_abs_self _).trans ((hM _ (hmem b)).trans (le_max_right _ _)))⟩

private theorem edgeDensity_split (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings ((D.N-1)+2)) (a b : Level) (x : Fin ((D.N-1)+2) → ℝ)
    (w : VectorBrownianSample ((D.N-1)+2)) :
    rowEdgeDensity (cornerRow D) (g,a,b,x) w =
      rowEdgeDensity (restRow D) (restDisorder D g,a,b,restCoords x) (restCoords w) *
        rowEdgeDensity (probeRow D) (0,a,b,probeCoords x) (probeCoords w) := by
  unfold rowEdgeDensity
  dsimp only
  by_cases hab : a = b
  · simp [hab]
  simp only [hab, ite_false, cornerPotential_split D hρ, cornerEdge_rest, cornerEdge_probe]
  let ν := QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
  change ENNReal.ofReal (Real.exp
      ((D.profile.val : Measure Level).real (Iio b) * (_ + _) -
        Paper.parisiCDF D.profile.val a * (_ + _) -
        ∫ r in Ioo a b, (_ + _) ∂ν)) = _
  have h₁ := (potential_along_edge_integrable (restRow D) (restDisorder D g)
    (restClock_mono D) (trialMass_pos D) a (restCoords x) (restCoords w) ν).integrableOn
    (s := Ioo a b)
  have h₂ := (potential_along_edge_integrable (probeRow D) (0 : Couplings 2)
    (probeClock_mono D hρ) (trialMass_pos D) a (probeCoords x) (probeCoords w) ν).integrableOn
    (s := Ioo a b)
  rw [integral_add h₁ h₂, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  change _ = (D.profile.val : Measure Level).real (Iio b) * _ - Paper.parisiCDF D.profile.val a * _ -
      (∫ r in Ioo a b, _ ∂ν) + ((D.profile.val : Measure Level).real (Iio b) * _ -
        Paper.parisiCDF D.profile.val a * _ - (∫ r in Ioo a b, _ ∂ν))
  ring

private theorem gibbsDensity_split (D : Trial) (g : Couplings ((D.N-1)+2))
    (x : Fin ((D.N-1)+2) → ℝ) (σ : SourceSpin D) :
    gibbsDensity (cornerRow D) (g,x) σ =
      gibbsDensity (restRow D) (restDisorder D g, restCoords x) (restCoords σ) *
        gibbsDensity (probeRow D) (0, probeCoords x) (probeCoords σ) := by
  unfold gibbsDensity
  change ENNReal.ofReal (Real.exp (rowEnergy (cornerRow D) g x σ) / partition (cornerRow D) g x) =
    ENNReal.ofReal (Real.exp (rowEnergy (restRow D) (restDisorder D g) (restCoords x) (restCoords σ)) /
      partition (restRow D) (restDisorder D g) (restCoords x)) *
    ENNReal.ofReal (Real.exp (rowEnergy (probeRow D) 0 (probeCoords x) (probeCoords σ)) /
      partition (probeRow D) 0 (probeCoords x))
  rw [cornerEnergy_split, cornerPartition_split, Real.exp_add, mul_div_mul_comm, ENNReal.ofReal_mul]
  exact div_nonneg (Real.exp_pos _).le (partition_pos _ _ _).le

private abbrev TreeRecord (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  Records (VectorBrownianSample m) (Configuration m) T

private def recordDensity {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (z : RowEntrance m) (w : TreeRecord m T) : ℝ≥0∞ :=
  match T with
  | .leaf => gibbsDensity R z w
  | .fork S U => recordDensity R q S z w.1 * recordDensity R q U z w.2
  | @FiniteTerminalGenealogy.advance d U =>
    rowEdgeDensity R (z.1, q (d+1), q d, z.2) w.1 *
      recordDensity R q U (advanceRowEntrance R (q (d+1)) (q d) (z,w.1)) w.2
termination_by structural T

private theorem local_measurable_gibbsDensity {m : ℕ} (R : CascadeRow m) :
    Measurable (Function.uncurry (gibbsDensity R)) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact ((Real.measurable_exp.comp (measurable_rowEnergy R σ)).div
    (Finset.measurable_sum _ fun τ _ => Real.measurable_exp.comp (measurable_rowEnergy R τ))).ennreal_ofReal

private theorem measurable_recordDensity {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hc : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j) :
    Measurable (Function.uncurry (recordDensity R q T)) := by
  induction T with
  | leaf => exact local_measurable_gibbsDensity R
  | fork S U ihS ihU =>
    exact (ihS.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (ihU.comp (measurable_fst.prodMk measurable_snd.snd))
  | @advance d U ih =>
    exact ((measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp
        (show Measurable (fun p : RowEntrance m × TreeRecord m (.advance U) =>
          ((p.1.1,q (d+1),q d,p.1.2),p.2.1)) from by fun_prop)).mul
      (ih.comp (((measurable_advanceRowEntrance R (q (d+1)) (q d)).comp
        (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))

private theorem recordDensity_finite {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (z : RowEntrance m) (w : TreeRecord m T) :
    recordDensity R q T z w ≠ ⊤ := by
  induction T generalizing z with
  | leaf => exact ENNReal.ofReal_ne_top
  | fork S U ihS ihU => exact ENNReal.mul_ne_top (ihS _ _) (ihU _ _)
  | advance U ih => exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih _ _)

private theorem finite_reference {m j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf =>
    change IsFiniteMeasure (Measure.count : Measure (Configuration m))
    infer_instance
  | fork S U ihS ihU =>
    change IsFiniteMeasure ((referenceContinuation m S).prod (referenceContinuation m U))
    infer_instance
  | advance U ih =>
    change IsFiniteMeasure ((vectorBrownianMeasure m).prod (referenceContinuation m U))
    infer_instance

private theorem bind_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [IsFiniteMeasure ν]
    (f : A → ℝ≥0∞) (g : A → B → ℝ≥0∞) (hf : Measurable f)
    (hg : Measurable (Function.uncurry g)) (hgfin : ∀ a b, g a b ≠ ⊤) :
    (μ.withDensity f).bind (fun a => (ν.withDensity (g a)).map (Prod.mk a)) =
      (μ.prod ν).withDensity (fun z => f z.1 * g z.1 z.2) := by
  let κ := Kernel.const A ν
  have : IsSFiniteKernel (κ.withDensity g) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ hgfin
  have hk a : κ.withDensity g a = ν.withDensity (g a) := Kernel.withDensity_apply κ hg a
  simp_rw [← hk]
  rw [← measure_compProd_eq_bind_record, Measure.withDensity_compProd_withDensity hf hg]
  change (μ ⊗ₘ Kernel.const A ν).withDensity _ = _
  rw [Measure.compProd_const]

private theorem treeContinuation_density {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hc : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j) (z : RowEntrance m) :
    treeContinuation R z.1 q T z.2 = (referenceContinuation m T).withDensity (recordDensity R q T z) := by
  induction T generalizing z with
  | leaf => rfl
  | fork S U ihS ihU =>
    have := finite_reference (m := m) S
    have := finite_reference (m := m) U
    have hS : Measurable (recordDensity R q S z) :=
      (measurable_recordDensity R q hc S).comp measurable_prodMk_left
    have hU : Measurable (recordDensity R q U z) :=
      (measurable_recordDensity R q hc U).comp measurable_prodMk_left
    rw [treeContinuation, ihS, ihU, prod_withDensity hS hU]
    rfl
  | @advance d U ih =>
    have := finite_reference (m := m) U
    rw [treeContinuation]
    let a := q (d+1)
    let b := q d
    let f := rowEdgeDensity R (z.1,a,b,z.2)
    let g := fun w => recordDensity R q U (advanceRowEntrance R a b (z,w))
    have he (w : VectorBrownianSample m) :
        treeContinuation R z.1 q U (edgeField R a z.2 w b) =
          (referenceContinuation m U).withDensity (g w) :=
      ih (advanceRowEntrance R a b (z,w))
    change ((vectorBrownianMeasure m).withDensity f).bind (fun w =>
      (treeContinuation R z.1 q U (edgeField R a z.2 w b)).map (Prod.mk w)) = _
    simp only [he]
    have hf : Measurable f :=
      (measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp measurable_prodMk_left
    have hg : Measurable (Function.uncurry g) :=
      (measurable_recordDensity R q hc U).comp
        (((measurable_advanceRowEntrance R a b).comp
          ((measurable_const (a := z)).prodMk measurable_fst)).prodMk measurable_snd)
    exact bind_density _ _ f g hf hg (fun _ _ => recordDensity_finite R q U _ _)

private theorem bind_const_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [IsFiniteMeasure ν]
    (g : A → B → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (hgfin : ∀ a b, g a b ≠ ⊤) :
    μ.bind (fun a => (ν.withDensity (g a)).map (Prod.mk a)) =
      (μ.prod ν).withDensity (fun z => g z.1 z.2) := by
  simpa only [withDensity_const, one_smul, one_mul] using
    bind_density μ ν (fun _ => 1) g measurable_const hg hgfin

private theorem rawLaw_density {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hc : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j) :
    rawLaw R q T = ((rowRoot R).prod (referenceContinuation m T)).withDensity
      (fun w => recordDensity R q T (w.1,0) w.2) := by
  have := finite_reference (m := m) T
  have : SFinite (rowRoot R) := by unfold rowRoot; infer_instance
  unfold rawLaw
  have he (g : Couplings m) : treeContinuation R g q T 0 =
      (referenceContinuation m T).withDensity (recordDensity R q T (g,0)) :=
    treeContinuation_density R q hc T (g,0)
  simp only [he]
  exact bind_const_density _ _ _
    ((measurable_recordDensity R q hc T).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    (fun _ _ => recordDensity_finite R q T _ _)

private def shuffle {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] : ((A × B) × (C × E)) ≃ᵐ ((A × C) × (B × E)) where
  toEquiv := Equiv.prodProdProdComm A B C E
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

private theorem prod_preserving {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] {μ : Measure A} {ν : Measure B}
    {μ' : Measure C} {ν' : Measure E} [SFinite μ] [SFinite ν] {f : A → C} {g : B → E}
    (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') :=
  ⟨hf.measurable.prodMap hg.measurable,
    (Measure.map_prod_map μ ν hf.measurable hg.measurable).symm.trans (by rw [hf.map_eq, hg.map_eq])⟩

private theorem shuffle_preserving {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] (μ : Measure A) (ν : Measure B)
    (ξ : Measure C) (η : Measure E) [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving shuffle ((μ.prod ν).prod (ξ.prod η)) ((μ.prod ξ).prod (ν.prod η)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ξ.prod η)
  have h₂ := (measurePreserving_prodAssoc ν ξ η).symm MeasurableEquiv.prodAssoc
  have h₃ := prod_preserving (Measure.measurePreserving_swap (μ := ν) (ν := ξ)) (MeasurePreserving.id η)
  have h₄ := measurePreserving_prodAssoc ξ ν η
  have h₅ := (measurePreserving_prodAssoc μ ξ (ν.prod η)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp ((prod_preserving (MeasurePreserving.id μ) (h₄.comp (h₃.comp h₂))).comp h₁)

private theorem splitCount (n k : ℕ) :
    MeasurePreserving (splitPi n k Bool) Measure.count (Measure.count.prod Measure.count) := by
  let e := splitPi n k Bool
  refine ⟨e.measurable, Measure.ext_of_singleton fun z => ?_⟩
  change (Measure.count.map e) {z} = (Measure.count.prod Measure.count) {z}
  have hz : e ⁻¹' {z} = {e.symm z} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact e.injective (h.trans (e.apply_symm_apply z).symm)
    · intro h
      rw [h, e.apply_symm_apply]
  rw [e.measurableEmbedding.map_apply, hz]
  conv_rhs => rw [← singleton_prod_singleton, Measure.prod_prod]
  simp

private def splitRecord (n : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    TreeRecord (n+2) T ≃ᵐ (TreeRecord n T × TreeRecord 2 T) :=
  match T with
  | .leaf => splitPi n 2 Bool
  | .fork S U => ((splitRecord n S).prodCongr (splitRecord n U)).trans shuffle
  | .advance U => ((splitPi n 2 Paper.BrownianSample).prodCongr (splitRecord n U)).trans shuffle
termination_by structural T

private theorem splitReference (n : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    MeasurePreserving (splitRecord n T) (referenceContinuation (n+2) T)
      ((referenceContinuation n T).prod (referenceContinuation 2 T)) := by
  induction T with
  | leaf => exact splitCount n 2
  | fork S U hS hU =>
    have := finite_reference (m := n+2) S
    have := finite_reference (m := n+2) U
    have := finite_reference (m := n) S
    have := finite_reference (m := n) U
    have := finite_reference (m := 2) S
    have := finite_reference (m := 2) U
    exact (shuffle_preserving _ _ _ _).comp (prod_preserving hS hU)
  | advance U hU =>
    have := finite_reference (m := n+2) U
    have := finite_reference (m := n) U
    have := finite_reference (m := 2) U
    exact (shuffle_preserving _ _ _ _).comp (prod_preserving (splitWiener n 2) hU)

private theorem recordDensity_split (D : Trial) (hρ : 0 < D.ρ) (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (z : RowEntrance ((D.N-1)+2))
    (w : TreeRecord ((D.N-1)+2) T) :
    recordDensity (cornerRow D) q T z w =
      recordDensity (restRow D) q T (restDisorder D z.1, restCoords z.2)
        ((splitRecord (D.N-1) T) w).1 *
      recordDensity (probeRow D) q T (0, probeCoords z.2) ((splitRecord (D.N-1) T) w).2 := by
  induction T generalizing z with
  | leaf => exact gibbsDensity_split D z.1 z.2 w
  | fork S U hS hU =>
    simp only [recordDensity, hS, hU]
    exact mul_mul_mul_comm _ _ _ _
  | @advance d U ih =>
    rw [recordDensity, edgeDensity_split D hρ, ih]
    simp only [advanceRowEntrance, cornerEdge_rest, cornerEdge_probe]
    exact mul_mul_mul_comm _ _ _ _

private theorem map_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (f : B → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg e.measurable]
  change (∫⁻ a, (g ∘ e) a ∂μ.withDensity (f ∘ e)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp e.measurable)
    (hg.comp e.measurable), lintegral_withDensity_eq_lintegral_mul _ hf hg,
    lintegral_map (hf.mul hg) e.measurable]
  rfl

private def splitRaw (n : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    (Couplings (n+2) × TreeRecord (n+2) T) ≃ᵐ
      ((Couplings (n+2) × TreeRecord n T) × TreeRecord 2 T) :=
  ((MeasurableEquiv.refl _).prodCongr (splitRecord n T)).trans MeasurableEquiv.prodAssoc.symm

private theorem splitRaw_preserving (D : Trial) (hρ : 0 < D.ρ)
    {j : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    ∃ μ : Measure (Couplings ((D.N-1)+2) × TreeRecord (D.N-1) T),
      ∃ ν : Measure (TreeRecord 2 T),
        SFinite μ ∧ SFinite ν ∧
          MeasurePreserving (splitRaw (D.N-1) T) (rawLaw (cornerRow D) q T) (μ.prod ν) := by
  let n := D.N-1
  let R := cornerRow D
  let e := splitRaw n T
  let L := (rowRoot R).prod (referenceContinuation n T)
  let M := referenceContinuation 2 T
  let f := fun z : Couplings (n+2) × TreeRecord n T =>
    recordDensity (restRow D) q T (restDisorder D z.1, 0) z.2
  let g := recordDensity (probeRow D) q T (0, 0)
  have := finite_reference (m := n+2) T
  have := finite_reference (m := n) T
  have := finite_reference (m := 2) T
  have : SFinite (rowRoot R) := by unfold rowRoot; infer_instance
  have hr : Measurable (restDisorder D) := Measurable.of_eval fun i => measurable_pi_apply (restEdge n i)
  have hf : Measurable f :=
    (measurable_recordDensity (restRow D) q (fun i => (restClock_mono D i).measurable) T).comp
      (((hr.comp measurable_fst).prodMk (measurable_const (a := (0 : Fin n → ℝ)))).prodMk measurable_snd)
  have hg : Measurable g :=
    (measurable_recordDensity _ q (fun i => (probeClock_mono D hρ i).measurable) T).comp
      measurable_prodMk_left
  have href : MeasurePreserving e ((rowRoot R).prod (referenceContinuation (n+2) T)) (L.prod M) :=
    ((measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc).comp
      (prod_preserving (MeasurePreserving.id _) (splitReference n T))
  refine ⟨L.withDensity f, M.withDensity g, inferInstance, inferInstance, e.measurable, ?_⟩
  rw [rawLaw_density R q (fun i => (cornerClock_mono D hρ i).measurable), prod_withDensity hf hg]
  have he : (fun w : Couplings (n+2) × TreeRecord (n+2) T =>
      recordDensity R q T (w.1,0) w.2) = (fun w => f w.1 * g w.2) ∘ e := by
    funext w
    exact recordDensity_split D hρ q T (w.1,0) w.2
  rw [he]
  let F : (Couplings (n+2) × TreeRecord n T) × TreeRecord 2 T → ℝ≥0∞ := fun w => f w.1 * g w.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  exact (map_density e _ F hF).trans (congrArg (fun m => m.withDensity F) href.map_eq)

private theorem splitRecord_spin (n : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) (w : TreeRecord (n+2) T) :
    restCoords (spinAt (E := VectorBrownianSample (n+2)) a w) =
        spinAt (E := VectorBrownianSample n) a ((splitRecord n T) w).1 ∧
      probeCoords (spinAt (E := VectorBrownianSample (n+2)) a w) =
        spinAt (E := VectorBrownianSample 2) a ((splitRecord n T) w).2 := by
  induction T with
  | leaf => exact ⟨rfl, rfl⟩
  | fork S U hS hU =>
    rcases a with a | a
    · exact hS a w.1
    · exact hU a w.2
  | advance U hU => exact hU a w.2

private def readout {k : ℕ} (m : ℕ) (G : OriginalTree k) (w : TreeRecord m G.tree) :
    Fin k → Configuration m :=
  fun i => spinAt (E := VectorBrownianSample m) (G.labels i) w

private theorem measurable_readout {k : ℕ} (m : ℕ) (G : OriginalTree k) :
    Measurable (readout m G) :=
  Measurable.of_eval fun i => measurable_observationLeafSpin G.tree (G.labels i)

private theorem product_expectations {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (h : (μ.prod ν) univ = 1) (f : A → ℝ) (g : B → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫ z, f z.1 * g z.2 ∂μ.prod ν) =
      (∫ z, f z.1 ∂μ.prod ν) * ∫ z, g z.2 ∂μ.prod ν := by
  have hμ : (∫ z, f z.1 ∂μ.prod ν) = (ν univ).toReal * ∫ z, f z ∂μ := by
    rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
      Measure.map_fst_prod, integral_smul_measure, smul_eq_mul]
  have hν : (∫ z, g z.2 ∂μ.prod ν) = (μ univ).toReal * ∫ z, g z ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
      Measure.map_snd_prod, integral_smul_measure, smul_eq_mul]
  have hmass : (ν univ).toReal * (μ univ).toReal = 1 := by
    rw [← ENNReal.toReal_mul, mul_comm, ← Measure.prod_prod, univ_prod_univ, h, ENNReal.toReal_one]
  rw [integral_prod_mul, hμ, hν, mul_mul_mul_comm, hmass, one_mul]

private theorem preserving_product_expectations {Ω A B : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (e : Ω ≃ᵐ (A × B)) (P : Measure Ω) (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] (he : MeasurePreserving e P (μ.prod ν))
    (hP : P univ = 1) (f : A → ℝ) (g : B → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫ z, g (e z).2 * f (e z).1 ∂P) =
      (∫ z, g (e z).2 ∂P) * ∫ z, f (e z).1 ∂P := by
  have hmass : (μ.prod ν) univ = 1 := by
    rw [← he.map_eq, Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, hP]
  calc
    _ = ∫ z, g z.2 * f z.1 ∂μ.prod ν := he.integral_comp' _
    _ = (∫ z, g z.2 ∂μ.prod ν) * ∫ z, f z.1 ∂μ.prod ν := by
      simpa only [mul_comm] using product_expectations μ ν hmass f g hf hg
    _ = _ := congrArg₂ (· * ·) (he.integral_comp' _).symm (he.integral_comp' _).symm

private def restReadout {n k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration (n+2)) → ℝ) (w : TreeRecord n G.tree) : ℝ :=
  F (fun i => Fin.append (readout n G w i) (fun _ => false))

private def probeReadout {n k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration (n+2)) → ℝ) (w : TreeRecord 2 G.tree) : ℝ :=
  F (fun i => Fin.append (fun _ => false) (readout 2 G w i))

private theorem measurable_restReadout {n k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration (n+2)) → ℝ) : Measurable (restReadout G F) :=
  (measurable_of_countable (fun σ : Fin k → Configuration n =>
    F (fun i => Fin.append (σ i) (fun _ => false)))).comp (measurable_readout n G)

private theorem measurable_probeReadout {n k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration (n+2)) → ℝ) : Measurable (probeReadout G F) :=
  (measurable_of_countable (fun σ : Fin k → Configuration 2 =>
    F (fun i => Fin.append (fun _ => false) (σ i)))).comp (measurable_readout 2 G)

set_option maxHeartbeats 1000000 in
private theorem originalTestValue_mul_corner {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (hD : sourceTestDomain D K trial)
    {k : ℕ} (G : OriginalTree k) (S T : SourceTest D k)
    (hS : DependsOn (Fin.natAdd (D.N-1) : Fin 2 → _) S)
    (hT : DependsOn (Fin.castAdd 2 : Fin (D.N-1) → _) T) :
    originalTestValue D (sourceFace 0 0) G (fun σ => S σ * T σ) =
      originalTestValue D (sourceFace 0 0) G S * originalTestValue D (sourceFace 0 0) G T := by
  let n := D.N - 1
  let e := splitRaw n G.tree
  let P := rawLaw (cornerRow D) G.level G.tree
  obtain ⟨μ, ν, hμ, hν, hsplit⟩ := splitRaw_preserving D (sourceTestDomain_positiveTime hD) G.level G.tree
  have := hμ
  have := hν
  have hp : IsProbabilityMeasure P :=
    (normal D K trial hD.2.1 hD.2.2 (sourceFace 0 0)).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let f (z : Couplings (n+2) × TreeRecord n G.tree) := restReadout G T z.2
  let g : TreeRecord 2 G.tree → ℝ := probeReadout G S
  have hf : Measurable f := (measurable_restReadout G T).comp measurable_snd
  have hg : Measurable g := measurable_probeReadout G S
  have hf_eq (z : Couplings (n+2) × TreeRecord (n+2) G.tree) :
      T (readout (n+2) G z.2) = f (e z).1 := by
    apply hT
    intro i j
    change readout (n+2) G z.2 i (Fin.castAdd 2 j) =
      Fin.append (readout n G ((splitRecord n G.tree) z.2).1 i) (fun _ => false) (Fin.castAdd 2 j)
    rw [Fin.append_left]
    exact congrFun (splitRecord_spin n G.tree (G.labels i) z.2).1 j
  have hg_eq (z : Couplings (n+2) × TreeRecord (n+2) G.tree) :
      S (readout (n+2) G z.2) = g (e z).2 := by
    apply hS
    intro i j
    change readout (n+2) G z.2 i (Fin.natAdd n j) =
      Fin.append (fun _ : Fin n => false) (readout 2 G ((splitRecord n G.tree) z.2).2 i) (Fin.natAdd n j)
    rw [Fin.append_right]
    exact congrFun (splitRecord_spin n G.tree (G.labels i) z.2).2 j
  change (∫ z, S (readout (n+2) G z.2) * T (readout (n+2) G z.2) ∂P) =
    (∫ z, S (readout (n+2) G z.2) ∂P) * ∫ z, T (readout (n+2) G z.2) ∂P
  simp only [hf_eq, hg_eq]
  exact preserving_product_expectations e P μ ν hsplit hp.measure_univ f g hf hg

private theorem cornerFactorization_of_normalization {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (hD : sourceTestDomain D K trial) : CornerFactorization D := by
  intro X hX
  exact originalTestValue_mul_corner normal hD X.history.original X.scalarTest X.restTest hX.1 hX.2

public theorem main :
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement →
    SKUpper.CompensatedSourceRepeatedSourceJetStatement →
    SKUpper.RawNormalizationStatement →
    SKUpper.ActiveMixedFirstSplitStatement →
    SKUpper.RowPotentialJointContinuityStatement →
    SKUpper.ActiveCubicSplitCornerStatement := by
  intro appends jets normal _first _continuity D K trial hD tag p q horiginal
  exact cubic_of_factorization appends jets hD (cornerFactorization_of_normalization normal hD) horiginal

end SKUpper.W.K_III_2_2_cubic_split_88eee01748b0
